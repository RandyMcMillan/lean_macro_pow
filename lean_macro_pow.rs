use std::env;
use std::fmt::Write;
use std::fs;
use std::time::Instant;

/// Pure-Rust SHA-256 (FIPS 180-4) with zero external dependencies.
/// Used by `lean_spec!` `pow` items to hash the compiled binary bytes + nonce.
pub fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in padded.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        let bytes = word.to_be_bytes();
        out[i * 4..i * 4 + 4].copy_from_slice(&bytes);
    }
    out
}

/// Counts leading zero bits in a 32-byte SHA-256 digest.
pub fn leading_zero_bits(digest: &[u8; 32]) -> u32 {
    let mut count = 0u32;
    for &byte in digest {
        if byte == 0 {
            count += 8;
        } else {
            count += byte.leading_zeros();
            break;
        }
    }
    count
}

/// Formats a 32-byte digest as a lowercase hex string.
pub fn digest_to_hex(digest: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in digest {
        write!(s, "{:02x}", b).unwrap();
    }
    s
}

/// Witness returned by a generated binary PoW grinder inside `lean_spec!`.
#[derive(Debug, Clone)]
pub struct PowWitness {
    pub binary_path: String,
    pub binary_len: usize,
    pub binary_digest_hex: String,
    pub nonce: u64,
    pub pow_digest_hex: String,
    pub zero_bits_achieved: u32,
    pub difficulty_bits: u32,
    pub attempts: u64,
    pub elapsed_ms: u128,
}

/// Unified TT-muncher macro combining:
/// 1. Inductive `enum` declarations -> Lean 4 `inductive` types
/// 2. Pure `u64` / `bool` functions -> Lean 4 `UInt64` / `BitVec 64` definitions + overflow proofs
/// 3. `match` state-transition functions -> Lean 4 pattern-matching definitions + case-analysis proofs
/// 4. `pow` target specs -> Runtime self-hashing binary PoW grinder + Lean 4 witness theorem
macro_rules! lean_spec {
    // Base case: no remaining tokens -> emit `emit_combined_lean_4(&witness)` using shared `$out`
    (@parse
        out: $out:ident
        witness: $witness:ident
        defs: [ $( $def_stmt:stmt )* ]
        theorems: [ $( $thm_stmt:stmt )* ]
        rest: []
    ) => {
        pub fn emit_combined_lean_4($witness: &PowWitness) -> String {
            let mut $out = String::new();
            writeln!($out, "-- Auto-generated Unified Lean 4 Verification Module").unwrap();
            writeln!($out, "-- Combines Inductive ADTs + Fixed-Width UInt64 / BitVec 64 + Binary PoW Witness\n").unwrap();
            $( $def_stmt )*
            $( $thm_stmt )*
            $out
        }
    };

    // Parse an `enum` item (with optional doc comments / attributes)
    (@parse
        out: $out:ident
        witness: $witness:ident
        defs: [ $( $def_stmt:stmt )* ]
        theorems: [ $( $thm_stmt:stmt )* ]
        rest: [
            $(#[$enum_meta:meta])*
            enum $enum_name:ident {
                $( $variant:ident $( ( $( $field_ty:ty ),* ) )? ),* $(,)?
            }
            $($rest:tt)*
        ]
    ) => {
        $(#[$enum_meta])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $enum_name {
            $( $variant $( ( $( $field_ty ),* ) )? ),*
        }

        lean_spec!(@parse
            out: $out
            witness: $witness
            defs: [
                $( $def_stmt )*
                {
                    writeln!($out, "inductive {} where", stringify!($enum_name)).unwrap();
                    $(
                        let fields: Vec<String> = vec![
                            $( $( map_lean_ty(stringify!($field_ty)) ),* )?
                        ];
                        if fields.is_empty() {
                            writeln!($out, "  | {} : {}", stringify!($variant), stringify!($enum_name)).unwrap();
                        } else {
                            writeln!(
                                $out,
                                "  | {} : {} → {}",
                                stringify!($variant),
                                fields.join(" → "),
                                stringify!($enum_name)
                            ).unwrap();
                        }
                    )*
                    writeln!($out, "  deriving Repr, DecidableEq\n").unwrap();
                }
            ]
            theorems: [ $( $thm_stmt )* ]
            rest: [ $($rest)* ]
        );
    };

    // Parse a `fn` item (with optional doc comments / attributes and optional `pre:`)
    (@parse
        out: $out:ident
        witness: $witness:ident
        defs: [ $( $def_stmt:stmt )* ]
        theorems: [ $( $thm_stmt:stmt )* ]
        rest: [
            $(#[$fn_meta:meta])*
            fn $fn_name:ident ( $( $param:ident : $pty:tt ),* $(,)? ) -> $ret:tt
            [
                $( pre: $pre:expr, )?
                spec: $spec:expr,
                tactic: $tactic:expr $(,)?
            ]
            $body:block
            $($rest:tt)*
        ]
    ) => {
        $(#[$fn_meta])*
        pub fn $fn_name( $( $param : $pty ),* ) -> $ret $body

        lean_spec!(@parse
            out: $out
            witness: $witness
            defs: [
                $( $def_stmt )*
                {
                    let lean_params: Vec<String> = vec![
                        $(
                            format!("({} : {})", stringify!($param), map_lean_ty(stringify!($pty)))
                        ),*
                    ];
                    let lean_ret = map_lean_ty(stringify!($ret));
                    let lean_body = transpile_rust_body(stringify!($body));
                    writeln!(
                        $out,
                        "def {} {} : {} :=\n  {}\n",
                        stringify!($fn_name),
                        lean_params.join(" "),
                        lean_ret,
                        lean_body
                    ).unwrap();
                }
            ]
            theorems: [
                $( $thm_stmt )*
                {
                    let lean_params: Vec<String> = vec![
                        $(
                            format!("({} : {})", stringify!($param), map_lean_ty(stringify!($pty)))
                        ),*
                    ];
                    let forall_clause = if lean_params.is_empty() {
                        String::new()
                    } else {
                        format!("∀ {}, ", lean_params.join(" "))
                    };
                    #[allow(unused_mut)]
                    let mut _pre_clause = String::new();
                    $(
                        _pre_clause = format!("({}) → ", $pre);
                    )?
                    writeln!(
                        $out,
                        "theorem {}_verified : {}{}{} := by\n  {}\n",
                        stringify!($fn_name),
                        forall_clause,
                        _pre_clause,
                        $spec,
                        $tactic
                    ).unwrap();
                }
            ]
            rest: [ $($rest)* ]
        );
    };

    // Parse a `pow` item -> generates self-hashing binary PoW grinder + Lean 4 witness definitions & theorem
    (@parse
        out: $out:ident
        witness: $witness:ident
        defs: [ $( $def_stmt:stmt )* ]
        theorems: [ $( $thm_stmt:stmt )* ]
        rest: [
            $(#[$pow_meta:meta])*
            pow $pow_name:ident {
                domain: $domain:expr,
                difficulty_bits: $diff:expr,
                start_nonce: $start:expr,
                max_attempts: $max:expr $(,)?
            }
            $($rest:tt)*
        ]
    ) => {
        $(#[$pow_meta])*
        pub fn $pow_name() -> Result<PowWitness, String> {
            let exe_path = env::current_exe()
                .map_err(|e| format!("failed to locate current binary: {}", e))?;
            let bin_bytes = fs::read(&exe_path)
                .map_err(|e| format!("failed to read current binary {:?}: {}", exe_path, e))?;

            let binary_digest = sha256(&bin_bytes);
            let binary_digest_hex = digest_to_hex(&binary_digest);

            let domain_bytes: &[u8] = ($domain).as_bytes();
            let difficulty_bits: u32 = $diff;
            let start_nonce: u64 = $start;
            let max_attempts: u64 = $max;

            // Preimage layout: domain || SHA256(binary_bytes) || nonce (LE u64)
            let mut preimage = Vec::with_capacity(domain_bytes.len() + 32 + 8);
            preimage.extend_from_slice(domain_bytes);
            preimage.extend_from_slice(&binary_digest);
            let nonce_offset = preimage.len();
            preimage.extend_from_slice(&0u64.to_le_bytes());

            let started = Instant::now();
            for step in 0..max_attempts {
                let nonce = start_nonce.wrapping_add(step);
                preimage[nonce_offset..nonce_offset + 8].copy_from_slice(&nonce.to_le_bytes());

                let candidate = sha256(&preimage);
                let zeros = leading_zero_bits(&candidate);
                if zeros >= difficulty_bits {
                    return Ok(PowWitness {
                        binary_path: exe_path.display().to_string(),
                        binary_len: bin_bytes.len(),
                        binary_digest_hex,
                        nonce,
                        pow_digest_hex: digest_to_hex(&candidate),
                        zero_bits_achieved: zeros,
                        difficulty_bits,
                        attempts: step + 1,
                        elapsed_ms: started.elapsed().as_millis(),
                    });
                }
            }

            Err(format!(
                "no nonce found for difficulty {} bits within {} attempts",
                difficulty_bits, max_attempts
            ))
        }

        lean_spec!(@parse
            out: $out
            witness: $witness
            defs: [
                $( $def_stmt )*
                {
                    writeln!(
                        $out,
                        "def {}_domain : String := \"{}\"",
                        stringify!($pow_name),
                        $domain
                    ).unwrap();
                    writeln!(
                        $out,
                        "def {}_difficultyBits : Nat := {}",
                        stringify!($pow_name),
                        $diff
                    ).unwrap();
                    writeln!(
                        $out,
                        "def {}_binaryDigest : String := \"{}\"",
                        stringify!($pow_name),
                        $witness.binary_digest_hex
                    ).unwrap();
                    writeln!(
                        $out,
                        "def {}_nonce : UInt64 := {}",
                        stringify!($pow_name),
                        $witness.nonce
                    ).unwrap();
                    writeln!(
                        $out,
                        "def {}_powDigest : String := \"{}\"",
                        stringify!($pow_name),
                        $witness.pow_digest_hex
                    ).unwrap();
                    writeln!(
                        $out,
                        "def {}_zeroBits : Nat := {}\n",
                        stringify!($pow_name),
                        $witness.zero_bits_achieved
                    ).unwrap();
                }
            ]
            theorems: [
                $( $thm_stmt )*
                {
                    writeln!(
                        $out,
                        "theorem {}_meets_target : {}_zeroBits ≥ {}_difficultyBits := by\n  decide\n",
                        stringify!($pow_name),
                        stringify!($pow_name),
                        stringify!($pow_name)
                    ).unwrap();
                }
            ]
            rest: [ $($rest)* ]
        );
    };

    // Entry point MUST be last so `@parse` arms match first!
    ( $($tokens:tt)* ) => {
        lean_spec!(@parse
            out: out
            witness: witness
            defs: []
            theorems: []
            rest: [ $($tokens)* ]
        );
    };
}

fn map_lean_ty(rust_ty: &str) -> String {
    let cleaned = rust_ty.replace(' ', "");
    match cleaned.as_str() {
        "u64" => "UInt64".to_string(),
        "u32" => "UInt32".to_string(),
        "u16" => "UInt16".to_string(),
        "u8" => "UInt8".to_string(),
        "bool" => "Bool".to_string(),
        "()" => "Unit".to_string(),
        _ => cleaned,
    }
}

/// Translates both fixed-width `u64` arithmetic expressions and `match` blocks
/// from stringified Rust tokens into Lean 4 syntax.
fn transpile_rust_body(raw_block: &str) -> String {
    let trimmed = raw_block.trim();
    let inner = trimmed
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .unwrap_or(trimmed)
        .trim();

    if inner.starts_with("match ") {
        transpile_match_expr(inner)
    } else {
        transpile_u64_expr(inner)
    }
}

fn transpile_u64_expr(inner: &str) -> String {
    inner
        .replace(".wrapping_add(", " + (")
        .replace(".wrapping_sub(", " - (")
        .replace("u64", "")
        .trim()
        .to_string()
}

fn transpile_match_expr(inner: &str) -> String {
    let brace_start = inner.find('{').unwrap_or(0);
    let header = inner[..brace_start].trim();
    let arms_block = inner[brace_start + 1..]
        .strip_suffix('}')
        .unwrap_or("")
        .trim();

    let mut out = format!("{} with\n", header);
    for raw_arm in arms_block.split(',') {
        let arm = raw_arm.trim();
        if arm.is_empty() {
            continue;
        }
        if let Some((lhs, rhs)) = arm.split_once("=>") {
            let clean_lhs = normalize_pattern(lhs.trim());
            let clean_rhs = normalize_arm_rhs(rhs.trim());
            writeln!(out, "  | {} => {}", clean_lhs, clean_rhs).unwrap();
        }
    }
    out.trim_end().to_string()
}

fn normalize_pattern(pat: &str) -> String {
    let after_colons = match pat.find("::") {
        Some(idx) => &pat[idx + 2..],
        None => pat,
    };
    after_colons
        .replace('(', " ")
        .replace(')', "")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .replacen("", ".", 1)
}

fn normalize_arm_rhs(rhs: &str) -> String {
    let mut s = rhs.to_string();
    while let Some(col_idx) = s.find("::") {
        let prefix_start = s[..col_idx]
            .rfind(|c: char| !c.is_alphanumeric() && c != '_')
            .map(|i| i + 1)
            .unwrap_or(0);
        s.replace_range(prefix_start..col_idx + 2, ".");
    }
    s.replace(".wrapping_add(", " + (")
        .replace(".wrapping_sub(", " - (")
        .replace('(', " ")
        .replace(')', "")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

// Unified specification: Inductive UTXO/Channel state machine + fixed-width UInt64 + Binary PoW
lean_spec! {
    /// Inductive channel lifecycle state
    enum ChannelState {
        Unfunded,
        Open(u64),
        Closed(u64),
    }

    /// Checked 64-bit satoshi addition: proves exact mathematical sum when `< 2^64`
    fn checked_sats_add(a: u64, b: u64) -> u64 [
        pre: "a.toNat + b.toNat < UInt64.size",
        spec: "(checked_sats_add a b).toNat = a.toNat + b.toNat",
        tactic: "intro a b h_bound; simp [checked_sats_add, UInt64.toNat_add, Nat.mod_eq_of_lt h_bound]"
    ] {
        a.wrapping_add(b)
    }

    /// Bitwise 64-bit nonce mask reassembly: proves via `bv_decide` SAT bitblasting
    fn split_recombine_nonce(nonce: u64) -> u64 [
        spec: "split_recombine_nonce nonce = nonce",
        tactic: "intro nonce; simp [split_recombine_nonce]; bv_decide"
    ] {
        (nonce & 0xFFFFFFFF00000000) | (nonce & 0x00000000FFFFFFFF)
    }

    /// Inductive state transition: closing an `Open(bal)` channel preserves exact `UInt64` balance
    fn close_channel(state: ChannelState) -> ChannelState [
        spec: "∀ (bal : UInt64), state = .Open bal → close_channel state = .Closed bal",
        tactic: "intro state bal h; subst h; rfl"
    ] {
        match state {
            ChannelState::Unfunded => ChannelState::Closed(0),
            ChannelState::Open(bal) => ChannelState::Closed(bal),
            ChannelState::Closed(bal) => ChannelState::Closed(bal),
        }
    }

    /// Inductive + UInt64 arithmetic transition: top-up an `Open` channel without 64-bit overflow
    fn deposit_channel(state: ChannelState, amount: u64) -> ChannelState [
        spec: "∀ (bal : UInt64), state = .Open bal → bal.toNat + amount.toNat < UInt64.size → ∃ new_bal, close_channel (deposit_channel state amount) = .Closed new_bal ∧ new_bal.toNat = bal.toNat + amount.toNat",
        tactic: "intro state amount bal h_state h_bound; subst h_state; refine ⟨bal + amount, rfl, ?_⟩; simp [UInt64.toNat_add, Nat.mod_eq_of_lt h_bound]"
    ] {
        match state {
            ChannelState::Unfunded => ChannelState::Open(amount),
            ChannelState::Open(bal) => ChannelState::Open(bal.wrapping_add(amount)),
            ChannelState::Closed(bal) => ChannelState::Closed(bal),
        }
    }

    /// Grinds a SHA-256 PoW nonce bound to this compiled executable's exact bytes.
    pow grind_binary_pow {
        domain: "BIN_POW_V1",
        difficulty_bits: 16,
        start_nonce: 0,
        max_attempts: 10_000_000,
    }
}

fn main() {
    println!("=== Rust Runtime Execution ===");
    let c0 = ChannelState::Unfunded;
    let c1 = deposit_channel(c0, 500_000);
    let c2 = deposit_channel(c1, 250_000);
    let c3 = close_channel(c2);

    println!("Initial:   {:?}", c0);
    println!("Deposit 1: {:?}", c1);
    println!("Deposit 2: {:?}", c2);
    println!("Closed:    {:?}", c3);
    println!("checked_sats_add(500_000, 250_000) = {}", checked_sats_add(500_000, 250_000));
    println!(
        "split_recombine_nonce(0xDEAD_BEEF_CAFE_BABE) = {:#018x}",
        split_recombine_nonce(0xDEAD_BEEF_CAFE_BABE)
    );

    println!("\n=== Grinding Binary Proof of Work ===");
    let witness = match grind_binary_pow() {
        Ok(w) => {
            println!("Binary Path:   {}", w.binary_path);
            println!("Binary Size:   {} bytes", w.binary_len);
            println!("Binary SHA256: {}", w.binary_digest_hex);
            println!("Found Nonce:   {}", w.nonce);
            println!("PoW SHA256:    {}", w.pow_digest_hex);
            println!("Zero Bits:     {} (target: {})", w.zero_bits_achieved, w.difficulty_bits);
            println!("Attempts:      {} in {} ms", w.attempts, w.elapsed_ms);
            w
        }
        Err(err) => {
            eprintln!("PoW search failed: {}", err);
            std::process::exit(1);
        }
    };

    println!("\n=== Generated Unified Lean 4 Module ===");
    println!("{}", emit_combined_lean_4(&witness));
}