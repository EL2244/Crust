//! Parameter structures (SPEC.md section 2). Values are generated into suites.rs from params/suites.json.

pub const MAX_LADDER: usize = 20;
pub const MAX_D: usize = 256;
/// A digest, a seed or an output in 64-bit words (at most 7) and in bytes.
pub const HW: usize = 7;
pub const DIGEST_BYTES: usize = 56;
/// Bytes in a key reference (the suite id and the key id) and in a secret key.
pub const REF_LEN: usize = 57;
pub const SK_BYTES: usize = 171;
/// An element of F_p in limbs of 29 bits and in bytes.
pub const FP_LIMBS: usize = 24;
pub const FP_BYTES: usize = 83;
/// Words reduced mod p when hashing or sampling into F_p.
pub const FP_WORDS: usize = 12;
pub const MAX_BLIND_ATTEMPTS: u32 = 32;
pub const MAX_KEYGEN_ATTEMPTS: u32 = 256;
pub const MAX_TAG_TRIES: u32 = 64;
/// Inputs and tags are shorter than this many bytes.
pub const MAX_INPUT_LEN: usize = 65535;
/// Fractional bits of the cosine table COS_T.
pub const KAPPA: u32 = 8;

pub const MODE_PLAIN: u8 = 0;
pub const MODE_VERIFIABLE: u8 = 1;
pub const MODE_BATCH: u8 = 2;

/// Convolution ladder (SPEC.md section 5): the first `len` pairs (z1, z2) are used.
#[derive(Clone, Copy)]
pub struct Ladder {
    pub len: usize,
    pub steps: [(i64, i64); MAX_LADDER],
}

/// Client proof, tail A (SPEC.md section 7).
#[derive(Clone, Copy)]
pub struct ClientNizk {
    /// log2 of the number of leaves.
    pub log_d: usize,
    /// Row width.
    pub k: usize,
    /// Number of witness rows.
    pub rows: usize,
    /// Sumcheck rounds.
    pub mu: usize,
    /// Opened positions.
    pub ell: usize,
    /// Degree-test repetitions.
    pub eta: usize,
    /// Grinding bits.
    pub grind: u32,
}

/// One norm group of the key certificate (SPEC.md section 8).
#[derive(Clone, Copy)]
pub struct Group {
    /// Index of the first ring element and number of elements.
    pub first: usize,
    pub count: usize,
    /// Bound on the squared l2 norm, and the bits of f2 - G_0.
    pub f2: u64,
    pub fb: usize,
    /// Whether the per-embedding bounds are checked.
    pub spectral: bool,
    /// Bits of each per-embedding range check (0 if not spectral).
    pub nb: usize,
    /// Bounds for the d/2 embedding classes of R_d, scaled by 2^KAPPA.
    pub bd: [u32; MAX_D / 2],
}

/// Key proof, tail B (SPEC.md section 8).
#[derive(Clone, Copy)]
pub struct PkNizk {
    pub log_d: usize,
    pub k: usize,
    pub rows: usize,
    pub ell: usize,
    pub eta: usize,
    /// Batching repetitions.
    pub rho: usize,
    pub grind: u32,
    /// Guard projection: rows, squared norm bound, bits per coordinate, mask width.
    pub jg: usize,
    pub tg2: u128,
    pub zbg: usize,
    pub lad_g: Ladder,
    /// [P_r; P_u], P_v, k~.
    pub groups: [Group; 3],
}

#[derive(Clone, Copy)]
pub struct Suite {
    pub id: u8,
    pub mode: u8,
    /// Ring degree N, module rank n, slot degree d, slots per ring element s = N/d.
    pub deg: usize,
    pub n: usize,
    pub d: usize,
    pub s: usize,
    /// Columns per key block, key blocks (2 if tagged), ciphertexts per request.
    pub m: usize,
    pub tau: usize,
    pub cts: usize,
    /// Slots in a request (cts * m * s), main slots, copies per token (batch mode), slots per hashed chunk.
    pub slots: usize,
    pub n_main: usize,
    pub reps: usize,
    pub fold: usize,
    /// Modulus, its bit length, its least primitive root; K = F_q[Y]/(Y^e - beta).
    pub q: u64,
    pub qb: usize,
    pub prim: u64,
    pub e: usize,
    pub beta: u64,
    /// Parameter digest.
    pub pd: [u64; HW],
    /// t in R_d, first d entries.
    pub t: [i32; MAX_D],
    pub du: usize,
    pub dv: usize,
    /// Weight L of beta in the first projection.
    pub weight: u64,
    /// Projection rows, squared norm bounds and bits per coordinate.
    pub j1: usize,
    pub j2: usize,
    pub t1_sq: u128,
    pub t2_sq: u128,
    pub zb1: usize,
    pub zb2: usize,
    /// Squared norm bounds B^2, W^2 that the two projections enforce.
    pub b_sq: u128,
    pub w_sq: u128,
    /// (K2): L^2 (|tE_i|^2 + |tS_i|^2) + |G'_i|^2 <= lc_sq.
    pub lc_sq: u128,
    /// Bound on the squared norm of the tag lift (0 if untagged).
    pub fh_sq: u64,
    pub lad_r: Ladder,
    pub lad_w: Ladder,
    pub lad_y1: Ladder,
    pub lad_y2: Ladder,
    /// Coset sampler: ladder of width 2^kappa_beta * s_beta.
    pub lad_beta: Ladder,
    pub kappa_beta: u32,
    pub client: ClientNizk,
    pub pk: PkNizk,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params_prf::PRF_P;

    #[test]
    fn widths_agree() {
        let bits = 64 * PRF_P.len() - PRF_P[PRF_P.len() - 1].leading_zeros() as usize;
        assert!(HW <= 7 && DIGEST_BYTES == 8 * HW && REF_LEN == 1 + DIGEST_BYTES && SK_BYTES == 3 + 3 * DIGEST_BYTES);
        assert!(FP_BYTES == (bits + 7) / 8 && FP_LIMBS == 3 * ((bits + 88) / 87) && bits + 100 <= 64 * FP_WORDS);
    }
}
