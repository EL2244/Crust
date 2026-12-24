//! The constants of the stateless signer for four parties (specification, section 2), for ML-DSA-65.

pub use mldsa::Q;

/// Parties that hold the key.
pub const PARTIES: usize = 4;
/// Rows of the matrix A.
pub const K: usize = 6;
/// Columns of the matrix A.
pub const L: usize = 5;
/// Coefficients of a nonce y: l polynomials, coefficient j of polynomial p at place 256 p + j.
pub const NONCE_LEN: usize = 1280;
/// Coefficients of a commitment w: k polynomials.
pub const COMMIT_LEN: usize = 1536;
/// Polynomials of a piece of the key: 5 of s1, then 6 of s2.
pub const KEY_POLYS: usize = 11;
/// G = (q - 1) / 16, the width of a rounding cell of w.
pub const G: u32 = 523_776;
/// gamma2 = G / 2.
pub const GAMMA2: i32 = 261_888;
/// gamma1.
pub const GAMMA1: i32 = 1 << 19;
/// beta = tau eta.
pub const BETA: u32 = 196;
/// The most ones in a hint.
pub const OMEGA: usize = 55;

/// The least value of a piece of the mask m, which takes 252 values.
pub const MASK_LOW: i32 = -126;
/// The number of values of a piece of m.
pub const MASK_VALUES: u32 = 252;
/// The least value of a piece of the mask m', which takes 18 values.
pub const MASK2_LOW: i32 = -9;
/// The number of values of a piece of m'.
pub const MASK2_VALUES: u32 = 18;

/// (T1): each psi' lies in [592 + 16 beta, q - 592 - 16 beta).
pub const T1_LOW: u32 = 592 + 16 * BETA;
/// See [T1_LOW].
pub const T1_END: u32 = Q - T1_LOW;
/// (T2): r+ = floor((Y + 576) / 16), since the four masks m' sum to at least -36.
pub const HINT_UP: i64 = 576;
/// (T2): r- = ceil((Y - 572) / 16), since the dithers u' sum to at most 60 and the masks m' to at most 32.
pub const HINT_DOWN: i64 = 572;
/// (T3): each psi lies in [128 + 8 beta, q - 64 - 8 beta).
pub const T3_LOW: u32 = 128 + 8 * BETA;
/// See [T3_LOW].
pub const T3_END: u32 = Q - 64 - 8 * BETA;

/// Nonces and attempts on a nonce are numbered below this bound.
pub const LIMIT: u32 = 1024;
/// The most nonces in a session for nonces.
pub const MOST_NONCES: usize = 8;
/// The most attempts on one nonce in a session for attempts.
pub const MOST_ATTEMPTS: usize = 16;
/// In a session for attempts, each listed nonce lies below the least listed one plus this span.
pub const NONCE_SPAN: u32 = 4;

/// Draw numbers of key generation lie below this bound (D in section 14.1 of the specification).
pub const DRAWS: u8 = 4;

/// Bytes of a public key of ML-DSA-65.
pub const PK_LEN: usize = 1952;
/// Bytes of a signature of ML-DSA-65.
pub const SIG_LEN: usize = 3309;
