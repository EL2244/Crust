//! The constants of Nunatak for ML-DSA-65. The comments give the names of the specification (sections 1, 5 and 6),
//! and those of proofs/nunatak.md where they say so. The precisions of the adder are in adder::Side.

pub use mldsa::Q;

/// Rows of the matrix A.
pub const K: usize = 6;
/// Columns of the matrix A.
pub const L: usize = 5;
/// Coefficients of a nonce y: l polynomials, coefficient j of polynomial p at place 256 p + j.
pub const NONCE_LEN: usize = 1280;
/// Coefficients of a commitment w: k polynomials.
pub const COMMIT_LEN: usize = 1536;
/// G = 2 gamma2 = (q - 1) / 16, the width of a rounding cell of w.
pub const G: u32 = 523_776;
/// gamma2.
pub const GAMMA2: u32 = 261_888;
/// beta = tau eta.
pub const BETA: u32 = 196;
/// The most ones in a hint.
pub const OMEGA: u32 = 55;
/// tau, the nonzero coefficients of a challenge.
pub const TAU: usize = 49;

/// The cell kappa = ceil(q / 2^b) of the nonce's rounding, at precision b = 16.
pub const NONCE_CELL: u32 = 128;
/// The cell kappa' = ceil(q / 2^b') of the rounding of w, at precision b' = 14.
pub const COMMIT_CELL: u32 = 512;

/// The least value of a piece of the mask m, which takes 342 values.
pub const MASK_LOW: i32 = -171;
/// The number of values of a piece of m.
pub const MASK_VALUES: u32 = 342;
/// The least value of a piece of the mask m', which takes 18 values.
pub const MASK2_LOW: i32 = -9;
/// The number of values of a piece of m'.
pub const MASK2_VALUES: u32 = 18;

/// The top bits of each psi'_B, which the second signer sends first.
pub const EARLY_BITS: u32 = 16;
/// The low bits of psi'_B that follow, 23 - 16.
pub const LATE_BITS: u32 = 7;
/// The rows of a vector tag.
pub const TAG_ROWS: usize = 9;

/// Lanes of the distributed check.
pub const LANES: usize = 16;
/// Levels of the distributed check.
pub const LEVELS: usize = 5;

/// (T1): each psi' lies in [kappa' + 16 beta, q - kappa' - 16 beta).
pub const T1_LOW: u32 = COMMIT_CELL + 16 * BETA;
/// See [T1_LOW].
pub const T1_END: u32 = Q - T1_LOW;
/// (T3): each psi lies in [kappa + 8 beta, q - kappa - 8 beta).
pub const T3_LOW: u32 = NONCE_CELL + 8 * BETA;
/// See [T3_LOW].
pub const T3_END: u32 = Q - T3_LOW;
/// r+ = floor((V + 432) / 16) in the proofs, for V = psi' + w1 - 8 G: 432 = 16 times 27, the most that the sum of the pieces of m' falls below zero.
pub const HINT_UP: i32 = 432;
/// r- = ceil((V - 429) / 16) in the proofs: 429 = 45, the most of three dithers, plus 16 times 24, the most of the sum of m'.
pub const HINT_DOWN: i32 = 429;

/// Bytes of a public key of ML-DSA-65.
pub const PK_LEN: usize = 1952;
/// Bytes of a signature of ML-DSA-65.
pub const SIG_LEN: usize = 3309;
