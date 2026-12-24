//! The constants that depend on the parameter set of FIPS 204, here ML-DSA-65.
use crate::params::Row;
use mldsa::Set;

/// The parameter set of keys and signatures.
pub const SET: Set = Set::MlDsa65;
/// Rows of the matrix.
pub const K: usize = 6;
/// Columns of the matrix.
pub const L: usize = 5;
/// Nonzero coefficients of a challenge.
pub const TAU: usize = 49;
/// Bytes of the commitment hash.
pub const HASH: usize = 48;
/// Bytes of a public key.
pub const PK_LEN: usize = 1952;
/// Bytes of a signature.
pub const SIG_LEN: usize = 3309;

/// What covers the rounding of the table of cosines: TAU entries are summed, each within 1/2 of its true value.
pub const SLACK: u64 = 25;
/// A bound on the charge of any challenge, in whole units: TAU^2 and the slack.
pub const WORST: u64 = 2402;
/// The bound on the energy of a gap at one root, over the variance of a coefficient. Each of the 2K real terms has
/// 128 times that variance.
pub const ROOT_FACTOR: u64 = 147 * 128;
/// A key retires when less than this much budget is left at some root, so that its last session seldom fails.
pub const RETIRE_BELOW: u32 = 450;

/// The context under which identity keys vouch.
pub const VOUCH: [u8; 11] = *b"nilas/vouch";
/// The context of vouches at the other parameter set. One list decodes at both.
pub const OTHER_VOUCH: [u8; 14] = *b"nilas-87/vouch";
/// Label of the seed of the matrix.
pub const RHO: [u8; 9] = *b"nilas/rho";
/// Label of the hash of a member list.
pub const LIST: [u8; 10] = *b"nilas/list";
/// Label of commitments to public shares.
pub const SHARE: [u8; 11] = *b"nilas/share";
/// Label of the rotations of shares.
pub const TURN: [u8; 10] = *b"nilas/turn";
/// Label of the identifier of a key.
pub const KEY: [u8; 9] = *b"nilas/key";
/// Label of commitments to nonces.
pub const NONCE: [u8; 11] = *b"nilas/nonce";
/// Label of the rotations of nonces.
pub const SPIN: [u8; 10] = *b"nilas/spin";
/// Label of the stream from which a share is drawn.
pub const DRAW_SHARE: [u8; 16] = *b"nilas/draw-share";
/// Label of the stream from which a nonce is drawn.
pub const DRAW_NONCE: [u8; 16] = *b"nilas/draw-nonce";

/// The rows, by rising threshold.
pub const ROWS: [Row; 7] = [
    Row {
        t_max: 3,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 5, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 949, 0],
        y2: [1, 7, 49, 277, 0, 0],
        w_bits: 9,
        z_bits: 18,
        budget: 227400,
        cap: 4640,
        radius: 46818,
        z_sup: 130955,
        z_poly: 304752,
        e_sup: 62205,
        e_norm: 276280,
        v0: 35304265,
        vs: 4260,
    },
    Row {
        t_max: 5,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 5, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 949, 0],
        y2: [1, 7, 49, 277, 0, 0],
        w_bits: 10,
        z_bits: 18,
        budget: 227400,
        cap: 4640,
        radius: 46030,
        z_sup: 130955,
        z_poly: 304752,
        e_sup: 45219,
        e_norm: 200888,
        v0: 18557069,
        vs: 4260,
    },
    Row {
        t_max: 9,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 5, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 949, 0],
        y2: [1, 7, 49, 277, 0, 0],
        w_bits: 11,
        z_bits: 18,
        budget: 227400,
        cap: 4640,
        radius: 48312,
        z_sup: 130955,
        z_poly: 304752,
        e_sup: 39857,
        e_norm: 177089,
        v0: 14369588,
        vs: 4260,
    },
    Row {
        t_max: 17,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 4, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 631, 0],
        y2: [1, 7, 49, 195, 0, 0],
        w_bits: 11,
        z_bits: 18,
        budget: 115500,
        cap: 2357,
        radius: 48762,
        z_sup: 93513,
        z_poly: 217625,
        e_sup: 29829,
        e_norm: 132575,
        v0: 8028325,
        vs: 2786,
    },
    Row {
        t_max: 33,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 3, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 363, 0],
        y2: [1, 7, 49, 133, 0, 0],
        w_bits: 12,
        z_bits: 17,
        budget: 56400,
        cap: 1151,
        radius: 47824,
        z_sup: 65488,
        z_poly: 152423,
        e_sup: 20161,
        e_norm: 89663,
        v0: 3649264,
        vs: 1639,
    },
    Row {
        t_max: 67,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 3, 0, 0, 0, 0],
        y1: [1, 7, 49, 346, 0, 0],
        y2: [1, 7, 49, 85, 0, 0],
        w_bits: 12,
        z_bits: 17,
        budget: 27100,
        cap: 553,
        radius: 48537,
        z_sup: 45657,
        z_poly: 106325,
        e_sup: 14821,
        e_norm: 65996,
        v0: 1934842,
        vs: 1639,
    },
    Row {
        t_max: 128,
        s1: [1, 7, 0, 0, 0, 0],
        s2: [1, 2, 0, 0, 0, 0],
        y1: [1, 7, 49, 243, 0, 0],
        y2: [1, 7, 49, 51, 0, 0],
        w_bits: 13,
        z_bits: 16,
        budget: 13600,
        cap: 277,
        radius: 47776,
        z_sup: 32707,
        z_poly: 76345,
        e_sup: 10207,
        e_norm: 45497,
        v0: 915272,
        vs: 820,
    },
];
