//! The parameters, by the threshold.
use crate::draw::Weights;
pub use crate::suite::ROWS;

/// The constants for thresholds up to t_max. Norm bounds are Euclidean and are compared squared.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    /// The largest threshold that the row serves.
    pub t_max: usize,
    /// Weights of the first part of a share.
    pub s1: Weights,
    /// Weights of the second part of a share.
    pub s2: Weights,
    /// Weights of the first part of a nonce.
    pub y1: Weights,
    /// Weights of the second part of a nonce.
    pub y2: Weights,
    /// Bits of a value of a nonce commitment.
    pub w_bits: u32,
    /// Bits of a value of a response.
    pub z_bits: u32,
    /// The budget of leakage of a share.
    pub budget: u32,
    /// The most nonces of a share, the budget over the weight of a challenge.
    pub cap: u32,
    /// The distance from an edge within which a value counts against an offset.
    pub radius: u32,
    /// Bound on each value of a response.
    pub z_sup: u32,
    /// Bound on the norm of each polynomial of a response.
    pub z_poly: u32,
    /// Bound on each value of the gap that a response leaves.
    pub e_sup: u32,
    /// Bound on the norm of that gap.
    pub e_norm: u32,
    /// Variance of a value of the gap from the nonce and the rounding.
    pub v0: u32,
    /// Variance of a value of the second part of a share.
    pub vs: u32,
}

/// The first row that serves t, for t up to 128.
pub fn row(t: usize) -> Row {
    let mut i = 0;
    while i + 1 < ROWS.len() && ROWS[i].t_max < t {
        i += 1;
    }
    ROWS[i]
}
