//! The constants of the signing circuit. There is one parameter set, and every committee uses it. Its values
//! are those of the set small of the signing layer. Its id 32 is a fixed name in the encoding of a committee,
//! and bounds nothing.

/// The constants of a parameter set. Index 0 is the first part, whose polynomials face s1, and index 1 is the
/// second part, which faces s2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub id: u32,
    /// The scale g of each part, as used in the product polynomial u and in Γ.
    pub scales: [i64; 2],
    /// The lift Λ of each part, by which Lift multiplies a share of the nonce before rounding.
    pub lifts: [u64; 2],
    /// A measure of each part's whole dither. No code reads it, since engine/widths.rs holds the weights.
    pub widths: [u64; 2],
    /// The caps of the key test: `caps[0]` bounds Γ'_0, and `caps[1]` bounds the sum of the squares of Γ'_1
    /// to Γ'_127.
    pub caps: [u64; 2],
    /// The window of the scalar rejection test: a cell is admitted if W_lo <= dn <= up < W_hi.
    pub window: [u64; 2],
    /// The margin of the score by which Pick ranks the offsets. An entry a of p_k costs max(0, |a mod± 1024|
    /// - (512 - margin))^2, so margin 122 gives the threshold 390 of section 6 of the signing layer.
    pub margin: i32,
}

pub const PARAM_SETS: [Params; 1] = [Params {
    id: 32,
    scales: [5, 20],
    lifts: [196_608, 49_152],
    widths: [72_303, 11_447],
    caps: [181_888, 3_184_000_000],
    window: [1_341_888_974_713, 10_705_314_658_420],
    margin: 122,
}];

/// Returns the parameter set with the given id, or `None` if no committee may use that id. Only id 32 exists.
pub fn named(id: usize) -> Option<Params> {
    let mut i = 0;
    while i < PARAM_SETS.len() {
        if PARAM_SETS[i].id as usize == id {
            return Some(PARAM_SETS[i]);
        }
        i += 1;
    }
    None
}

/// The number of polynomials in the first part of a vector of 2,816 values, the part that faces s1.
pub const PART_1: usize = 5;
/// The number of polynomials in a vector of 2,816 values.
pub const POLYNOMIALS: usize = 11;

impl Params {
    /// The scale of polynomial `b`, taken from its part.
    pub fn scale(&self, b: usize) -> i64 {
        if b >= PART_1 { self.scales[1] } else { self.scales[0] }
    }

    /// The lift of coordinate `g` of a vector of 2,816 values, taken from its part.
    pub fn lift(&self, g: usize) -> u64 {
        if g >= 256 * PART_1 { self.lifts[1] } else { self.lifts[0] }
    }
}

/// The number of trits in a key, two for each coefficient.
pub const KEY_TRITS: usize = 5_632;
