//! Fixed data of the zerocheck in the Boolean half (specs/aggregate-inner-proof.md, section 8). It gives the
//! row weights `zk`, the fixed first row challenge `r0`, and the sizes of the skip and lane rounds. It also
//! defines the carried claims that the slot rounds move to the point `zo`.
use crate::boolean::field::*;

/// The number of lane rounds, one for each bit of a plane `y` below 32.
pub const Y_VARS: usize = 5;
/// The first plane of the generic rows, where the weights of `zk` gain the factor `Y`.
pub const Y_GEN: usize = 16;
/// The count of values `gs` of the univariate skip: `G` at the points `f8(64)` to `f8(126)`.
pub const SKIP_POINTS: usize = 63;
/// The bytes `(e0, e1)` of the weight `zk[4] = f8(e0) + f8(e1) t1`.
pub const SPREAD: (u8, u8) = (0x20, 0x08);
/// The fixed weights `zk` of the 32 planes of a row, as section 8 defines them.
pub fn kappa() -> [E; 32] {
    let t = &BASES.tower;
    let (e0, e1) = SPREAD;
    let y = E::Y;
    crate::boolean::arr::from_fn(|i| {
        // `t[8 s]` is `tw(s)` for `s < 4`.
        if i < 4 {
            E::from(t[8 * i])
        } else if i == 4 {
            E::from(f8_to_k(e0) + f8_to_k(e1) * t[8])
        } else if i >= Y_GEN {
            y * (t[8 * ((i - Y_GEN) >> 2)] * f8_to_k(1 << (2 * (i & 3))))
        } else {
            E::ZERO
        }
    })
}
/// The fixed challenge `r0 = t3 / (1 + t3)` of the lowest row variable.
pub fn r_t0() -> E {
    let t3 = BASES.tower[32];
    E::from(t3 * (t3 + K::ONE).inv())
}

/// A claim carried into the zerocheck, which the slot rounds move to the point `zo`.
#[derive(Clone, Debug)]
pub struct Carried {
    /// The slot point of the claim.
    pub tau: Vec<E>,
}
