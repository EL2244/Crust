//! The planes of a slot's plane block and their parts in the sums over `F` and `F'`.
//!
//! The plane block has 1,024 words: 64 blocks of 16 words. Bit 4 ul + d of word 16 b + uh is plane d + 4 b of
//! coefficient ul + 16 uh. In the whole forms the plane block is words 7,168 to 8,191 of a slot. In the half form
//! it is the whole slot. The parts follow moraine-flat.md, section 4 ("Ring parts" and "Digest places").
use crate::fq::Q;
use crate::pins::Form;
use alloc::vec::Vec;

/// The base-2 logarithm of the count of words in the plane block.
pub const LOG_WORDS: usize = 10;
/// The count of planes in the plane block.
pub const PLANES: usize = 256;

/// One plane's part in a sum over one field.
///
/// Its bits count with an integer weight in a segment (over `F`) or in a digit (over `F'`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    /// The plane, below `PLANES`.
    pub plane: usize,
    /// The segment (over `F`) or the digit (over `F'`) that the plane serves.
    pub segment: usize,
    /// The integer weight of the plane's bits.
    pub weight: u32,
}
/// The count of planes of one coefficient of z or of r.
pub const RANGE_PLANES: usize = 20;
/// The offset that moves a coefficient of z to start at zero.
pub const Z_OFFSET: u32 = 524_091;
/// The offset that moves a coefficient of r to start at zero (half form).
pub const U_OFFSET: u32 = 523_777;
/// Returns the weight of plane `e` of a value in `[0, 2 offset]`.
///
/// The top weight (523,895 for z and 523,267 for r) makes the weights sum to exactly 2 offset.
pub const fn range_weight(offset: u32, e: usize) -> u32 {
    const TOP: usize = RANGE_PLANES - 1;
    if e < TOP { 1 << e } else { 2 * offset + 1 - (1 << TOP) }
}
/// The count of digits of a coefficient in one ciphertext.
pub const DIGITS: usize = 16;
/// The most places that the digest reads: planes 0 to 99, and eight more in the whole forms.
pub const DIGEST_PLACES: usize = 108;
/// The weight of plane e of the 24 planes of y_k = 32 w_k - 1 mod q = k' + 32 (v' + x). Plane 22 has none.
///
/// The weights follow aggregate-inner-proof.md, section 5.
const fn low_weight(e: usize) -> u32 {
    if e < 16 {
        32 << e
    } else if e < 20 {
        2 << (e - 16)
    } else if e == 20 {
        1
    } else if e == 21 {
        32
    } else {
        32 << 16
    }
}
/// The segment and the weight of a plane in the whole form: z_0 to z_4, then c and y_0 to y_5.
const fn whole_part(plane: usize) -> Option<(usize, u32)> {
    if plane < 100 {
        Some((plane / RANGE_PLANES, range_weight(Z_OFFSET, plane % RANGE_PLANES)))
    } else if plane < 244 {
        let e = (plane - 100) % 24;
        if e == 22 { None } else { Some((6 + (plane - 100) / 24, low_weight(e))) }
    } else if plane < 250 {
        // Plane 244 + k weighs 2^22 - 2^13.
        Some((6 + (plane - 244), 32 * 130_816))
    } else if plane == 250 {
        // The masks of c: plane 250 marks coefficients equal to 1, plane 251 those equal to -1.
        Some((5, 1))
    } else if plane == 251 {
        Some((5, Q - 1))
    } else {
        None
    }
}
/// The same in the half form: z_0 to z_4, then r_0 to r_5.
const fn half_part(plane: usize) -> Option<(usize, u32)> {
    if plane < 220 {
        let offset = if plane < 100 { Z_OFFSET } else { U_OFFSET };
        Some((plane / RANGE_PLANES, range_weight(offset, plane % RANGE_PLANES)))
    } else {
        None
    }
}
/// The segment and the weight of a plane over `F`, if it has a part.
const fn part(form: Form, plane: usize) -> Option<(usize, u32)> {
    match form {
        Form::Whole => whole_part(plane),
        Form::Half => half_part(plane),
    }
}
/// Returns the parts over `F`, by rising plane.
pub fn over_f(form: Form) -> Vec<Part> {
    let mut parts = Vec::new();
    for plane in 0..PLANES {
        if let Some((segment, weight)) = part(form, plane) {
            parts.push(Part { plane, segment, weight })
        }
    }
    parts
}
/// Returns the parts over `F` in the registered form: the whole form's, then the nibbles of tr as segment 12.
#[cfg(not(feature = "gf128"))]
pub fn registered_over_f() -> Vec<Part> {
    let mut parts = over_f(Form::Whole);
    for d in 0..4usize {
        parts.push(Part { plane: 252 + d, segment: 12, weight: 1 << d })
    }
    parts
}
/// The plane at a place of the digest: planes 0 to 99, then 122 + 24 k for k below 6, then 250 and 251.
const fn plane_at(place: usize) -> usize {
    if place < 100 {
        place
    } else if place < 106 {
        122 + 24 * (place - 100)
    } else {
        144 + place
    }
}
/// Returns the parts over `F'`, the digits of the digest, with `bits` places a digit.
///
/// The half form has the first 100 places. Place t has digit t / bits and weight 2^(t mod bits), as in
/// moraine-flat-registered.md, section 1.
pub fn digits(form: Form, bits: usize) -> Vec<Part> {
    let places = match form {
        Form::Whole => DIGEST_PLACES,
        Form::Half => 100,
    };
    let mut parts = Vec::new();
    for t in 0..places {
        parts.push(Part { plane: plane_at(t), segment: t / bits, weight: 1 << (t % bits) })
    }
    parts
}
/// Returns the parts over `F'` in the whole and half forms: seven places a digit, fewer in the last digit.
pub fn over_fp(form: Form) -> Vec<Part> {
    digits(form, 7)
}
