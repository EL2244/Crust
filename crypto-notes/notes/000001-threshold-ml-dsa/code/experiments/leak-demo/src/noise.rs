//! Rounded Gaussians by the Box-Muller method. The sampler uses floats, and is not constant-time.
use crate::{K, L, Pair};
use mldsa::keccak::Stream;
use mldsa::ring::SignedPoly;

/// A value lies within this many deviations of 0, since the radius of a pair is cut there.
pub const CUT: f64 = 6.8;

/// The deviations of the two parts of a nonce.
#[derive(Clone, Copy)]
pub struct Widths {
    /// The deviation of the part that masks c s1.
    pub one: f64,
    /// The deviation of the part that masks c s2.
    pub two: f64,
}

impl Widths {
    /// The widths that hold this fraction of the variance.
    pub fn part(self, fraction: f64) -> Widths {
        Widths { one: self.one * fraction.sqrt(), two: self.two * fraction.sqrt() }
    }
}

/// A number between 0 and 1, with at least 52 bits.
pub fn unit(bytes: &[u8]) -> f64 {
    let word = u64::from_le_bytes(bytes.try_into().expect("eight bytes"));
    ((word >> 11) as f64 + 0.5) / 9007199254740992.0
}

/// A polynomial with independent coefficients of deviation sigma. Radius and angle of a pair take 52 bits or more. A
/// coarser draw puts the pairs on rays or rings, and one response then shows how far the key moves it off them.
fn poly(sigma: f64, stream: &mut Stream) -> SignedPoly {
    let least = (-CUT * CUT / 2.0).exp();
    let mut bytes = [0u8; 2048];
    stream.squeeze(&mut bytes);
    let mut out = [0; 256];
    for j in 0..128 {
        let u = least + (1.0 - least) * unit(&bytes[16 * j..16 * j + 8]);
        let (sin, cos) = (std::f64::consts::TAU * unit(&bytes[16 * j + 8..16 * j + 16])).sin_cos();
        let radius = sigma * (-2.0 * u.ln()).sqrt();
        out[2 * j] = (radius * sin).round() as i32;
        out[2 * j + 1] = (radius * cos).round() as i32;
    }
    out
}

/// A nonce piece of these widths.
pub fn pair(widths: Widths, stream: &mut Stream) -> Pair {
    let mut y = Pair { one: [[0; 256]; L], two: [[0; 256]; K] };
    for s in 0..L {
        y.one[s] = poly(widths.one, stream);
    }
    for r in 0..K {
        y.two[r] = poly(widths.two, stream);
    }
    y
}
