//! The latent of one attempt. Before the toss a party fixes a uniform direction a^ in R^257, its rounding
//! a = round(2^12 a^), and two indices j, j' in 0..32. The toss gives a rotation O and two shifts; the shifted j names
//! one of 32 shells of equal chance for the chi_257 radius, and if that is the top one the shifted j' names one of 32
//! parts of it. The radius rho is drawn within its shell, and the latent is g = rho O a^, which is standard normal
//! whatever the toss, since a^ is uniform and hidden.
use crate::draw::Draw;
use crate::fixed;
use crate::normal;
use crate::params::DIRECTION_BITS;
use crate::rotation::DIM;
use crate::rotation::Rotation;
use zeroize::Zeroize;

/// Bits after the point of the direction, of the latent and of the score in nats.
pub const BITS: u32 = normal::NORMAL_FRAC;

/// What a party fixes for an attempt before the toss.
pub struct Fixed {
    /// The direction a^, a unit vector with BITS bits after the point.
    pub direction: Vec<i128>,
    /// a = round(2^12 a^).
    pub a: Vec<i64>,
    /// The index j.
    pub j: usize,
    /// The index j'.
    pub j2: usize,
}

impl Zeroize for Fixed {
    fn zeroize(&mut self) {
        self.direction.zeroize();
        self.a.zeroize();
        self.j.zeroize();
        self.j2.zeroize();
    }
}

impl Drop for Fixed {
    fn drop(&mut self) {
        self.zeroize();
    }
}

/// What the toss gives for a party and an attempt, beside its rotation.
#[derive(Clone, Copy)]
pub struct Toss {
    /// The shift of j.
    pub shift: usize,
    /// The shift of j'.
    pub shift2: usize,
}

/// Draws a direction and two indices. Each entry of the direction is within 2^-81 + 2^-114 of that of g / |g| for the
/// normal values g as drawn, unless |g| is below 6, which has chance 2^-210.
pub fn fix(d: &mut Draw) -> Fixed {
    const INVERSE: u32 = 120;
    let mut g = normal::vector_wide(d, DIM);
    // The norm has BITS + 32 bits after the point, and its inverse has INVERSE.
    let inverse = fixed::wide_div(1 << (INVERSE + BITS + 32 - 128), 0, fixed::norm(&g)) as i128;
    let mut direction = Vec::with_capacity(DIM);
    let mut a = Vec::with_capacity(DIM);
    for i in 0..DIM {
        let u = fixed::mul_shift(g[i], inverse, INVERSE);
        direction.push(u);
        a.push(((u + (1 << (BITS - DIRECTION_BITS - 1))) >> (BITS - DIRECTION_BITS)) as i64);
    }
    g.zeroize();
    // Uniform in [0, 32), since 32 divides 2^64.
    let j = (d.u64() & 31) as usize;
    let j2 = (d.u64() & 31) as usize;
    Fixed { direction, a, j, j2 }
}

/// The shell that the shifted indices name, in 0..63, chosen by a mask since it is secret.
pub fn shell(f: &Fixed, t: &Toss) -> usize {
    let s = ((f.j + t.shift) & 31) as u64;
    let part = ((f.j2 + t.shift2) & 31) as u64;
    (s + (normal::zero(s ^ 31) & part)) as usize
}

/// The drawn latent: the radius and g = rho O a^.
pub struct Latent {
    /// The shell.
    pub shell: usize,
    /// The radius, with 64 bits after the point.
    pub rho: i128,
    /// g, with BITS bits after the point.
    pub g: Vec<i128>,
}

impl Drop for Latent {
    fn drop(&mut self) {
        self.shell.zeroize();
        self.rho.zeroize();
        self.g.zeroize();
    }
}

/// Draws the radius within its shell and forms the latent.
pub fn draw(d: &mut Draw, f: &Fixed, t: &Toss, rotation: &Rotation) -> Latent {
    let s = shell(f, t);
    let rho = normal::radius(d, s);
    let mut g = rotation.apply(&f.direction);
    for i in 0..DIM {
        g[i] = fixed::mul(rho, g[i]);
    }
    Latent { shell: s, rho, g }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The norms of a^ and of g / rho are 1 to within the errors that the proof allows, 2^-75 and 2^-69. A direction
    /// rounded to 64 bits is seen to miss both.
    #[test]
    fn norms_hold_at_eighty_bits() {
        let mut d = Draw::new("glaze/test", &[b"latent"]);
        let off = |v: &[i128], want: i128| (fixed::norm(v) as i128 - want).abs();
        let mut coarse = 0;
        for attempt in 0..8 {
            let rotation = Rotation::expand(&[9u8; 32], 0, attempt);
            let mut f = fix(&mut d);
            let toss = Toss { shift: 31 - f.j, shift2: 31 - f.j2 };
            let one = 1i128 << (BITS + 32);
            assert!(off(&f.direction, one) < one >> 75);
            let l = draw(&mut d, &f, &toss, &rotation);
            let rho = l.rho << (BITS + 32 - fixed::FRAC);
            assert!(l.shell == 62 && off(&l.g, rho) < rho >> 69);
            f.direction.iter_mut().for_each(|x| *x = (*x + (1 << 15)) >> 16 << 16);
            coarse = coarse.max(off(&f.direction, one));
        }
        assert!(coarse > 1 << (BITS + 32 - 69));
    }

    #[test]
    fn shell_follows_the_specification() {
        for j in 0..32 {
            for shift in 0..32 {
                for j2 in 0..32 {
                    for shift2 in [0, 1, 17, 31] {
                        let f = Fixed { direction: Vec::new(), a: Vec::new(), j, j2 };
                        let s = (j + shift) % 32;
                        let want = if s < 31 { s } else { 31 + (j2 + shift2) % 32 };
                        assert_eq!(shell(&f, &Toss { shift, shift2 }), want);
                    }
                }
            }
        }
    }
}
