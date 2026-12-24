//! Four residues side by side, in five limbs of 27 bits, so that products compile to vector instructions. A limb may
//! be longer, as each call says, and the value need not lie below Q.
use super::{FOLD, LOW as WIDE, Zq};
use core::hint::black_box;

/// The lanes.
pub const LANES: usize = 4;
/// The products of one run in a long sum.
pub const MOST: usize = 64;
const BITS: u32 = 27;
const LOW: u64 = (1 << BITS) - 1;
/// 2^135 modulo Q.
const OVER: u64 = 8 * FOLD;
/// 16 Q in limbs that lie between those of a reduced value and 2^28.
const MULTIPLE: [u32; 5] =
    [(1 << 28) - 16 * FOLD as u32, (1 << 28) - 2, (1 << 28) - 2, (1 << 28) - 2, (1 << 28) - 2];

/// Four residues.
#[derive(Clone, Copy, Default)]
pub struct Four([[u32; LANES]; 5]);

impl zeroize::DefaultIsZeroes for Four {}

/// Four sums of products.
#[derive(Clone, Copy)]
pub struct Sums([[u64; LANES]; 9]);

impl Four {
    /// Zero in each lane.
    pub const ZERO: Four = Four([[0; LANES]; 5]);

    /// Four residues, with limbs of 27 bits.
    #[inline(always)]
    pub fn of(x: &[Zq; LANES]) -> Four {
        let mut out = [[0; LANES]; 5];
        for lane in 0..LANES {
            let x = &x[lane].0;
            out[0][lane] = (x[0] & LOW) as u32;
            out[1][lane] = ((x[0] >> 27 | x[1] << 17) & LOW) as u32;
            out[2][lane] = (x[1] >> 10 & LOW) as u32;
            out[3][lane] = ((x[1] >> 37 | x[2] << 7) & LOW) as u32;
            out[4][lane] = (x[2] >> 20) as u32;
        }
        Four(out)
    }

    /// The four values of x from first on.
    #[inline(always)]
    pub fn at(x: &[Zq], first: usize) -> Four {
        let mut four = [Zq::ZERO; LANES];
        four.copy_from_slice(&x[first..first + LANES]);
        Four::of(&four)
    }

    /// The values of x at first, first + step and so on, and zero past its end.
    #[inline(always)]
    pub fn gather(x: &[Zq], first: usize, step: usize) -> Four {
        let mut four = [Zq::ZERO; LANES];
        for lane in 0..LANES {
            if first + step * lane < x.len() {
                four[lane] = x[first + step * lane];
            }
        }
        Four::of(&four)
    }

    /// Writes the residues to these places, from limbs of up to 32 bits.
    #[inline(always)]
    pub fn scatter(&self, x: &mut [Zq], first: usize, step: usize) {
        let four = self.residues();
        for lane in 0..LANES {
            if first + step * lane < x.len() {
                x[first + step * lane] = four[lane];
            }
        }
    }

    /// The four residues, from limbs of up to 32 bits.
    #[inline(always)]
    pub fn residues(&self) -> [Zq; LANES] {
        let (mut x, mut y, mut over) = ([[0u64; LANES]; 3], [[0u64; LANES]; 3], [0u64; LANES]);
        for lane in 0..LANES {
            let (mut s, mut carry) = ([0u64; 5], 0);
            for i in 0..5 {
                let sum = (self.0[i][lane] as u64).wrapping_add(carry);
                (s[i], carry) = (sum & LOW, sum >> BITS);
            }
            // The bits from 132 on come in again times FOLD, which leaves a value below 2 Q.
            let top = (s[4] >> 24 | carry << 3) as u32 as u64;
            let a = (s[0] | (s[1] & 0x1_ffff) << 27).wrapping_add(top.wrapping_mul(FOLD));
            let b = (s[1] >> 17 | s[2] << 10 | (s[3] & 0x7f) << 37).wrapping_add(a >> 44);
            let c = (s[3] >> 7 | (s[4] & 0xff_ffff) << 20).wrapping_add(b >> 44);
            (x[0][lane], x[1][lane], x[2][lane]) = (a & WIDE, b & WIDE, c);
            let a = x[0][lane].wrapping_add(FOLD);
            let b = x[1][lane].wrapping_add(a >> 44);
            let c = c.wrapping_add(b >> 44);
            (y[0][lane], y[1][lane], y[2][lane]) = (a & WIDE, b & WIDE, c & WIDE);
            over[lane] = (c >> 44).wrapping_neg();
        }
        let (over, mut out) = (black_box(over), [Zq::ZERO; LANES]);
        for lane in 0..LANES {
            for i in 0..3 {
                out[lane].0[i] = x[i][lane] ^ (over[lane] & (x[i][lane] ^ y[i][lane]));
            }
        }
        out
    }

    /// Twice the values, for limbs of 27 bits.
    #[inline(always)]
    pub fn twice(&self) -> Four {
        let mut out = self.0;
        for i in 0..5 {
            for lane in 0..LANES {
                out[i][lane] <<= 1;
            }
        }
        Four(out)
    }

    /// The reduced product of limbs of up to 32 bits with limbs of 27 bits.
    #[inline(always)]
    pub fn times(&self, by: &Four) -> Four {
        let mut sums = Sums::ZERO;
        sums.add_product(self, by);
        sums.reduce()
    }

    /// self + t and self - t, for a reduced t. Each limb grows by less than 2^28.
    #[inline(always)]
    pub fn both(&self, t: &Four) -> (Four, Four) {
        let (mut sum, mut less) = (self.0, self.0);
        for i in 0..5 {
            for lane in 0..LANES {
                sum[i][lane] = sum[i][lane].wrapping_add(t.0[i][lane]);
                less[i][lane] = less[i][lane].wrapping_add(MULTIPLE[i]).wrapping_sub(t.0[i][lane]);
            }
        }
        (Four(sum), Four(less))
    }
}

impl Sums {
    /// The empty sums.
    pub const ZERO: Sums = Sums([[0; LANES]; 9]);

    /// Adds a b in each lane. A sum holds 204 products on limbs of 27 bits, or 102 if one factor has limbs of 28.
    #[inline(always)]
    pub fn add_product(&mut self, a: &Four, b: &Four) {
        for i in 0..5 {
            for j in 0..5 {
                for lane in 0..LANES {
                    let term = (a.0[i][lane] as u64).wrapping_mul(b.0[j][lane] as u64);
                    self.0[i + j][lane] = self.0[i + j][lane].wrapping_add(term);
                }
            }
        }
    }

    /// Adds k a in each lane, for k below 2^54, which counts as a product.
    #[inline(always)]
    pub fn add_small(&mut self, a: &Four, k: u64) {
        for i in 0..5 {
            for lane in 0..LANES {
                let x = a.0[i][lane] as u64;
                self.0[i][lane] = self.0[i][lane].wrapping_add(x.wrapping_mul(k & LOW));
                self.0[i + 1][lane] = self.0[i + 1][lane].wrapping_add(x.wrapping_mul(k >> BITS & LOW));
            }
        }
    }

    /// The sums as reduced values, whose limbs lie below 2^27 + 2^8.
    #[inline(always)]
    pub fn reduce(&self) -> Four {
        let mut out = [[0; LANES]; 5];
        for lane in 0..LANES {
            let (mut s, mut carry) = ([0u64; 10], 0);
            for i in 0..9 {
                let x = self.0[i][lane].wrapping_add(carry);
                (s[i], carry) = (x & LOW, x >> BITS);
            }
            s[9] = carry & LOW;
            // The carry has under 37 bits, and its top part has the weight 2^270.
            let top = ((carry >> BITS) as u32 as u64).wrapping_mul(OVER);
            let mut carry = (top as u32 as u64).wrapping_mul(OVER);
            for i in 0..5 {
                let x = s[i].wrapping_add((s[i + 5] as u32 as u64).wrapping_mul(OVER)).wrapping_add(carry);
                (s[i], carry) = (x & LOW, x >> BITS);
            }
            let x = s[0].wrapping_add((carry as u32 as u64).wrapping_mul(OVER));
            out[0][lane] = (x & LOW) as u32;
            out[1][lane] = s[1].wrapping_add(x >> BITS) as u32;
            for i in 2..5 {
                out[i][lane] = s[i] as u32;
            }
        }
        Four(out)
    }
}

/// Writes residues in groups of four, with zeros after the last.
pub fn group(x: &[Zq], out: &mut [Four]) {
    let whole = x.len() / LANES;
    for g in 0..whole {
        out[g] = Four::at(x, LANES * g);
    }
    for g in whole..out.len() {
        out[g] = Four::gather(x, LANES * g, 1);
    }
}

/// The four sums of products, of as many groups as add_product allows.
#[inline(always)]
pub fn products(a: &[Four], b: &[Four]) -> Four {
    let (mut sums, b) = (Sums::ZERO, &b[..a.len()]);
    for i in 0..a.len() {
        sums.add_product(&a[i], &b[i]);
    }
    sums.reduce()
}

/// The inner product of two lists of groups of one length, with limbs of 27 bits.
pub fn dot(a: &[Four], b: &[Four]) -> Zq {
    let mut out = Zq::ZERO;
    for run in 0..a.len().div_ceil(MOST) {
        let from = MOST * run;
        let to = if a.len() - from < MOST { a.len() } else { from + MOST };
        let four = products(&a[from..to], &b[from..to]).residues();
        out += (four[0] + four[1]) + (four[2] + four[3]);
    }
    out
}
