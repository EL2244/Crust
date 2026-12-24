//! The nonce of one attempt, built on the latent as in Glaze: an integer draw n_0, the centre
//! n_0 + X (kappa^-1 g_0 - phi X^T Sigma_0^-1 n_0), and a rounding of deviation 16 around it. Products in the ring are
//! exact, and the scale of the rest is divided out last.
pub mod late;

use crate::key::Group;
use crate::key::Turn;
use crate::params::CELL;
use crate::params::K;
use crate::params::L;
use crate::params::Q;
use crate::params::Row;
use crate::round::Rounder;
use crate::shape;
use crate::shape::Shape;
use crate::stream::Four;
use crate::stream::LANES;
use crate::stream::WORDS;
use crate::wide;
use crate::wide::Divisor;
use glaze::draw::Draw;
use glaze::nonce::Nonce;
use glaze::ring;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The next 64 bytes.
fn secret(r: &mut Draw) -> Zeroizing<[u8; 64]> {
    let mut out = Zeroizing::new([0; 64]);
    r.fill(&mut out[..]);
    out
}

/// The sampler of n_0 and the rounder.
pub struct Samplers {
    variances: [i64; 2],
    shape: gauss::Shape,
    rounder: Rounder,
    /// The count of first tries of a draw that a test takes as failed.
    #[cfg(test)]
    spoil: usize,
}

impl Samplers {
    /// For a row.
    pub fn new(row: &Row) -> Samplers {
        let v = shape::variances(row);
        let shape = gauss::Shape::new((v[0] as u64, 1), (v[1] as u64, 1), L, K);
        Samplers {
            variances: v,
            shape,
            rounder: Rounder::new(),
            #[cfg(test)]
            spoil: 0,
        }
    }

    /// One draw of n_0. Four streams on 64 fresh secret bytes give its blocks in turn. A failed draw is
    /// dropped whole, so its verdict is opened.
    fn draw(&self, r: &mut Draw) -> Zeroizing<Vec<[i64; 256]>> {
        let mut blocks = Zeroizing::new(vec![[0u8; 136]; self.shape.blocks()]);
        let mut small = Zeroizing::new(vec![[0i32; 256]; L + K]);
        #[cfg(test)]
        let mut left = self.spoil;
        loop {
            let mut four = Four::private("pingo/sample", &secret(r));
            for turn in 0..blocks.len() / LANES {
                let words = four.block();
                for l in 0..LANES {
                    for w in 0..WORDS {
                        blocks[LANES * turn + l][8 * w..8 * w + 8]
                            .copy_from_slice(&words[w][l].to_le_bytes());
                    }
                }
            }
            let (one, two) = small.split_at_mut(L);
            let good = self.shape.sample(&blocks, one, two);
            #[cfg(test)]
            let good = good && tests::unspoiled(&mut left);
            if ct::open(good) {
                break;
            }
        }
        let mut out = Zeroizing::new(vec![[0i64; 256]; L + K]);
        for j in 0..L + K {
            for i in 0..256 {
                out[j][i] = small[j][i] as i64;
            }
        }
        out
    }
}

/// Bits of a part of p.
const PART: u32 = 26;

/// The centres with 64 bits after the point, from the first 256 coordinates of the latent (80 bits after the point)
/// and the integer draw.
pub fn centres(s: &Shape, v: &[i64; 2], g0: &[i128], n0: &[[i64; 256]]) -> Zeroizing<Vec<[i128; 256]>> {
    // w = X^T Sigma_0^-1 n_0 with 96 bits after the point, by two divisions of 48 bits.
    let mut w = Zeroizing::new([0i128; 256]);
    for part in 0..2 {
        let (from, to) = if part == 0 { (0, L) } else { (L, L + K) };
        let mut sum = Zeroizing::new([0i64; 256]);
        for j in from..to {
            wide::add_small(&Zeroizing::new(ring::adjoint_int(&s.rest[j])), &n0[j], &mut sum);
        }
        let by = Divisor::new((s.scale * v[part]) as u64);
        for i in 0..256 {
            let (high, left) = by.divide((sum[i] as i128) << 48);
            w[i] += (high << 48) + by.divide(left << 48).0;
        }
    }
    // p = kappa^-1 g_0 - phi w with 80 bits after the point lies below 2^100 in size, and is cut into four parts.
    let (head, tail) =
        (Zeroizing::new(wide::long(&s.inverse, g0)), Zeroizing::new(wide::long(&s.phi, &w[..])));
    let mut p = Zeroizing::new([[0i64; 4]; 512]);
    for i in 0..256 {
        let x = head[i].up(16).minus(tail[i]).down(112);
        for a in 0..4 {
            let part = (x >> (PART * a as u32)) as i64;
            p[255 - i][a] = if a < 3 { part & ((1 << PART) - 1) } else { part };
            p[511 - i][a] = p[255 - i][a].wrapping_neg();
        }
    }
    let by = Divisor::new(s.scale as u64);
    let mut out = Zeroizing::new(vec![[0i128; 256]; L + K]);
    let mut sums = Zeroizing::new([[0i64; 4]; 256]);
    for j in 0..L + K {
        wide::four_small(&s.rest[j], &p, &mut sums);
        for i in 0..256 {
            let mut x = 0i128;
            for a in 0..4 {
                x = x.wrapping_add((sums[i][a] as i128) << (PART * a as u32));
            }
            out[j][i] = ((n0[j][i] as i128) << 64).wrapping_add(by.divide(x >> 16).0);
        }
    }
    out
}

/// floor(w / 8184) for w below q, by a product.
fn cell(w: u32) -> u16 {
    const INVERSE: u64 = (1 << 40) / CELL as u64 + 1;
    ((w as u64 * INVERSE) >> 40) as u16
}

/// Writes the cells of an image, and says whether a coefficient is q - 1, which lies in no cell.
fn cells(w: &[[u32; 256]], out: &mut [[u16; 256]]) -> bool {
    let mut top = false;
    for j in 0..K {
        for i in 0..256 {
            top |= w[j][i] as i64 == Q - 1;
            out[j][i] = cell(w[j][i]);
        }
    }
    top
}

/// Builds the nonce from the first 256 coordinates of the latent. It draws again while a coefficient of the image is
/// q - 1, and this event is opened.
pub fn build(r: &mut Draw, g: &Group, t: &Turn, g0: &[i128]) -> Nonce {
    let s = &g.samplers;
    loop {
        let c = centres(&t.shape, &s.variances, g0, &s.draw(r));
        let mut out = Nonce { y: vec![[0; 256]; L + K], cells: vec![[0; 256]; K] };
        s.rounder.all(&secret(r), &c, &mut out.y);
        let mut w = g.public.image(&out.y);
        let top = cells(&w, &mut out.cells);
        w.zeroize();
        if !ct::open(top) {
            return out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    pub fn unspoiled(left: &mut usize) -> bool {
        core::mem::replace(left, left.saturating_sub(1)) == 0
    }

    /// After failed draws, the value is that of the next draw on fresh bytes.
    #[test]
    fn a_failed_draw_is_dropped_whole() {
        let mut s = Samplers::new(&crate::params::row(5, 7, 3).unwrap());
        let mut r = Draw::new("pingo/test", &[b"failed"]);
        let each: Vec<_> = (0..3).map(|_| s.draw(&mut r)).collect();
        assert!(each[0] != each[1] && each[1] != each[2]);
        for failed in 0..3 {
            s.spoil = failed;
            assert_eq!(s.draw(&mut Draw::new("pingo/test", &[b"failed"])), each[failed]);
        }
    }

    #[test]
    fn the_last_value_lies_in_no_cell() {
        let (mut w, mut out) = ([[Q as u32 - 2; 256]; K], [[0; 256]; K]);
        assert!(!cells(&w, &mut out) && out == [[1023; 256]; K]);
        for (j, i) in [(0, 0), (3, 100), (K - 1, 255)] {
            w[j][i] += 1;
            assert!(cells(&w, &mut out));
            w[j][i] -= 1;
        }
    }

    /// The centres are those of the program in exact integers, at the largest scale of a rest.
    #[test]
    fn centres_are_exact() {
        use num_bigint::BigInt;
        let mut d = Draw::new("pingo/test", &[b"centres"]);
        let mut signed = |bits: u32| ((d.u64() as u128) << 64 | d.u64() as u128) as i128 >> (127 - bits);
        let times = |a: &[BigInt], b: &[BigInt]| -> Vec<BigInt> {
            let term = |k: usize, i: usize| if i <= k { &a[i] * &b[k - i] } else { -&a[i] * &b[256 + k - i] };
            (0..256).map(|k| (0..256).map(|i| term(k, i)).sum()).collect()
        };
        let down = |x: BigInt, by: i128| (&x - ((&x % by) + by) % by) / by;
        let big = |a: &[i64; 256]| a.map(BigInt::from);
        let (scale, v) = (2520 << 10, [812_132_352, 22_234_799]);
        let mut adjoint = |bits| {
            let half: [i128; 128] = core::array::from_fn(|_| signed(bits));
            core::array::from_fn(|i| {
                if i < 128 {
                    half[i]
                } else if i == 128 {
                    0
                } else {
                    -half[256 - i]
                }
            })
        };
        let (inverse, phi) = (adjoint(100), adjoint(106));
        let mut poly = |bits| core::array::from_fn(|_| signed(bits) as i64);
        let rest: Vec<[i64; 256]> = (0..11).map(|j| poly(if j < L { 24 } else { 22 })).collect();
        let n0: Vec<[i64; 256]> = (0..11).map(|j| poly(if j < L { 16 } else { 13 })).collect();
        let g0: Vec<i128> = (0..256).map(|_| signed(82)).collect();
        let s = Shape { rest, scale, kappa: [0; 256], inverse, phi };
        let mut w = vec![BigInt::from(0); 256];
        for (part, range) in [(0, 0..L), (1, L..L + K)] {
            let all: Vec<_> =
                range.map(|j| times(&big(&ring::adjoint_int(&s.rest[j])), &big(&n0[j]))).collect();
            for i in 0..256 {
                w[i] += down(all.iter().map(|p| &p[i]).sum::<BigInt>() << 96, (scale * v[part]) as i128);
            }
        }
        let head = times(&inverse.map(BigInt::from), &g0.iter().map(|&x| x.into()).collect::<Vec<_>>());
        let tail = times(&phi.map(BigInt::from), &w);
        let pull: Vec<BigInt> = (0..256).map(|i| ((&head[i] << 16) - &tail[i]) >> 112).collect();
        let got = centres(&s, &v, &g0, &n0);
        for j in 0..L + K {
            let moved = times(&big(&s.rest[j]), &pull);
            for i in 0..256 {
                let want = (BigInt::from(n0[j][i]) << 64) + down(moved[i].clone(), (scale as i128) << 16);
                assert_eq!(BigInt::from(got[j][i]), want);
            }
        }
    }

    #[test]
    fn cells_are_quotients() {
        assert!((0..Q as u32).all(|w| cell(w) as u32 == w / CELL as u32));
    }
}
