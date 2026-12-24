//! The Reed-Solomon encoder: values of short polynomials at the points of a long transform, W cosets at a time.
use crate::zq::{csub, Tw, Zq};
use alloc::vec::Vec;
use sylvanite_ct::{barrier64, wasm_barrier64};

/// Multipliers for W lanes, a and b as in Tw.
#[derive(Clone, Copy)]
pub struct TwW<const W: usize> {
    pub a: [u64; W],
    pub b: [u64; W],
}

fn tw_lanes<const W: usize>(z: &Zq, r: &[u64], base: usize, step: usize) -> TwW<W> {
    let mut a = [0u64; W];
    let mut b = [0u64; W];
    let mut l = 0;
    while l < W {
        let t = z.tw(r[base + l * step]);
        a[l] = t.a;
        b[l] = t.b;
        l += 1;
    }
    TwW { a, b }
}

fn coset_fill<const W: usize>(z: &Zq, r: &[u64], t: &mut Vec<TwW<W>>, k0: usize, nb: usize) {
    let mut g = 0;
    while g < nb {
        t[nb + g] = tw_lanes(z, r, k0 * nb + g, nb);
        g += 1;
    }
}

fn tw_table<const W: usize>(z: &Zq, r: &[u64], t: &mut Vec<TwW<W>>, k0: usize, nc: usize) {
    let mut nb = 1;
    while nb < nc {
        coset_fill(z, r, t, k0, nb);
        nb *= 2;
    }
}

/// Tables for cosets c0 .. c0 + W, each of 2^lc consecutive outputs of the transform with root table r.
pub fn coset_tw<const W: usize>(z: &Zq, r: &[u64], lc: usize, c0: usize) -> Vec<TwW<W>> {
    let nc = 1usize << lc;
    let k0 = (r.len() >> lc) + c0;
    let mut t = alloc::vec![TwW { a: [0u64; W], b: [0u64; W] }; nc];
    tw_table(z, r, &mut t, k0, nc);
    t
}

#[inline(always)]
fn ct_lanes<const W: usize>(z: &Zq, w: &TwW<W>, x: &[u64; W], y: &[u64; W]) -> ([u64; W], [u64; W]) {
    let mut u = [0u64; W];
    let mut v = [0u64; W];
    let mut l = 0;
    while l < W {
        let t = z.mul_lazy(Tw { a: w.a[l], b: w.b[l] }, y[l]);
        u[l] = wasm_barrier64(x[l] + t);
        v[l] = wasm_barrier64(x[l] + 2 * z.q - t);
        l += 1;
    }
    (u, v)
}

/// Returns i. It keeps the compiler from vectorising across a loop whose body is already W lanes wide.
#[inline(always)]
fn hold(i: usize) -> usize {
    barrier64(i as u64) as usize
}

#[inline(always)]
fn ct_block_w<const W: usize>(z: &Zq, w: &TwW<W>, a: &mut [[u64; W]], s: usize, e: usize, h: usize) {
    let mut j = s;
    while j < e {
        let (u, v) = ct_lanes(z, w, &a[j], &a[j + h]);
        a[j] = u;
        a[j + h] = v;
        j = hold(j + 1);
    }
}

#[inline(always)]
fn ct_layer_w<const W: usize>(z: &Zq, t: &[TwW<W>], a: &mut [[u64; W]], nb: usize, h: usize) {
    let mut b = 0;
    while b < nb {
        let s = 2 * h * b;
        ct_block_w(z, &t[nb + b], a, s, s + h, h);
        b += 1;
    }
}

/// The last layer, with reduced outputs.
#[inline(always)]
fn last_layer<const W: usize>(z: &Zq, t: &[TwW<W>], a: &mut [[u64; W]], nb: usize) {
    let mut b = 0;
    while b < nb {
        let (u, v) = ct_lanes(z, &t[nb + b], &a[2 * b], &a[2 * b + 1]);
        a[2 * b] = canon_lanes(z, &u);
        a[2 * b + 1] = canon_lanes(z, &v);
        b = hold(b + 1);
    }
}

#[inline(always)]
fn canon_lanes<const W: usize>(z: &Zq, x: &[u64; W]) -> [u64; W] {
    let mut u = [0u64; W];
    let mut l = 0;
    while l < W {
        u[l] = wasm_barrier64(csub(z.q, z.trim(x[l])));
        l += 1;
    }
    u
}

/// out[j] = out[j + h] = row[j] in every lane for j < h = out.len() / 2, and zero past the end of row.
#[inline(always)]
fn spread<const W: usize>(row: &[u64], out: &mut [[u64; W]]) {
    let h = out.len() / 2;
    let mut j = 0;
    while j < h {
        let x = if j < row.len() { row[j] } else { 0 };
        out[j] = [x; W];
        out[j + h] = [x; W];
        j = hold(j + 1);
    }
}

/// The first layer after spread: only entries of row past h need a product.
#[inline(always)]
fn first_layer<const W: usize>(z: &Zq, w: &TwW<W>, row: &[u64], out: &mut [[u64; W]]) {
    let h = out.len() / 2;
    let mut j = h;
    while j < row.len() {
        out[j] = [row[j]; W];
        j = hold(j + 1);
    }
    if row.len() > h {
        ct_block_w(z, w, out, 0, row.len() - h, h);
    }
}

#[inline(always)]
fn encode<const W: usize>(z: &Zq, t: &[TwW<W>], row: &[u64], out: &mut [[u64; W]]) {
    spread(row, out);
    first_layer(z, &t[1], row, out);
    let mut h = out.len() / 4;
    let mut nb = 2;
    while h > 1 {
        ct_layer_w(z, t, out, nb, h);
        h /= 2;
        nb *= 2;
    }
    last_layer(z, t, out, nb);
}

/// out[x][l] = row(point((c0 + l) * 2^lc + x)) for t = coset_tw(z, r, lc, c0), 2 <= lc <= 15.
/// out has 2^lc entries and row at most that many.
pub fn rs_encode<const W: usize>(z: &Zq, t: &[TwW<W>], row: &[u64], out: &mut [[u64; W]]) {
    sylvanite_ct::avx2! { out =>
        // Two copies of the code, each with the flag known to the compiler.
        if z.small {
            encode(&Zq { small: true, ..*z }, t, row, out);
        } else {
            encode(&Zq { small: false, ..*z }, t, row, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ntt::roots;

    /// The evaluation point of output i.
    fn point(z: &Zq, r: &[u64], i: usize) -> u64 {
        let x = r[(r.len() + i) / 2];
        if i % 2 == 0 { x } else { z.neg(x) }
    }

    fn eval(z: &Zq, a: &[u64], x: u64) -> u64 {
        a.iter().rev().fold(0, |r, &c| z.add(z.mul(r, x), c))
    }

    fn psi(z: &Zq, logn: usize) -> u64 {
        (2..).map(|g| z.pow(g, (z.q - 1) >> (logn + 1))).find(|&p| z.pow(p, 1 << logn) == z.q - 1).unwrap()
    }

    #[test]
    fn encoder_evaluates() {
        for q in [1073479681u64, 35154307317761, 32712 << 32 | 1, 65485 << 32 | 1] {
            let z = Zq::new(q);
            assert_eq!(z.pow(3, q - 1), 1, "a prime");
            let val = |i: usize| if i % 7 == 0 { q - 1 } else { z.reduce((i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15)) };
            let r = roots(&z, 13, psi(&z, 13));
            for (lc, len) in [(2, 4), (5, 9), (6, 54), (7, 71), (7, 128), (7, 0)] {
                let row: Vec<u64> = (0..len).map(val).collect();
                let mut out = alloc::vec![[1u64; 4]; 1 << lc];
                rs_encode(&z, &coset_tw::<4>(&z, &r, lc, 8), &row, &mut out);
                for x in 0..1 << lc {
                    assert!((0..4).all(|l| out[x][l] == eval(&z, &row, point(&z, &r, ((8 + l) << lc) + x))));
                }
            }
        }
    }

    #[test]
    fn a_layer_adds_at_most_2q() {
        let z = Zq::new(65485 << 32 | 1);
        let (u, v) = ct_lanes(&z, &tw_lanes(&z, &[2, 3, z.q / 3, z.q - 1], 0, 1), &[7; 4], &[1, z.q / 2, z.q / 5, z.q - 1]);
        assert!(u.iter().chain(&v).all(|&x| x <= 7 + 2 * z.q));
    }
}
