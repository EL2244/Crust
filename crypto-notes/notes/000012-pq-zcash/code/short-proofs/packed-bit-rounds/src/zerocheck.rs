//! The prover's side of step 1: block variables first, with the first seven rounds computed on the grid {0, 1,
//! infinity}^7.
use crate::conj::apply_matrix;
use prover::{block::*, circuit::*, field::*, hash::V, verify::*};
use rayon::prelude::*;
use std::arch::x86_64::*;

type T3 = [F; 3];
const GRID: usize = 7;
/// Vectors per block in the tables Az, Bz.
const NV: usize = 2 * RW / 8;

/// The zerocheck's point r and the lane weight mu, from the challenge and a squaring function.
pub fn point<T: Clone>(nu: usize, rho: T, mut sq: impl FnMut(&T) -> T, constant: impl Fn(F) -> T) -> (Vec<T>, T) {
    let (mut r, mut p) = (vec![], rho);
    for b in 0..nu + 14 {
        if (nu..nu + 6).contains(&b) {
            r.push(constant(F::k(fixed_r(b - nu))));
        } else if b >= nu + 12 {
            let y = [F::Y, F::Y2][b - nu - 12];
            r.push(constant(y * (y + F::ONE).inv()));
        } else {
            r.push(p.clone());
            p = sq(&p);
        }
    }
    (r, p)
}

/// Sum over the 64 low word indices of e[w] times the field element read from three words of a AND b.
#[inline(always)]
unsafe fn leaf(t: &[V], e: &[[u64; 64]; 6]) -> F {
    let mut p = [[_mm512_setzero_si512(); 8]; 6];
    for v in 0..8 {
        let w = [0, 8, 16].map(|h| _mm512_and_si512(t[h + v], t[NV / 2 + h + v]));
        for k in 0..3 {
            p[k][v] = w[k];
        }
        p[3][v] = _mm512_xor_si512(w[0], w[1]);
        p[4][v] = _mm512_xor_si512(w[0], w[2]);
        p[5][v] = _mm512_xor_si512(w[1], w[2]);
    }
    let s: [__m128i; 6] = std::array::from_fn(|k| {
        let (x, y) = (p[k].as_ptr() as *const __m128i, e[k].as_ptr() as *const __m128i);
        let mut s = _mm_setzero_si128();
        for i in 0..32 {
            let (a, b) = (_mm_load_si128(x.add(i)), _mm_loadu_si128(y.add(i)));
            s = _mm_ternarylogic_epi64(s, _mm_clmulepi64_si128(a, b, 0), _mm_clmulepi64_si128(a, b, 0x11), 0x96);
        }
        s
    });
    let x = |a, b, c| _mm_ternarylogic_epi64(a, b, c, 0x96);
    Wide(x(s[0], _mm_xor_si128(s[5], s[1]), s[2]), x(s[3], s[0], s[5]), x(s[4], s[0], s[1])).red()
}
/// Visits the grid points over the m lowest block variables of t; digit 2 stands for infinity, where a linear function
/// takes its slope.
unsafe fn grid(t: &[V], m: usize, at: usize, scratch: &mut [V], e: &[[u64; 64]; 6], out: &mut [F]) {
    if m == 0 {
        out[at] = leaf(t, e);
        return;
    }
    let (h, step) = (NV << (m - 1), 3usize.pow(m as u32 - 1));
    let (lo, hi) = t.split_at(h);
    grid(lo, m - 1, at, scratch, e, out);
    grid(hi, m - 1, at + step, scratch, e, out);
    let (d, rest) = scratch.split_at_mut(h);
    for i in 0..h {
        d[i] = _mm512_xor_si512(lo[i], hi[i]);
    }
    grid(d, m - 1, at + 2 * step, rest, e, out);
}
/// Index in the grid of a Boolean point.
fn boolean(x: usize) -> usize {
    (0..GRID).fold(0, |s, b| s + (x >> b & 1) * 3usize.pow(b as u32))
}
fn add(mut a: Vec<F>, b: Vec<F>) -> Vec<F> {
    for (x, y) in a.iter_mut().zip(b) {
        *x += y;
    }
    a
}
fn add2(a: [F; 2], b: [F; 2]) -> [F; 2] {
    [a[0] + b[0], a[1] + b[1]]
}

/// (g_0, g_2) for a table whose current variable has stride u * n: n weights per pair of halves, each on a run of u
/// products.
fn message(t: &[T3], u: usize, n: usize, e: &[F]) -> [F; 2] {
    t.par_chunks(2 * u * n)
        .with_min_len(256)
        .zip(e.par_chunks(n))
        .map(|(p, e)| {
            let (lo, hi) = p.split_at(u * n);
            let (mut g0, mut g2) = (Wide::zero(), Wide::zero());
            for ((x, y), w) in lo.chunks(u).zip(hi.chunks(u)).zip(e) {
                let (mut s0, mut s2, mut c) = (Wide::zero(), Wide::zero(), F::ZERO);
                for (x, y) in x.iter().zip(y) {
                    s0.acc(x[0].wide(&x[1]));
                    s2.acc((x[0] + y[0]).wide(&(x[1] + y[1])));
                    c += x[2];
                }
                g0.acc((s0.red() + c).wide(w));
                g2.acc(s2.red().wide(w));
            }
            [g0.red(), g2.red()]
        })
        .reduce(|| [F::ZERO; 2], add2)
}
fn fold(t: &[T3], stride: usize, x: F) -> Vec<T3> {
    let mut o: Vec<T3> = zeroed(t.len() / 2);
    o.par_chunks_mut(stride).zip(t.par_chunks(2 * stride)).with_min_len(1.max(1024 / stride)).for_each(|(o, p)| {
        for (k, e) in o.iter_mut().enumerate() {
            *e = std::array::from_fn(|i| p[k][i] + x * (p[k][i] + p[stride + k][i]));
        }
    });
    o
}
fn even(t: &mut Vec<T3>, stride: usize) {
    let n = t.len().max(1).div_ceil(2 * stride) * 2 * stride;
    t.resize(n, [F::ZERO; 3]);
}

pub struct Outcome {
    pub xi: Vec<F>,
    /// (a_l, b_l) at xi for the bits, the plain lanes and the dot lane
    pub ev: Vec<F>,
    /// the witness bits summed over blocks off the zone with weights eq(xi, block), index 256 i + w
    pub zbar: Vec<F>,
}

/// ab holds Az and Bz, 384 words a block, zero on the zone. send takes (g_1, g_2) and returns the challenge.
pub fn prove(sh: &Shape, wit: &Witness, ab: Vec<u64>, r: &[F], mu: &[F], mut send: impl FnMut([F; 2]) -> F) -> Outcome {
    let (nu, ln, st) = (sh.nb, sh.lanes, sh.stride());
    let k = GRID.min(nu);
    let groups = wit.used.div_ceil(1 << k);
    let eq = |r: &[F]| eq_table(r, F::ONE);
    let (ei, ew) = (eq(&r[nu..nu + 6]), eq(&r[nu + 6..]));
    let e: [[u64; 64]; 6] = {
        let w: Vec<F> = (0..64).map(|j| ei[0] * ew[j]).collect();
        std::array::from_fn(|q| {
            std::array::from_fn(|j| {
                let [a, b, c] = w[j].0;
                [a, b, c, a ^ b, a ^ c, b ^ c][q]
            })
        })
    };
    // Off the Boolean points, c has no part in the quadratic. On them a b = c, and those values are the sums of c.
    let (n3, eh) = (3usize.pow(k as u32), eq(&r[k..nu]));
    let mut cs = vec![F::ZERO; groups << k];
    let mut cur = ab
        .par_chunks(2 * RW << k)
        .zip(cs.par_chunks_mut(1 << k))
        .zip(&eh)
        .map_init(
            || (vec![unsafe { _mm512_setzero_si512() }; NV << (k + 1)], vec![F::ZERO; n3]),
            |(buf, out), ((a, c), w)| unsafe {
                let (t, scratch) = buf.split_at_mut(NV << k);
                for (i, v) in t.iter_mut().enumerate() {
                    *v = _mm512_loadu_si512(a.as_ptr().add(8 * i) as *const _);
                }
                grid(t, k, 0, scratch, &e, out);
                for x in 0..1 << k {
                    c[x] = std::mem::take(&mut out[boolean(x)]);
                }
                out.iter().map(|x| *x * *w).collect::<Vec<F>>()
            },
        )
        .reduce_with(add)
        .unwrap();
    drop(ab);
    let mut lanes: Vec<Vec<T3>> =
        (0..ln).map(|l| wit.ab[l].par_iter().map(|&(a, b)| [a, b, a * b]).collect()).collect();
    lanes.push(
        wit.ab[ln]
            .par_chunks(8)
            .flat_map_iter(|g| {
                let s = g.iter().fold(F::ZERO, |s, x| s + x.0 * x.1);
                g.iter().enumerate().map(move |(i, x)| [x.0, x.1, if i == 0 { s } else { F::ZERO }])
            })
            .collect(),
    );
    let (mut claim, mut xi) = (vec![F::ZERO; ln + 2], vec![]);
    let (mut zg, mut wide, mut block, mut zbar): (Vec<F>, Vec<Vec<[F; 2]>>, Vec<T3>, Vec<F>) = Default::default();
    let nr = 64 * RW;
    for b in 0..nu + 14 {
        if b == k {
            // sum each group of blocks against the challenges so far, and apply A and B; a carries the weights of the
            // later variables
            let el = eq(&xi);
            let mut e0 = el.clone();
            for x in e0[..sh.zb()].iter_mut() {
                *x = F::ZERO;
            }
            let maps = [e0, el.clone()].map(|w| w.chunks(64).map(LinMap::new).collect::<Vec<_>>());
            zg = zeroed(groups * 64 * st);
            wide = (0..groups).map(|_| zeroed(if k < nu { nr } else { 0 })).collect();
            zg.par_chunks_mut(64 * st).zip(&mut wide).enumerate().for_each_init(
                || vec![F::ZERO; 1 << 14],
                |z, (g, (zc, o))| unsafe {
                    for j in (0..st).step_by(8) {
                        for (q, lm) in maps[(g > 0) as usize].iter().enumerate() {
                            let mut t: [V; 64] = std::array::from_fn(|u| {
                                _mm512_loadu_si512(wit.w.as_ptr().add(((g << k) + 64 * q + u) * st + j) as *const _)
                            });
                            transpose64(&mut t);
                            for i in 0..64 {
                                let x: [u64; 8] = std::mem::transmute(t[i]);
                                for l in 0..8 {
                                    let y = lm.word(0, x[l]);
                                    if q == 0 { z[256 * i + j + l] = y } else { z[256 * i + j + l] += y }
                                }
                            }
                        }
                    }
                    for i in 0..64 {
                        zc[i * st..(i + 1) * st].copy_from_slice(&z[256 * i..256 * i + st]);
                    }
                    if k < nu {
                        apply_matrix(0, z, |i, w, s| o[RW * i + w][0] = s * ei[i] * ew[w]);
                        apply_matrix(1, z, |i, w, s| o[RW * i + w][1] = s);
                    }
                },
            );
            cs = cs.chunks(1 << k).map(|c| dot(c, &el)).collect();
        }
        if b == nu {
            // one block is left
            let e = eq(&xi[k..]);
            zbar = vec![F::ZERO; 1 << 14];
            zbar.par_chunks_mut(256).enumerate().for_each(|(i, o)| {
                for w in 0..st {
                    let mut s = Wide::zero();
                    for g in 0..groups {
                        s.acc(zg[(64 * g + i) * st + w].wide(&e[g]));
                    }
                    o[w] = s.red();
                }
            });
            zg = vec![];
            block = vec![[F::ZERO; 3]; 1 << 14];
            for m in 0..3 {
                apply_matrix(m, &zbar, |i, w, s| block[i + 64 * w][m] = s);
            }
            for (i, x) in lanes[ln].iter_mut().enumerate() {
                let d = dot_w(i % 8);
                *x = [x[0].mulk(d), x[1], x[2].mulk(d)];
            }
        }
        // (g_0, g_2) of each part that reads variable b
        let mut g: Vec<Option<[F; 2]>> = vec![None; ln + 2];
        g[0] = Some(if b < k {
            let e = eq(&r[b + 1..k]);
            [0, 2].map(|d| e.iter().enumerate().fold(F::ZERO, |s, (x, w)| s + *w * cur[d + 3 * boolean(x)]))
        } else if b < nu {
            if wide.len() % 2 == 1 {
                wide.push(vec![[F::ZERO; 2]; nr]);
                cs.push(F::ZERO);
            }
            wide.par_chunks(2)
                .zip(cs.par_chunks(2))
                .zip(eq(&r[b + 1..nu]))
                .map(|((p, c), w)| {
                    let (mut s0, mut s2) = (Wide::zero(), Wide::zero());
                    for (x, y) in p[0].iter().zip(&p[1]) {
                        s0.acc(x[0].wide(&x[1]));
                        s2.acc((x[0] + y[0]).wide(&(x[1] + y[1])));
                    }
                    [(s0.red() + c[0]) * w, s2.red() * w]
                })
                .reduce(|| [F::ZERO; 2], add2)
        } else {
            message(&block, 1, 1, &eq(&r[b + 1..]))
        });
        let stride = |l: usize| {
            if b >= nu {
                1
            } else if l == ln {
                32
            } else {
                4
            }
        };
        if b < nu {
            let e = eq(&[&r[nu + 6..nu + 8], &r[b + 1..nu]].concat());
            for l in 0..=ln {
                even(&mut lanes[l], stride(l));
                g[l + 1] = Some(message(&lanes[l], stride(l) / 4, 4, &e));
            }
        } else if b < nu + 8 {
            for l in 0..=ln {
                if b >= nu + if l == ln { 3 } else { 6 } {
                    g[l + 1] = Some(message(&lanes[l], 1, 1, &eq(&r[b + 1..nu + 8])));
                }
            }
        }
        // each part keeps its own claim, from which g_1 follows
        let inv = r[b].inv();
        let g1: Vec<F> = (0..ln + 2).map(|l| g[l].map_or(F::ZERO, |h| (claim[l] + h[0]) * inv + h[1])).collect();
        let x = send(
            (0..ln + 2).fold([F::ZERO; 2], |s, l| add2(s, [mu[l] * g1[l], mu[l] * g[l].map_or(F::ZERO, |h| h[1])])),
        );
        xi.push(x);
        for l in 0..ln + 2 {
            if let Some(h) = g[l] {
                claim[l] = h[0] + x * (g1[l] + x * h[1]);
                if l > 0 {
                    lanes[l - 1] = fold(&lanes[l - 1], stride(l - 1), x);
                }
            }
        }
        if b < k {
            let q = x * x + x;
            cur = cur.chunks(3).map(|p| p[0] + x * (p[0] + p[1]) + q * p[2]).collect();
        } else if b < nu {
            if b + 1 < nu {
                wide = wide
                    .into_par_iter()
                    .chunks(2)
                    .map(|mut p| {
                        let hi = p.pop().unwrap();
                        let mut lo = p.pop().unwrap();
                        for (a, b) in lo.iter_mut().zip(&hi) {
                            *a = [a[0] + x * (a[0] + b[0]), a[1] + x * (a[1] + b[1])];
                        }
                        lo
                    })
                    .collect();
                cs = cs.chunks(2).map(|p| p[0] + x * (p[0] + p[1])).collect();
            } else {
                wide = vec![];
            }
        } else {
            block = fold(&block, 1, x);
        }
    }
    let ev = std::iter::once(&block).chain(&lanes).flat_map(|t| [t[0][0], t[0][1]]).collect();
    Outcome { xi, ev, zbar }
}
