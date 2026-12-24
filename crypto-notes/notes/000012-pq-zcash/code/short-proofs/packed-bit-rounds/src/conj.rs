//! The conjugate transform (Lemma 4) and the block matrix (Section C).
use crate::twist::*;
use prover::{block::*, field::*, hash::V};
use std::arch::x86_64::*;
use std::sync::OnceLock;

/// Given the images of the unit vectors under a bijection, the images under its inverse.
fn invert(img: &[u64; 64]) -> [u64; 64] {
    let mut m: Vec<(u64, u64)> = (0..64).map(|i| (img[i], 1 << i)).collect();
    for c in 0..64 {
        let p = (c..64).find(|&r| m[r].0 >> c & 1 == 1).unwrap();
        m.swap(c, p);
        for r in 0..64 {
            if r != c && m[r].0 >> c & 1 == 1 {
                m[r] = (m[r].0 ^ m[c].0, m[r].1 ^ m[c].1);
            }
        }
    }
    std::array::from_fn(|i| m[i].1)
}
fn trace_k(x: u64) -> u64 {
    let (mut s, mut t) = (0, x);
    for _ in 0..64 {
        s ^= t;
        t = kmul(t, t);
    }
    s
}

struct Tables {
    dual: [u64; 64],
    to_dual: WordMap,
    to_eps: WordMap,
    tw: Vec<Vec<u64>>,
}
fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let dual = invert(&std::array::from_fn(|i| (0..64).fold(0, |s, k| s | trace_k(kmul(1 << i, 1 << k)) << k)));
        let c: Vec<u64> = (0..6).map(|b| cantor()[1 << b]).collect();
        let eps = std::array::from_fn(|p| (0..6).fold(1, |s, b| if p >> b & 1 == 1 { kmul(s, c[b]) } else { s }));
        let tw = (0..6).map(|b| (0..1 << b).map(|j| frob(F::k(c[b]), -j).0[0]).collect()).collect();
        Tables { dual, to_dual: WordMap::new(&dual), to_eps: WordMap::new(&invert(&eps)), tw }
    })
}
/// The basis d_i dual to X^i for the trace form.
pub fn dual_basis() -> &'static [u64; 64] {
    &tables().dual
}

/// For each word w < n, the sums over i of sigma^-j(a[256 i + w]) k_i for j < 64, with k_i = d_i if dual and X^i
/// otherwise.
pub fn transform(a: &[F], n: usize, dual: bool) -> Vec<[F; 64]> {
    let t = tables();
    let mut out = vec![[F::ZERO; 64]; n.div_ceil(8) * 8];
    for (g, o) in out.chunks_mut(8).enumerate() {
        for h in 0..3 {
            let mut m: [V; 64] = std::array::from_fn(|i| {
                let x: [u64; 8] = std::array::from_fn(|l| t.to_eps.apply(a[256 * i + 8 * g + l].0[h]));
                unsafe { _mm512_loadu_si512(x.as_ptr() as *const _) }
            });
            unsafe { transpose64(&mut m) };
            for p in 0..64 {
                let x: [u64; 8] = unsafe { std::mem::transmute(m[p]) };
                for l in 0..8 {
                    o[l][p].0[h] = if dual { t.to_dual.apply(x[l]) } else { x[l] };
                }
            }
        }
        for v in o.iter_mut() {
            for b in 0..6 {
                for p in (0..64).filter(|p| p >> b & 1 == 0) {
                    let (q, k) = (p | 1 << b, t.tw[b][p & ((1 << b) - 1)]);
                    v[p] += v[q].mulk(k);
                    let u = v[p];
                    v[q] += u;
                }
            }
            for j in 0..64 {
                v[j] = y_power(v[j], -(j as i32));
            }
        }
    }
    out.truncate(n);
    out
}

/// The table m-hat for selector weights sel and the point (xi, xw) on one block's rows.
pub fn m_hat(sel: [F; 3], xi: &[F], xw: &[F]) -> Vec<[F; 64]> {
    transform(&left_mul(sel, &eq_table(xi, F::ONE), &eq_table(xw, F::ONE)), J_AUX, true)
}

/// Entry j is the sum over w of m[w][j] e[w].
pub fn contract(m: &[[F; 64]], e: &[F]) -> [F; 64] {
    let mut s = [Wide::zero(); 64];
    for (r, x) in m.iter().zip(e) {
        for j in 0..64 {
            s[j].acc(r[j].wide(x));
        }
    }
    s.map(|w| w.red())
}

/// Entry j is the sum over blocks of sigma^-j(u(block)) eq(c, block), for u = eq(x) with the first 2^k0 blocks taken
/// out if zone = Some(k0).
pub fn block_factor(x: &[F], zone: Option<usize>, c: &[F]) -> [F; 64] {
    let n = x.len().max(c.len());
    let at = |v: &[F], b: usize| *v.get(b).unwrap_or(&F::ZERO);
    let (mut all, mut z) = ([F::ONE; 64], [if zone.is_some() { F::ONE } else { F::ZERO }; 64]);
    for b in (0..n).rev() {
        let (s, cb) = (inverse_conjugates(at(x, b)), at(c, b) + F::ONE);
        if zone == Some(b + 1) {
            for j in 0..64 {
                all[j] += z[j];
            }
        }
        for j in 0..64 {
            all[j] = all[j] * (s[j] + cb);
            if zone.is_some_and(|k| b >= k) {
                z[j] = z[j] * (s[j] + F::ONE) * cb;
            }
        }
    }
    all
}

/// Matrix k of the block applied to a table over F with index 256 i + w; calls f(i, w, value) on the 192 words of rows.
#[inline(always)]
pub fn apply_matrix(k: usize, z: &[F], mut f: impl FnMut(usize, usize, F)) {
    let m = mats();
    assert!(z.len() >= 1 << 14);
    for i in 0..64 {
        for w in 0..RW {
            let r = ix(w, i);
            let mut s = F::ZERO;
            for &y in &m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize] {
                s += unsafe { *z.get_unchecked(y as usize) };
            }
            f(i, w, s);
        }
    }
}

/// The byte tables of the F2-linear map x -> sum_j c_j sigma^j(x), or sigma^-j if inverse.
pub fn frobenius_sum(c: &[F], inverse: bool) -> LinMap {
    static B: OnceLock<[Vec<[F; 64]>; 2]> = OnceLock::new();
    let b = B.get_or_init(|| {
        [conjugates, inverse_conjugates].map(|f| {
            (0..192)
                .map(|i| {
                    let mut e = F::ZERO;
                    e.0[i / 64] = 1 << (i % 64);
                    f(e)
                })
                .collect()
        })
    });
    LinMap::new(&b[inverse as usize].iter().map(|e| prover::verify::dot(e, c)).collect::<Vec<_>>())
}
#[inline(always)]
pub fn apply_map(m: &LinMap, x: F) -> F {
    m.word(0, x.0[0]) + m.word(1, x.0[1]) + m.word(2, x.0[2])
}
