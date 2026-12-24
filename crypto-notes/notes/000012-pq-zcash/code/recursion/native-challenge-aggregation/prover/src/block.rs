//! The 2^14-bit block: one BLAKE3 compression, a 1-of-3 child selector, a 64-bit adder and a 64-bit AND.
use crate::field::*;
use crate::hash::*;
use std::sync::OnceLock;
pub const J_M: usize = 168;
pub const J_K: usize = 176;
pub const J_CUR: usize = 180;
pub const J_OUT: usize = 184;
pub const J_T: usize = 188;
pub const J_LF: usize = 189;
pub const J_CTL: usize = 190;
pub const J_CIN: usize = 191;
pub const J_X: usize = 192;
pub const J_Y: usize = 193;
pub const J_C: usize = 194;
pub const J_CO: usize = 195;
pub const J_AND: usize = 196;
pub const J_AUX: usize = 197;
pub const J_IO: usize = 168;
pub const RW: usize = 192;
const fn child(j: usize) -> usize {
    [J_K, J_M, J_M + 4][j]
}

/// Fill the derived words of z from its inputs and write the columns Az, Bz (RW words each).
pub fn trace(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
    let m: [u32; 16] = std::array::from_fn(|i| (z[J_M + i / 2] >> (32 * (i & 1))) as u32);
    let one = 0u32.wrapping_sub((z[J_CTL] & 1) as u32);
    let mut v: [u32; 16] = std::array::from_fn(|i| {
        if i < 8 {
            (z[J_K + i / 2] >> (32 * (i & 1))) as u32
        } else if i < 12 {
            IV[i - 8] & one
        } else {
            (z[J_T + (i - 12) / 2] >> (32 * (i & 1))) as u32
        }
    });
    let mut zz = [0u32; 336];
    let mut aa = [0u32; 336];
    let mut bb = [0u32; 336];
    let mut q = 0;
    const L: u32 = 0x7fffffff;
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            for hf in 0..2 {
                let mm = m[SCHED[r][2 * g + hf]];
                aa[q] = v[ia] ^ mm;
                bb[q] = v[ib] ^ mm;
                let mj = (aa[q] & bb[q]) ^ mm;
                zz[q] = mj;
                let s = v[ia] ^ v[ib] ^ mm;
                let y = mj << 1;
                let o = s.wrapping_add(y);
                zz[q + 1] = o;
                aa[q + 1] = (o ^ y) & L;
                bb[q + 1] = (o ^ s) & L;
                v[ia] = o;
                v[id] = (v[id] ^ o).rotate_right([16, 8][hf]);
                let o = v[ic].wrapping_add(v[id]);
                zz[q + 2] = o;
                aa[q + 2] = (o ^ v[id]) & L;
                bb[q + 2] = (o ^ v[ic]) & L;
                v[ic] = o;
                v[ib] = (v[ib] ^ o).rotate_right([12, 7][hf]);
                q += 3;
            }
        }
    }
    let p = |x: &[u32], j: usize| x[2 * j] as u64 | (x[2 * j + 1] as u64) << 32;
    for j in 0..168 {
        z[j] = p(&zz, j);
        a[j] = p(&aa, j);
        b[j] = p(&bb, j);
    }
    let o: [u32; 8] = std::array::from_fn(|i| v[i] ^ v[i + 8]);
    for w in 0..4 {
        z[J_OUT + w] = p(&o, w);
    }
    for j in 168..RW {
        a[j] = 0;
        b[j] = 0;
    }
    for j in 0..3 {
        for w in 0..4 {
            a[168 + 4 * j + w] = 0u64.wrapping_sub(z[J_CTL] >> (1 + j) & 1);
            b[168 + 4 * j + w] = z[J_CUR + w] ^ z[child(j) + w];
        }
    }
    let (x, y) = (z[J_X], z[J_Y]);
    let s = x as u128 + y as u128 + (z[J_CIN] & 1) as u128;
    let c = s as u64 ^ x ^ y;
    z[J_C] = c;
    z[J_CO] = (s >> 64) as u64;
    z[J_AND] = x & y;
    a[184] = x ^ c;
    b[184] = y ^ c;
    a[186] = x;
    b[186] = y;
}

type Bit = Vec<u16>;
type S = Vec<Bit>;
fn bx(a: &Bit, b: &Bit) -> Bit {
    let mut v = [a.clone(), b.clone()].concat();
    v.sort();
    let mut o: Bit = vec![];
    for e in v {
        if o.last() == Some(&e) {
            o.pop();
        } else {
            o.push(e);
        }
    }
    o
}
fn xor(a: &S, b: &S) -> S {
    a.iter().zip(b).map(|(x, y)| bx(x, y)).collect()
}
/// column / row index of bit i of word j
pub fn ix(j: usize, i: usize) -> usize {
    i * 256 + j
}
fn w32(q: usize) -> S {
    (0..32).map(|i| vec![ix(q / 2, 32 * (q & 1) + i) as u16]).collect()
}
fn w64(j: usize) -> S {
    (0..64).map(|i| vec![ix(j, i) as u16]).collect()
}
fn ror(a: &S, n: usize) -> S {
    (0..32).map(|i| a[(i + n) % 32].clone()).collect()
}
/// The matrices A, B, C over F2 in CSR form; row and column index = bit*256 + word.
pub struct Mats {
    pub ptr: [Vec<u32>; 3],
    pub col: [Vec<u16>; 3],
}
pub fn mats() -> &'static Mats {
    static M: OnceLock<Mats> = OnceLock::new();
    M.get_or_init(|| {
        let mut rows: [Vec<Bit>; 3] = std::array::from_fn(|_| vec![vec![]; 1 << 14]);
        let mut put = |w: usize, off: usize, t: [&S; 3]| {
            for k in 0..3 {
                for (i, e) in t[k].iter().enumerate() {
                    rows[k][ix(w, off + i)] = e.clone();
                }
            }
        };
        let one = ix(J_CTL, 0) as u16;
        let mut v: Vec<S> = (0..16)
            .map(|i| {
                if i < 8 {
                    w32(2 * J_K + i)
                } else if i < 12 {
                    (0..32).map(|b| if IV[i - 8] >> b & 1 == 1 { vec![one] } else { vec![] }).collect()
                } else {
                    w32(2 * J_T + i - 12)
                }
            })
            .collect();
        let mut q = 0;
        let add = |s: &S, y: &S, o: &S| -> [S; 3] {
            let c = xor(&xor(s, y), o);
            let mut a = xor(o, y);
            let mut b = xor(o, s);
            a[31].clear();
            b[31].clear();
            let cc: S = (0..32).map(|i| if i < 31 { bx(&c[i], &c[i + 1]) } else { c[0].clone() }).collect();
            [a, b, cc]
        };
        for r in 0..7 {
            for g in 0..8 {
                let [ia, ib, ic, id] = GI[g];
                for hf in 0..2 {
                    let mm = w32(2 * J_M + SCHED[r][2 * g + hf]);
                    let mj = w32(q);
                    put(q / 2, 32 * (q & 1), [&xor(&v[ia], &mm), &xor(&v[ib], &mm), &xor(&mj, &mm)]);
                    let s = xor(&xor(&v[ia], &v[ib]), &mm);
                    let y: S = (0..32).map(|i| if i == 0 { vec![] } else { mj[i - 1].clone() }).collect();
                    let o = w32(q + 1);
                    let t = add(&s, &y, &o);
                    put((q + 1) / 2, 32 * ((q + 1) & 1), [&t[0], &t[1], &t[2]]);
                    v[id] = ror(&xor(&v[id], &o), [16, 8][hf]);
                    v[ia] = o;
                    let o = w32(q + 2);
                    let t = add(&v[ic], &v[id], &o);
                    put((q + 2) / 2, 32 * (q & 1), [&t[0], &t[1], &t[2]]);
                    v[ib] = ror(&xor(&v[ib], &o), [12, 7][hf]);
                    v[ic] = o;
                    q += 3;
                }
            }
        }
        let z64: S = vec![vec![]; 64];
        let z32: S = vec![vec![]; 32];
        for j in 0..3 {
            for w in 0..4 {
                put(
                    168 + 4 * j + w,
                    0,
                    [&vec![vec![ix(J_CTL, 1 + j) as u16]; 64], &xor(&w64(J_CUR + w), &w64(child(j) + w)), &z64],
                );
            }
        }
        for i in 0..8 {
            put(180 + i / 2, 32 * (i & 1), [&z32, &z32, &xor(&w32(2 * J_OUT + i), &xor(&v[i], &v[i + 8]))]);
        }
        let (x, y, c, co) = (w64(J_X), w64(J_Y), w64(J_C), w64(J_CO));
        let cc: S = (0..64).map(|i| bx(&c[i], if i < 63 { &c[i + 1] } else { &co[0] })).collect();
        put(184, 0, [&xor(&x, &c), &xor(&y, &c), &cc]);
        let l: S = (0..64).map(|i| if i == 0 { bx(&c[0], &w64(J_CIN)[0]) } else { co[i].clone() }).collect();
        put(185, 0, [&z64, &z64, &l]);
        put(186, 0, [&x, &y, &w64(J_AND)]);
        let mut m = Mats { ptr: Default::default(), col: Default::default() };
        for k in 0..3 {
            m.ptr[k].push(0);
            for r in &rows[k] {
                m.col[k].extend(r);
                m.ptr[k].push(m.col[k].len() as u32);
            }
        }
        m
    })
}
/// Lagrange basis of D = span(b_0..b_5) at z: s_6(z)/(z + d_i).
pub fn lagrange(z: F) -> Vec<F> {
    let d: Vec<F> = (0..64).map(|i| z + F::k(omega(i))).collect();
    let mut pre = vec![F::ONE; 65];
    for i in 0..64 {
        pre[i + 1] = pre[i] * d[i];
    }
    let mut o = vec![F::ZERO; 64];
    let mut suf = F::ONE;
    for i in (0..64).rev() {
        o[i] = pre[i] * suf;
        suf = suf * d[i];
    }
    o
}
/// u^T (c0 A + c1 B + c2 C) with u = lo(bit) x ew(word).
pub fn left_mul(c: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> {
    let m = mats();
    let mut o = vec![F::ZERO; 1 << 14];
    for k in 0..3 {
        for i in 0..64 {
            let ci = c[k] * lo[i];
            for j in 0..RW {
                let r = ix(j, i);
                let (s, e) = (m.ptr[k][r] as usize, m.ptr[k][r + 1] as usize);
                if s < e {
                    let u = ci * ew[j];
                    for &y in &m.col[k][s..e] {
                        unsafe {
                            *o.get_unchecked_mut(y as usize) += u;
                        }
                    }
                }
            }
        }
    }
    o
}
