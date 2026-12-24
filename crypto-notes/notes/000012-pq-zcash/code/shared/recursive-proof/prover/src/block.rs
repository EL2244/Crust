//! The narrow block: one BLAKE3 compression, selectors, a 64-bit adder and a 64-bit AND, in 2^14 bits (section 2 and Appendix B of the format).
use crate::field::*;
use crate::hash::*;
use crate::simd::V;
use std::sync::OnceLock;

pub use crate::matrix::J_IO;
/// counter
pub const J_T: usize = 166;
/// length in bits 0 to 7, flags in bits 32 to 39, control bits from CTL on
pub const J_LF: usize = 167;
pub const CTL: usize = 56;
const LF_MASK: u64 = 0xff_0000_00ff;
pub const J_M: usize = 168;
pub const J_K: usize = 176;
pub const J_CUR: usize = 180;
pub const J_OUT: usize = 184;
/// the adder: inputs, carries, carry out (bit 0) and in (bit 1), AND
pub const J_X: usize = 188;
pub const J_Y: usize = 189;
pub const J_C: usize = 190;
pub const J_CO: usize = 191;
pub const J_AND: usize = 192;
/// the first free word
pub const J_AUX: usize = 193;
/// Constraints lie at the words below RW.
pub const RW: usize = 192;
/// The last four sums of state words 8 to 11 are not stored.
pub const fn gone(q: usize) -> bool {
    q >= 312 && q % 6 == 5
}
/// The half that holds value q.
pub const fn zq(q: usize) -> usize {
    if q < 312 {
        q
    } else {
        q - (q - 312) / 6
    }
}
/// The word that selector row 168 + w compares with cur.
pub const fn selected(w: usize) -> usize {
    if w < 4 {
        J_K + w
    } else {
        J_M + w - 4
    }
}
/// The row or column of bit i of word j.
pub const fn ix(j: usize, i: usize) -> usize {
    i * 256 + j
}

/// Fills the derived words of 16 blocks (stride st) from their inputs, and writes the words of A z and B z.
/// Blocks go in two groups of eight: o[g][8 j + l] is word j of A z in block 8 g + l, and o[g][8 (RW + j) + l] that of B z.
pub fn trace16(z: &mut [u64], st: usize, o: &mut [u64]) {
    assert!(z.len() >= 16 * st && st > J_AND && o.len() == 32 * RW);
    let ld = |f: &dyn Fn(&[u64]) -> u32| V::from_halves(std::array::from_fn(|l| f(&z[l * st..])));
    let half = |w: u64, i: usize| (w >> (32 * (i & 1))) as u32;
    let m: [V; 16] = std::array::from_fn(|i| ld(&|z| half(z[J_M + i / 2], i)));
    let mut v: [V; 16] = std::array::from_fn(|i| match i {
        0..8 => ld(&|z| half(z[J_K + i / 2], i)),
        8..12 => ld(&|z| IV[i - 8] & 0u32.wrapping_sub((z[J_LF] >> CTL & 1) as u32)),
        12..14 => ld(&|z| half(z[J_T], i)),
        _ => ld(&|z| half(z[J_LF] & LF_MASK, i)),
    });
    let low31 = V::splat32(0x7fffffff);
    // the stored values, and the rows of A and B, half by half
    let (mut zz, mut aa, mut bb) = ([V::zero(); 336], [V::zero(); 336], [V::zero(); 336]);
    for r in 0..7 {
        for g in 0..8 {
            let [ia, ib, ic, id] = GI[g];
            let (mut a, mut b, mut c, mut d) = (v[ia], v[ib], v[ic], v[id]);
            macro_rules! half_g {
                ($h:literal, $s:literal, $t:literal) => {
                    let (q, mm) = (6 * (8 * r + g) + 3 * $h, m[SCHED[r][2 * g + $h]]);
                    (aa[q], bb[q]) = (a.xor(mm), b.xor(mm));
                    let (maj, s) = (mm.xor_and(aa[q], bb[q]), aa[q].xor(b));
                    let y = maj.shl32::<1>();
                    a = s.add32(y);
                    (aa[q + 1], bb[q + 1]) = (a.xor(y).and(low31), a.xor(s).and(low31));
                    d = d.xor(a).ror32::<$s>();
                    let n = c.add32(d);
                    (aa[q + 2], bb[q + 2]) = (n.xor(d).and(low31), n.xor(c).and(low31));
                    c = n;
                    b = b.xor(c).ror32::<$t>();
                    (zz[q], zz[q + 1], zz[q + 2]) = (maj, a, c);
                };
            }
            half_g!(0, 16, 12);
            half_g!(1, 8, 7);
            (v[ia], v[ib], v[ic], v[id]) = (a, b, c, d);
        }
    }
    for q in 312..336 {
        if !gone(q) {
            zz[zq(q)] = zz[q];
        }
    }
    let (o0, o1) = o.split_at_mut(16 * RW);
    for (k, t) in [&aa, &bb].iter().enumerate() {
        for j in 0..168 {
            let (x, y) = V::interleave32(t[2 * j], t[2 * j + 1]);
            o0[8 * (RW * k + j)..][..8].copy_from_slice(&x.words());
            o1[8 * (RW * k + j)..][..8].copy_from_slice(&y.words());
        }
        o0[8 * (RW * k + 168)..8 * RW * (k + 1)].fill(0);
        o1[8 * (RW * k + 168)..8 * RW * (k + 1)].fill(0);
    }
    // sixteen halves of sixteen blocks, transposed, are eight words of each block
    for j in (0..168).step_by(8) {
        let mut t: [V; 16] = zz[2 * j..2 * j + 16].try_into().unwrap();
        crate::simd::transpose16(&mut t);
        let n = 8.min(J_T - j);
        for l in 0..16 {
            z[l * st + j..][..n].copy_from_slice(&t[l].words()[..n]);
        }
    }
    let mut t: [V; 16] = std::array::from_fn(|i| if i < 8 { v[i].xor(v[i + 8]) } else { v[i] });
    crate::simd::transpose16(&mut t);
    for l in 0..16 {
        let (z, out) = (&mut z[l * st..][..st], t[l].words());
        let o = if l < 8 { &mut *o0 } else { &mut *o1 };
        let mut put = |j: usize, x: u64, y: u64| (o[8 * j + l % 8], o[8 * (RW + j) + l % 8]) = (x, y);
        z[J_OUT..J_OUT + 4].copy_from_slice(&out[..4]);
        for w in 0..12 {
            put(168 + w, 0u64.wrapping_sub(z[J_LF] >> (CTL + 1 + w / 2) & 1), z[J_CUR + w % 4] ^ z[selected(w)]);
        }
        for w in 0..4 {
            put(187 + w, 0u64.wrapping_sub(z[J_LF] >> 63), z[J_CUR + w] ^ z[J_K + w] ^ out[4 + w]);
        }
        let (x, y) = (z[J_X], z[J_Y]);
        let s = x as u128 + y as u128 + (z[J_CO] >> 1 & 1) as u128;
        let c = s as u64 ^ x ^ y;
        (z[J_C], z[J_CO], z[J_AND]) = (c, z[J_CO] & 2 | (s >> 64) as u64, x & y);
        put(184, x ^ c, y ^ c);
        put(186, x, y);
    }
}

/// (A v, B v, C v) over any group of exponent 2, by running the linear part of the block on v = col.
pub fn apply<T: Clone + Default>(col: impl Fn(usize) -> T, bx: impl Fn(&T, &T) -> T) -> [Vec<T>; 3] {
    let mut rows: [Vec<T>; 3] = std::array::from_fn(|_| vec![T::default(); 1 << 14]);
    let zero = T::default;
    let xor = |a: &[T], b: &[T]| -> Vec<T> { a.iter().zip(b).map(|(x, y)| bx(x, y)).collect() };
    let ror = |mut a: Vec<T>, n: usize| {
        a.rotate_left(n);
        a
    };
    let w32 = |q: usize| -> Vec<T> { (0..32).map(|i| col(ix(q / 2, 32 * (q & 1) + i))).collect() };
    let w64 = |j: usize| -> Vec<T> { (0..64).map(|i| col(ix(j, i))).collect() };
    // rows from half q on
    let mut put = |q: usize, t: [&[T]; 3]| {
        for k in 0..3 {
            for (i, e) in t[k].iter().enumerate() {
                rows[k][ix(q / 2, 32 * (q & 1) + i)] = e.clone();
            }
        }
    };
    let one = col(ix(J_LF, CTL));
    let mut v: Vec<Vec<T>> = (0..16)
        .map(|i| match i {
            0..8 => w32(2 * J_K + i),
            8..12 => (0..32).map(|b| if IV[i - 8] >> b & 1 == 1 { one.clone() } else { zero() }).collect(),
            12..14 => w32(2 * J_T + i - 12),
            _ => w32(2 * J_T + i - 12).into_iter().take(8).chain((8..32).map(|_| zero())).collect(),
        })
        .collect();
    // the rows of s + y = o, with carries c = s + y + o
    let add = |s: &[T], y: &[T], o: &[T]| -> [Vec<T>; 3] {
        let (c, mut a, mut b) = (xor(&xor(s, y), o), xor(o, y), xor(o, s));
        (a[31], b[31]) = (zero(), zero());
        [a, b, (0..32).map(|i| if i < 31 { bx(&c[i], &c[i + 1]) } else { c[0].clone() }).collect()]
    };
    let mut q = 0;
    for r in 0..7 {
        for (g, &[ia, ib, ic, id]) in GI.iter().enumerate() {
            for h in 0..2 {
                let (mm, maj) = (w32(2 * J_M + SCHED[r][2 * g + h]), w32(zq(q)));
                put(q, [&xor(&v[ia], &mm), &xor(&v[ib], &mm), &xor(&maj, &mm)]);
                let s = xor(&xor(&v[ia], &v[ib]), &mm);
                let y: Vec<T> = (0..32).map(|i| if i == 0 { zero() } else { maj[i - 1].clone() }).collect();
                let o = w32(zq(q + 1));
                let t = add(&s, &y, &o);
                put(q + 1, [&t[0], &t[1], &t[2]]);
                v[id] = ror(xor(&v[id], &o), [16, 8][h]);
                v[ia] = o;
                let o = if gone(q + 2) { xor(&w32(2 * J_OUT + ic - 8), &w32(zq(316 + 6 * (ic - 8)))) } else { w32(zq(q + 2)) };
                let t = add(&v[ic], &v[id], &o);
                put(q + 2, [&t[0], &t[1], &t[2]]);
                v[ib] = ror(xor(&v[ib], &o), [12, 7][h]);
                v[ic] = o;
                q += 3;
            }
        }
    }
    for w in 0..12 {
        put(2 * (168 + w), [&vec![col(ix(J_LF, CTL + 1 + w / 2)); 64], &xor(&w64(J_CUR + w % 4), &w64(selected(w))), &[]]);
    }
    for i in 0..8 {
        put(360 + i, [&[], &[], &xor(&w32(2 * J_OUT + i), &xor(&v[i], &v[i + 8]))]);
        put(374 + i, [&vec![col(ix(J_LF, 63)); 32], &xor(&xor(&w32(2 * J_CUR + i), &w32(2 * J_K + i)), &v[8 + i]), &[]]);
    }
    let (x, y, c, co) = (w64(J_X), w64(J_Y), w64(J_C), w64(J_CO));
    let next: Vec<T> = (0..64).map(|i| bx(&c[i], if i < 63 { &c[i + 1] } else { &co[0] })).collect();
    put(2 * 184, [&xor(&x, &c), &xor(&y, &c), &next]);
    let fixed: Vec<T> = (0..64)
        .map(|i| {
            if i == 0 {
                zero()
            } else if i == 1 {
                bx(&c[0], &co[1])
            } else {
                co[i].clone()
            }
        })
        .collect();
    put(2 * 185, [&[], &[], &fixed]);
    put(2 * 186, [&x, &y, &w64(J_AND)]);
    rows
}

/// A triple of bit matrices: 16,385 row starts, and the columns 256 i + j of the entries, rising within a row.
#[derive(Default)]
pub struct Triple {
    pub ptr: [Vec<u32>; 3],
    pub col: [Vec<u16>; 3],
}
impl Triple {
    pub fn row(&self, k: usize, r: usize) -> &[u16] {
        &self.col[k][self.ptr[k][r] as usize..self.ptr[k][r + 1] as usize]
    }
    /// The words of the triple in the block file.
    pub fn image(&self, o: &mut Vec<u64>) {
        for k in 0..3 {
            o.extend(self.ptr[k].iter().map(|&x| x as u64));
            o.extend(self.col[k].iter().map(|&x| x as u64));
        }
    }
    /// Does the block z meet A z * B z = C z? A slow reference.
    pub fn holds(&self, z: &[u64]) -> bool {
        let ev = |k: usize, r: usize| self.row(k, r).iter().fold(0, |s, &y| s ^ (z[y as usize & 255] >> (y >> 8) & 1));
        (0..1 << 14).all(|r| ev(0, r) & ev(1, r) == ev(2, r))
    }
}
/// The symmetric difference of two rising lists.
pub fn sym_diff(a: &Vec<u16>, b: &Vec<u16>) -> Vec<u16> {
    let mut v = [&a[..], b].concat();
    v.sort();
    v.chunk_by(|x, y| x == y).filter(|c| c.len() == 1).map(|c| c[0]).collect()
}
pub fn narrow() -> &'static Triple {
    static M: OnceLock<Triple> = OnceLock::new();
    M.get_or_init(|| {
        let mut m = Triple::default();
        for (k, rows) in apply(|y| vec![y as u16], sym_diff).iter().enumerate() {
            m.ptr[k].push(0);
            for r in rows {
                m.col[k].extend(r);
                m.ptr[k].push(m.col[k].len() as u32);
            }
        }
        m
    })
}
/// u^T (c0 A + c1 B + c2 C) for the narrow triple, with u(256 i + j) = lo[i] ew[j]; indexed by column 256 i + j.
pub fn left_mul(c: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> {
    let (m, mut o, e8) = (narrow(), vec![F::ZERO; 1 << 14], F8::pack(&ew[..RW]));
    for k in (0..3).filter(|&k| !c[k].is_zero()) {
        for i in 0..64 {
            let ci = F8::all(&(c[k] * lo[i]));
            for (g, e) in e8.iter().enumerate() {
                for (l, u) in ci.mul(*e).un().iter().enumerate() {
                    for &y in m.row(k, ix(8 * g + l, i)) {
                        o[y as usize & 16383] += *u;
                    }
                }
            }
        }
    }
    o
}

/// rows^T times matrix k of the narrow triple, column by column.
pub fn left_one(k: usize, rows: &[F]) -> Vec<F> {
    static T: OnceLock<Triple> = OnceLock::new();
    let t = T.get_or_init(|| {
        let (m, mut t) = (narrow(), Triple::default());
        for k in 0..3 {
            let mut e: Vec<(u16, u16)> = (0..1 << 14).flat_map(|r| m.row(k, r).iter().map(move |c| (*c, r as u16))).collect();
            e.sort_unstable();
            t.ptr[k] = (0..=1 << 14).map(|c| e.partition_point(|x| (x.0 as usize) < c) as u32).collect();
            t.col[k] = e.iter().map(|x| x.1).collect();
        }
        t
    });
    (0..1 << 14).map(|c| t.row(k, c).iter().fold(F::ZERO, |s, r| s + rows[*r as usize & 16383])).collect()
}
/// (c0 A + c1 B + c2 C) v for the narrow triple, with v(256 i + j) = eb[i] ew[j]; indexed by row.
/// The linear part of the block is run on halves of 32 elements, eight a vector.
pub fn right_mul(c: [F; 3], eb: &[F], ew: &[F]) -> Vec<F> {
    type Half = [F8; 4];
    let (z, e8, c8) = (F8::zero(), F8::pack(&eb[..64]), c.map(|x| F8::all(&x)));
    // eight bits of a word a vector
    let mut out = vec![z; RW * 8];
    let w32 = |q: usize| -> Half { std::array::from_fn(|i| F8::all(&ew[q / 2]).mul(e8[4 * (q & 1) + i])) };
    let w64 = |x: F| -> [F8; 8] { std::array::from_fn(|i| F8::all(&x).mul(e8[i])) };
    let xor = |a: &Half, b: &Half| -> Half { std::array::from_fn(|i| a[i].add(b[i])) };
    let mix = |a: F8, b: F8, u: F8| {
        let mut s = W8::zero();
        s.fma(a, c8[0]);
        s.fma(b, c8[1]);
        s.fma(u, c8[2]);
        s.red()
    };
    let (one, m): (_, [Half; 16]) = (F8::all(&(ew[J_LF] * eb[CTL])), std::array::from_fn(|i| w32(2 * J_M + i)));
    let mut v: [Half; 16] = std::array::from_fn(|i| match i {
        0..8 => w32(2 * J_K + i),
        8..12 => std::array::from_fn(|b| one.mask((IV[i - 8] >> (8 * b)) as u8)),
        12..14 => w32(2 * J_T + i - 12),
        _ => [w32(2 * J_T + i - 12)[0], z, z, z],
    });
    let add = |out: &mut [F8], s: &Half, y: &Half, o: &Half| {
        let k = xor(&xor(s, y), o);
        for i in 0..4 {
            let f = if i == 3 { 0x7f } else { 0xff };
            out[i] =
                mix(o[i].add(y[i]).mask(f), o[i].add(s[i]).mask(f), k[i].mask(f).add(F8::align::<1>(&k[(i + 1) & 3], &k[i])));
        }
    };
    let mut q = 0;
    for r in 0..7 {
        for (g, &[ia, ib, ic, id]) in GI.iter().enumerate() {
            for h in 0..2 {
                let (mm, maj) = (&m[SCHED[r][2 * g + h]], w32(zq(q)));
                let a = xor(&v[ia], mm);
                (0..4).for_each(|i| out[4 * q + i] = mix(a[i], v[ib][i].add(mm[i]), maj[i].add(mm[i])));
                let y: Half = std::array::from_fn(|i| F8::align::<7>(&maj[i], if i > 0 { &maj[i - 1] } else { &z }));
                let o = w32(zq(q + 1));
                add(&mut out[4 * q + 4..], &xor(&a, &v[ib]), &y, &o);
                let t = xor(&v[id], &o);
                (v[id], v[ia]) = (std::array::from_fn(|i| t[(i + 2 - h) & 3]), o);
                let o = if gone(q + 2) { xor(&w32(zq(316 + 6 * (ic - 8))), &w32(2 * J_OUT + ic - 8)) } else { w32(zq(q + 2)) };
                add(&mut out[4 * q + 8..], &v[ic], &v[id], &o);
                let t = xor(&v[ib], &o);
                let rot = |i: usize| {
                    if h == 0 {
                        F8::align::<4>(&t[(i + 2) & 3], &t[(i + 1) & 3])
                    } else {
                        F8::align::<7>(&t[(i + 1) & 3], &t[i])
                    }
                };
                (v[ib], v[ic]) = (std::array::from_fn(rot), o);
                q += 3;
            }
        }
    }
    for w in 0..12 {
        let (e, u) = (F8::all(&(ew[J_LF] * eb[CTL + 1 + w / 2])), w64(ew[J_CUR + w % 4] + ew[selected(w)]));
        (0..8).for_each(|i| out[(168 + w) * 8 + i] = mix(e, u[i], z));
    }
    let top = F8::all(&(ew[J_LF] * eb[63]));
    for i in 0..8 {
        let (o, u) = (w32(2 * J_OUT + i), xor(&w32(2 * J_CUR + i), &w32(2 * J_K + i)));
        for k in 0..4 {
            out[(360 + i) * 4 + k] = o[k].add(v[i][k]).add(v[i + 8][k]).mul(c8[2]);
            out[(374 + i) * 4 + k] = mix(top, u[k].add(v[8 + i][k]), z);
        }
    }
    let [x, y, k, co, and] = [J_X, J_Y, J_C, J_CO, J_AND].map(|j| w64(ew[j]));
    for i in 0..8 {
        out[184 * 8 + i] =
            mix(x[i].add(k[i]), y[i].add(k[i]), k[i].add(F8::align::<1>(if i < 7 { &k[i + 1] } else { &co[0] }, &k[i])));
        out[185 * 8 + i] = if i == 0 { co[0].mask(0xfe).add(F8::align::<7>(&k[0], &z).mask(2)) } else { co[i] }.mul(c8[2]);
        out[186 * 8 + i] = mix(x[i], y[i], and[i]);
    }
    let mut rows = vec![F::ZERO; 1 << 14];
    for (n, e) in out.iter().enumerate() {
        e.un().iter().enumerate().for_each(|(l, e)| rows[ix(n / 8, n % 8 * 8 + l)] = *e);
    }
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn filled_blocks_hold() {
        let (st, m) = (208, narrow());
        let mut z = prg(&[1; 4], 0, 16 * st);
        for (l, b) in z.chunks_mut(st).enumerate() {
            b[J_LF] = b[J_LF] & LF_MASK | (l as u64 & 1) << CTL;
            let o = compress64(b[J_K..][..4].try_into().unwrap(), b[J_M..][..8].try_into().unwrap(), b[J_T], b[J_LF] & LF_MASK);
            if l == 3 {
                b[J_LF] |= 1 << 63;
                b[J_CUR..J_CUR + 4].copy_from_slice(&o[1]);
            }
            if l == 5 {
                b[J_LF] |= 0x18 << CTL;
                b.copy_within(J_M..J_M + 4, J_CUR);
            }
        }
        let mut o = vec![0; 32 * RW];
        trace16(&mut z, st, &mut o);
        for (l, b) in z.chunks(st).enumerate() {
            assert!(m.holds(b));
            let want = compress(b[J_K..][..4].try_into().unwrap(), b[J_M..][..8].try_into().unwrap(), b[J_T], b[J_LF] & LF_MASK);
            assert_eq!(b[J_OUT..J_OUT + 4] == want, l & 1 == 1);
            for (k, r) in [(0, ix(17, 40)), (1, ix(184, 9)), (1, ix(188, 63)), (0, ix(167, 3))] {
                let e = m.row(k, r).iter().fold(0, |s, &y| s ^ (b[y as usize & 255] >> (y >> 8) & 1));
                assert_eq!(o[l / 8 * 16 * RW + 8 * (RW * k + (r & 255)) + l % 8] >> (r >> 8) & 1, e);
            }
            let mut bad = b.to_vec();
            bad[77] ^= 1 << 13;
            assert!(!m.holds(&bad));
        }
    }
}
