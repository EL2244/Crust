//! The last steps of an evaluation: the low tables, the segments and the whole sum.
use super::eval::*;
use super::simd::*;
use super::simd_mem::*;
use super::*;
use crate::field::eq_table;

enabled! {
/// The tables of the low coordinates.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It writes 1 + rbs.len() tables of nine lines a limb to part 12, and each rb is 5 or 6.
pub(super) unsafe fn lows<const D: usize>(
    pl: &Plan<D>,
    s: &[*mut u64; 16],
    pr: &[E<D>],
    pc: &[E<D>],
) -> [[E8<D>; 8]; 2] {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let (tmp, low) = (s[0] as *mut E8<D>, s[12]);
        let lows1 = |k: usize, r: &[E<D>]| {
            let n = 1 << (r.len() - 3);
            eq_upto(r, n, tmp, 0);
            for l in 0..D {
                for j in 0..9 {
                    stz(
                        low.add(72 * (D * k + l) + 8 * j),
                        if j < n { (*tmp.add(j)).0[l] } else { zz() },
                    )
                }
            }
        };
        lows1(0, &pc[..CB]);
        for (i, &rb) in pl.rbs.iter().enumerate() {
            lows1(1 + i, &pr[..rb])
        }
        let col = |c: usize| {
            let mut r = [zz(); D];
            for l in 0..D {
                r[l] = ldz(low.add(72 * l + c))
            }
            E8(r)
        };
        let mut out = [[e_zero(); 8]; 2];
        for j in 0..8 {
            out[0][j] = col(8 * j);
            let mut v = col(8 * j + D - 1);
            for l in (0..D - 1).rev() {
                v = e_add(mul_y(v), col(8 * j + l))
            }
            out[1][j] = v;
        }
        out
    }
}
}
enabled! {
/// The weight of the row that a block of the outer tables names, in all eight lanes.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It indexes part 12 by an entry of ob.
pub(super) unsafe fn row<const D: usize>(s: &[*mut u64; 16], b: &[u8; 3]) -> E8<D> {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let mut r = [zz(); D];
        for l in 0..D {
            r[l] = _mm512_set1_epi64(
                *s[12].add(72 * (D * (1 + b[0] as usize) + l) + b[1] as usize) as i64,
            )
        }
        E8(r)
    }
}
}
enabled! {
/// T of each segment.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It indexes part 9 by items, ks and es, part 10 by chunks, and part 11 by segs, ksegs, ko and eo.
pub(super) unsafe fn segments<const D: usize>(
    pl: &Plan<D>,
    s: &[*mut u64; 16],
    pr: &[E<D>],
    pc: &[E<D>],
) {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let (to, to8, tt) = (s[9], s[10] as *mut E8<D>, s[11]);
        let ec = lows(pl, s, pr, pc);
        let n0 = pl.ob[0].len();
        for (i, b) in pl.ob[0].iter().enumerate() {
            put8(to, 8 * i, mul(row(s, b), ec[0][b[2] as usize & 7]))
        }
        for (i, b) in pl.ob[1].iter().enumerate() {
            put8(to, 8 * (n0 + i), mul(row(s, b), ec[1][b[2] as usize & 7]))
        }
        for (i, b) in pl.ob[2].iter().enumerate() {
            *to8.add(i) = mul(row(s, b), ec[0][b[2] as usize & 7])
        }
        for i in 0..=pl.stpl.len() as u32 {
            sty(tt, i, _mm256_setzero_si256())
        }
        let mut i = 0;
        for &[slot, end] in &pl.segs {
            let mut x = _mm256_setzero_si256();
            for &k in &pl.items[i..end as usize] {
                x = _mm256_xor_si256(x, ldy(to, k))
            }
            sty(tt, slot, x);
            i = end as usize;
        }
        let mut i = 0;
        let mut out = [0u64; 32];
        let mut w = [[zz(); D]; 8];
        for s8 in pl.ksegs.as_chunks::<8>().0 {
            for (k, &[_, end]) in s8.iter().enumerate() {
                let mut acc = [zz(); D];
                for (b, c) in &pl.chunks[i..end as usize] {
                    let (o, c) = (
                        *to8.add(*b as usize),
                        _mm512_loadu_si512(c.as_ptr() as *const _),
                    );
                    for l in 0..D {
                        let q = kmw(o.0[l], c);
                        acc[l] = x3(acc[l], q[0], q[1])
                    }
                }
                w[k] = acc;
                i = end as usize;
            }
            put8(out.as_mut_ptr(), 0, fold8(&w));
            for (k, &[slot, _]) in s8.iter().enumerate() {
                sty(
                    tt,
                    slot,
                    _mm256_xor_si256(ldy(tt, slot), ldy(out.as_ptr(), lane_of(k) as u32)),
                )
            }
        }
        let mut i = 0;
        for (at, end) in &pl.ko {
            let mut acc = w_zero::<D>();
            for (q, k) in &pl.ks[i..*end as usize] {
                acc = w_add(
                    acc,
                    mul_kw(pick8(to, q), _mm512_loadu_si512(k.as_ptr() as *const _)),
                )
            }
            add8(tt, at, reduce(acc));
            i = *end as usize;
        }
        let mut i = 0;
        for (at, end) in &pl.eo {
            let mut acc = w_zero::<D>();
            for (q, e) in &pl.es[i..*end as usize] {
                let mut v = e_zero::<D>();
                for l in 0..D {
                    v.0[l] = _mm512_loadu_si512(e[l].as_ptr() as *const _)
                }
                acc = w_add(acc, mulw(pick8(to, q), v));
            }
            add8(tt, at, reduce(acc));
            i = *end as usize;
        }
    }
}
}
enabled! {
/// The value of the plan's terms at p.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It indexes part 7 by wts, part 8 by stpl and part 11 by classes.
pub(in crate::fast) unsafe fn eval512<const D: usize>(pl: &Plan<D>, s: &[*mut u64; 16], p: &[E<D>]) -> E<D> {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let (mu, m) = (pl.mu, pl.m);
        let (pc, pr, ps, pt) = (
            &p[..mu],
            &p[mu..mu + m],
            &p[mu + m..mu + m + 2],
            &p[mu + m + 2..],
        );
        let et = eq_table(pt, E::ONE);
        let of = |tys: &[u32]| tys.iter().map(|&y| et[y as usize]).sum::<E<D>>();
        let scale = pl.common.as_ref().map_or(E::ONE, |t| of(t));
        if scale.is_zero() || pl.octs.is_empty() {
            return E::ZERO;
        }
        table(pl, s, 0, pr);
        table(pl, s, 1, pc);
        for (i, (tys, c)) in pl.wts.iter().enumerate() {
            let x = if tys.is_empty() {
                *c
            } else if *c == E::ONE {
                of(tys)
            } else {
                of(tys) * *c
            };
            for l in 0..4 {
                *s[7].add(4 * i + l) = if l < D { x.0[l] } else { 0 }
            }
        }
        kappa(pl, s, pr, pc);
        segments(pl, s, pr, pc);
        let es = eq_table(ps, E::ONE);
        let (kap, tt) = (s[8], s[11]);
        let (mut total, mut part, mut cur, mut o) = (E::ZERO, E::ZERO, 0u32, 0usize);
        for &(set, sel, l, end) in &pl.classes {
            let mut w = [zz(); 9];
            while o < end as usize {
                let t8: &[u32; 8] = pl.stpl[8 * o..8 * o + 8].try_into().unwrap_or(&[0; 8]);
                kar_sum(&mut w, get8::<D>(tt, 8 * o), pick8(kap, t8));
                o += 1;
            }
            let w = kar_close::<D>(w);
            let mut r = e_zero::<D>();
            for k in 0..D {
                r.0[k] = red_add([w[k], zz()], zz())
            }
            let mut v = hsum(r);
            for _ in 0..l {
                v = v.mul_y()
            }
            if set != cur {
                total += if cur == 0 {
                    part
                } else {
                    part * of(&pl.sets[cur as usize])
                };
                (part, cur) = (E::ZERO, set);
            }
            part += v * es[sel as usize];
        }
        total += if cur == 0 {
            part
        } else {
            part * of(&pl.sets[cur as usize])
        };

        total * scale
    }
}
}
