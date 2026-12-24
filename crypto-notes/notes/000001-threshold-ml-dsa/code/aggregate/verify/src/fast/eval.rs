//! The first steps of an evaluation: tables of eq, diagonals and kappa.
use super::simd::*;
use super::simd_mem::*;
use super::*;
use crate::field::eq_table;

enabled! {
/// One table of eq over high coordinates, by limb and in slots, for the blocks in use.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. first + n is at most "all", and tmp, part 0, has more than n blocks.
pub(super) unsafe fn table1<const D: usize>(
    r: &[E<D>],
    n: usize,
    first: usize,
    all: usize,
    soa: *mut u64,
    aos: *mut u64,
    used: &[u8],
    tmp: *mut E8<D>,
) {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let put = |j: usize, v: E8<D>| {
            let u = used[first + j];
            if u & 1 != 0 {
                for l in 0..D {
                    stz(soa.add(8 * (l * (all + 1) + first + j)), v.0[l])
                }
            }
            if u & 2 != 0 {
                put8(aos, 8 * (first + j), v)
            }
        };
        eq_upto(r, n, tmp, 1);
        if n == 1 {
            return put(0, *tmp);
        }
        let x = splat(r[3]);
        for j in 0..n.div_ceil(2) {
            let odd = 2 * j + 1 < n;
            if used[first + 2 * j] == 0 && !(odd && used[first + 2 * j + 1] != 0) {
                continue;
            }
            let v = *tmp.add(j);
            let h = mul(v, x);
            put(2 * j, e_add(v, h));
            if odd {
                put(2 * j + 1, h)
            }
        }
    }
}
}
enabled! {
/// The tables of one side, then their sums over sa or sb and one zero in the slots after them.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It indexes parts 3 and 4 by sa and sb.
pub(super) unsafe fn table<const D: usize>(
    pl: &Plan<D>,
    s: &[*mut u64; 16],
    side: usize,
    p: &[E<D>],
) {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let [tmp, soa_a, soa_b, ta, tb, ..] = *s;
        let (tmp, nat, nb) = (tmp as *mut E8<D>, pl.nat(), pl.nb);
        if side == 0 {
            for (i, &rb) in pl.rbs.iter().enumerate() {
                table1(
                    &p[rb..],
                    pl.na[i],
                    pl.a0[i] / 8,
                    nat,
                    soa_a,
                    ta,
                    &pl.use_a,
                    tmp,
                )
            }
        } else {
            table1(&p[CB..], nb, 0, nb, soa_b, tb, &pl.use_b, tmp)
        }
        let (sums, t, top) = if side == 0 {
            (&pl.sa, ta, 8 * nat)
        } else {
            (&pl.sb, tb, 8 * nb)
        };
        for (k, &[i0, stride, len]) in sums.iter().enumerate() {
            let mut x = _mm256_setzero_si256();
            for i in 0..len {
                x = _mm256_xor_si256(x, ldy(t, i0 + stride * i))
            }
            sty(t, (top + k) as u32, x);
        }
        sty(t, (top + sums.len()) as u32, _mm256_setzero_si256());
    }
}
}
enabled! {
/// The sums of eight diagonals of the tables a and b.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. Each diagonal ends inside the na or nb blocks of its table (the clauses on diag and cdiag).
pub(super) unsafe fn diag_sums<const D: usize>(
    d8: &[[u32; 3]],
    sa: *const u64,
    na: usize,
    sb: *const u64,
    nb: usize,
) -> E8<D> {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let mut w = [[zz(); D]; 8];
        for (k, &[a, c, len]) in d8.iter().enumerate() {
            let (pa, pb) = (sa.add(a as usize), sb.add(c as usize));
            let mut s = [zz(); 9];
            let mut i = 0;
            while i < len as usize {
                let m = (0xffu32 >> (8 - (len as usize - i).min(8))) as u8;
                let (mut x, mut y) = (e_zero::<D>(), e_zero::<D>());
                for l in 0..D {
                    x.0[l] = _mm512_maskz_loadu_epi64(m, pa.add(8 * l * (na + 1) + i) as *const _);
                    y.0[l] = _mm512_maskz_loadu_epi64(m, pb.add(8 * l * (nb + 1) + i) as *const _);
                }
                kar_sum(&mut s, x, y);
                i += 8;
            }
            w[k] = kar_close::<D>(s);
        }
        fold8(&w)
    }
}
}
enabled! {
/// eq over the coordinates above the low three, with zeros past the cube.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. first + n is at most "all" (Plan::coarse_blocks), and tmp has more than n blocks.
pub(super) unsafe fn coarse<const D: usize>(
    r: &[E<D>],
    n: usize,
    first: usize,
    all: usize,
    soa: *mut u64,
    tmp: *mut E8<D>,
) {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let have = n.min(1 << (r.len() - 3).saturating_sub(3));
        eq_upto(&r[3..], have, tmp, 0);
        for j in 0..n {
            for l in 0..D {
                stz(
                    soa.add(8 * (l * (all + 1) + first + j)),
                    if j < have { (*tmp.add(j)).0[l] } else { zz() },
                )
            }
        }
    }
}
}
enabled! {
/// kappa of each template.
///
/// # Safety
/// The processor executes the instructions that enabled! names. Its pointers are starts of the parts of the working memory that Plan::sizes
/// names for the plan: disjoint, each on a line of 64 bytes, held by this evaluation alone and initialised.
/// The plan is bounded. It indexes parts 1 and 2 by diag, 13 to 15 by cdiag and cfac, 5 and 6 by vadd, 3 and 4 by pts, and 7 and 8 by octs.
pub(super) unsafe fn kappa<const D: usize>(
    pl: &Plan<D>,
    s: &[*mut u64; 16],
    pr: &[E<D>],
    pc: &[E<D>],
) {
    // SAFETY: the instructions and the parts are the contract's, and Plan::bounded keeps each index inside
    // its part. A part read as blocks of E8 starts on a line. Each other pointer names a local array or an
    // array of the plan, within its length.
    unsafe {
        let [
            tmp,
            soa_a,
            soa_b,
            ta,
            tb,
            tv,
            tl,
            tw,
            kap,
            _,
            _,
            _,
            _,
            coa,
            cob,
            fac,
        ] = *s;
        let (tmp, nat, nb, (nca, ncb)) = (tmp as *mut E8<D>, pl.nat(), pl.nb, pl.coarse_blocks());
        for (b, d8) in pl.diag.as_chunks::<8>().0.iter().enumerate() {
            put8(tv, 8 * b, diag_sums::<D>(d8, soa_a, nat, soa_b, nb))
        }
        if !pl.cdiag.is_empty() {
            coarse(&pc[CB..], ncb, 0, ncb, cob, tmp);
            let lb = eq_table(&pc[CB..CB + 3], E::ONE);
            let mut first = 0;
            for (i, &rb) in pl.rbs.iter().enumerate() {
                let f = first;
                first += pl.na[i].div_ceil(8);
                if pr.len() < rb + 3 {
                    continue;
                }
                coarse(&pr[rb..], pl.na[i].div_ceil(8), f, nca, coa, tmp);
                // Lane d sums la[u] lb[u + d], once without a carry and once with it.
                let la = eq_table(&pr[rb..rb + 3], E::ONE);
                let (mut n, mut k) = (w_zero::<D>(), w_zero::<D>());
                for u in 0..8 {
                    let (lo, hi): ([E<D>; 8], [E<D>; 8]) = (
                        core::array::from_fn(|d| if u + d < 8 { lb[(u + d) & 7] } else { E::ZERO }),
                        core::array::from_fn(
                            |d| if u + d >= 8 { lb[(u + d) & 7] } else { E::ZERO },
                        ),
                    );
                    n = w_add(n, mulw(splat(la[u]), from_slice(&lo)));
                    k = w_add(k, mulw(splat(la[u]), from_slice(&hi)));
                }
                put8(fac, 16 * i, reduce(n));
                put8(fac, 16 * i + 8, reduce(k));
            }
            for (b, (d8, f)) in pl.cdiag.as_chunks::<8>().0.iter().zip(&pl.cfac).enumerate() {
                put8(
                    tv,
                    pl.diag.len() + 8 * b,
                    mul(diag_sums::<D>(d8, coa, nca, cob, ncb), pick8(fac, f)),
                )
            }
        }
        for (i, o) in pl.octs.iter().enumerate() {
            if o.hasv {
                for k in 0..4 {
                    stz(tl.add(32 * i + 8 * k), zz())
                }
            }
        }
        for &[g, v] in &pl.vadd {
            sty(tl, g, _mm256_xor_si256(ldy(tl, g), ldy(tv, v)))
        }
        for i in 0..=pl.ntpl as u32 {
            sty(kap, i, _mm256_setzero_si256())
        }
        for (i, o) in pl.octs.iter().enumerate() {
            let mut v = if o.hasv { get8(tl, 8 * i) } else { e_zero() };
            if o.steps > 0 {
                let mut w = w_zero::<D>();
                for q in &pl.pts[o.at as usize..(o.at + o.steps) as usize] {
                    w = w_add(w, mulw(pick8(ta, &q[0]), pick8(tb, &q[1])))
                }
                v = reduce_add(w, v);
            }
            if !o.unit {
                v = mul(v, pick8(tw, &o.wt))
            }
            add8(kap, &o.tpl, v);
        }
        sty(kap, pl.ntpl as u32, _mm256_setzero_si256());
    }
}
}
