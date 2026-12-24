//! The prover of the top layer of the Keccak layers (aggregate-proof-system.md, section 7.1). It takes chi(B(5)) + RC +
//! O to be zero on the checked lanes; on a bad witness the claims that it leaves are false.
use super::Carried;
use super::grid;
use super::kind;
use super::kind_j;
use super::team;
use super::tri;
use super::weights::*;
use crate::outer::bit_claim::sqrt_fast;
use crate::outer::bit_linear::BitSum;
use crate::outer::context::Native;
use crate::outer::field::*;
use crate::outer::kernels::Z;
use crate::outer::kernels::batch_inv;
use crate::outer::kernels::fence;
use crate::outer::kernels::fold_mats;
use crate::outer::kernels::fold_word;
use crate::outer::kernels::ld;
use crate::outer::kernels::tables;
use crate::outer::kernels::x2;
use crate::outer::kernels::x3;
use crate::outer::layout::ANDS;
use crate::outer::layout::COL_CAP_OUT;
use crate::outer::layout::COL_MID;
use crate::outer::layout::COL_OUT;
use crate::outer::layout::Layout;
use crate::outer::layout::OUTS;
use crate::outer::layout::STRIDE;
use crate::outer::simd::*;
use crate::outer::transcript::Prover;
use crate::outer::transcript::ProverGrind;
use aggregate_simd::isa::*;

/// The affine byte maps of one block.
type Mats = [[Z; ED]; 8];
/// A run of U rows that holds data: its number j + 2 b, its kind, and the top layer's round constant of its rows.
#[derive(Clone, Copy)]
struct Seg {
    /// Its number j + 2 b.
    at: usize,
    /// Its kind.
    kind: u8,
    /// The round constant of its rows.
    rc: u64,
}
/// The pattern of lanes that a kind checks: 0 all lanes (j = 0), 1 lanes 0 to 6 (AND and free rows at j = 1), 2 lanes 0
/// to 6 and 17 to 24 (calls at j = 1).
fn pattern(kind: u8) -> usize {
    if kind_j(kind as usize) == 0 {
        0
    } else if kind == A1 {
        2
    } else {
        1
    }
}
/// The lanes of each pattern, as bits.
const PATS: [u32; 3] = [(1 << 25) - 1, 0x7f, 0x7f | 0xff << 17];
/// Whether pattern p checks lane l.
fn checked(pats: &[u32; 3], p: usize, l: usize) -> bool {
    l >= 25 || pats[p] >> l & 1 == 1
}
/// The column of O at lane l of a call row.
#[inline(always)]
fn out_col(kind: u8, l: usize) -> Option<usize> {
    if kind < 4 {
        Some(COL_MID + l)
    } else if l < OUTS {
        Some(COL_OUT + l)
    } else if kind == A1 && l >= 17 {
        Some(COL_CAP_OUT + l - 17)
    } else {
        None
    }
}
/// The planes that point q of {0, 1, inf}^3 adds up, as a set.
const fn planes(q: usize) -> u8 {
    let (mut m, mut y) = (0, 0);
    while y < 8 {
        let (a, b, c) = (q % 3, q / 3 % 3, q / 9);
        if (a == 2 || a == y & 1) && (b == 2 || b == y >> 1 & 1) && (c == 2 || c == y >> 2) {
            m |= 1 << y
        }
        y += 1;
    }
    m
}
/// The sets of planes below 5 that occur.
const SETS: [u8; 14] = [1, 2, 4, 8, 16, 3, 12, 5, 10, 15, 17, 19, 21, 31];
/// The sums of v over each set of SETS.
#[inline(always)]
fn sets(v: &[E8]) -> [E8; 14] {
    let (a, b, c) = (v[0] + v[1], v[2] + v[3], v[0] + v[2]);
    [v[0], v[1], v[2], v[3], v[4], a, b, c, v[1] + v[3], a + b, v[0] + v[4], a + v[4], c + v[4], a + b + v[4]]
}
/// A register of eight values of E from its limbs in transposed bytes.
#[inline(always)]
fn back(tr: Z, v: [Z; ED]) -> E8 {
    E8(crate::outer::arr::map(v, |x| K8(_mm512_permutexvar_epi8(tr, x))))
}
/// Adds the folds of the eight words x by the maps m to t, with x and t in transposed bytes.
#[inline(always)]
fn add_fold(t: &mut [Z; ED], x: &Z, m: &Mats) {
    // SAFETY: fold_word reads the eight words of x, which the reference keeps live.
    unsafe {
        let r = fold_word(x, m);
        for i in 0..ED {
            t[i] = x2(t[i], r[i])
        }
    }
}
/// Sends h_1..h_n of a round with eq(e, .) factored and moves the claim to h(x).
fn send(tr: &mut Prover, claim: &mut E, e: E, h: &[E]) -> E {
    tr.send_e(h);
    let x = tr.chal_d(h.len());
    *claim += e * h.iter().copied().sum::<E>() + x * h.iter().rev().fold(E::ZERO, |t, &c| c + x * t);
    x
}
/// The coefficients h_1..h_3 of w a along a pair, from w and a = g + b b' at 0 and 1 and a's leading one.
#[inline(always)]
fn cubic(w0: E, w1: E, a0: E, a1: E, a2: E) -> [E; 3] {
    let (wd, m) = (w0 + w1, a0 + a1 + a2);
    [w0 * m + wd * a0, w0 * a2 + wd * m, wd * a2]
}
/// b_0 to b_4, then g_x = b_x + b_(x+2) + O_x + RC.
type Row = [E8; 10];
/// Adds the round's terms of a pair of rows to acc.
#[inline(always)]
fn eval(lo: &Row, hi: &Row, w: &[E8; 5], e: E, acc: &mut (E8W, E8W)) {
    let (mut s, mut t) = (E8W::zero(), E8W::zero());
    for x in 0..5 {
        let (p, q) = ((x + 1) % 5, (x + 2) % 5);
        s += (lo[p] * lo[q] + lo[5 + x]).mul_wide(w[x]);
        t += ((lo[p] + hi[p]) * (lo[q] + hi[q])).mul_wide(w[x]);
    }
    let e = E8::splat(e);
    acc.0 += s.reduce().mul_wide(e);
    acc.1 += t.reduce().mul_wide(e);
}
/// Two zero accumulators.
fn zero2() -> (E8W, E8W) {
    (E8W::zero(), E8W::zero())
}
/// The sum of two pairs of accumulators.
fn add2(a: (E8W, E8W), b: (E8W, E8W)) -> (E8W, E8W) {
    (a.0 + b.0, a.1 + b.1)
}
/// Accumulators of the plane pass for a lane x of a call row: 14 products and 5 linear parts.
const PU: usize = 19;
/// Accumulators of the plane pass for an AND row: 27 products and 8 linear parts.
const PA: usize = 35;

/// The top layer's rounds. bs holds B(5) of the call rows, block by block (trace::States). Panics unless w fits the
/// layout (fits).
pub(crate) fn prove(lay: &Layout, w: &[u64], bs: &[[Z; 25]], tr: &mut Prover) -> (Step<E>, Vec<Carried<E>>) {
    assert!(super::super::keccak_layers::fits(lay, w), "{}", super::super::keccak_layers::FITS);
    let (v, lu, per, tb) = (row_vars(lay), lay.lu, lay.u() / 8, tables());
    assert!(lu >= 4 && bs.len() == 2 * lay.nb * per);
    let (a, r0) = super::top_point(tr, v);
    let (r0z, r0y, r0t) = (&r0[..6], &r0[6..9], &r0[9..]);
    let rc_of = |kind: u8| rc_kind(kind as usize, STRIDE - 1);
    let mut segs: Vec<Seg> = (0..2 * lay.nb)
        .map(|at| {
            let kind = kind(lay, at & 1, at / 2) as u8;
            Seg { at, kind, rc: rc_of(kind) }
        })
        .collect();
    segs.extend((lay.nb..lay.nb + lay.na).map(|b| Seg { at: 2 * b, kind: AND0, rc: 0 }));
    let pat: Vec<usize> = segs.iter().map(|s| pattern(s.kind)).collect();
    let (pats, npat) = (PATS, PATS.len());
    let np5 = 5 * npat;
    let (eu, es, lanes) =
        (eq_table(&r0t[..lu - 3]), eq_table(&r0t[lu - 3..v - 3]), E8::from_slice(&eq_table(&r0t[v - 3..])));
    let ap: Vec<E> = (0..5).map(|x| a.pow(x)).collect();
    // SAFETY: c < 64, s.at / 2 < nb + na and 8 k + 8 <= 2^lu, so the eight words end at most at 64 (nb + na) 2^lu <=
    // 2^mu = w.len(), as fits, asserted above, gives.
    let col = |s: Seg, c: usize, k: usize| unsafe { ld(w, ((c + 64 * (s.at / 2)) << lu) + 8 * k) };
    let threads = team::width();
    // The products on the grid of bits (the transposed grids of grid.rs), summed over rows and checked lanes, each
    // lane's weight folded into its blocks' weights. The Boolean points (register 0) are zero.
    let e0y = eq_table(r0y);
    let lw: Vec<E8> = (0..40).map(|l| lanes * E8::splat(ap[l % 5] * e0y[l / 5])).collect();
    let jobs = segs.len() * per / 2;
    // Lane-blocks of a job: two blocks of at most 25 checked lanes, and one to make the count even.
    const MLB: usize = 52;
    // SAFETY: each job reads w through col, within the bound above, and its own places of the local buffers t and wt.
    let body = |(mut acc, mut t, mut wt): (Vec<grid::Acc>, Vec<Z>, Vec<grid::Wt>), job: usize| unsafe {
        let (si, k0) = (job / (per / 2), 2 * (job % (per / 2)));
        let (s, p) = (segs[si], pat[si]);
        wt.clear();
        for k in k0..k0 + 2 {
            let e = E8::splat(eu[k] * es[s.at]);
            let mut put = |l: usize, g: &[Z; 14], h: &[Z; 14]| {
                grid::and_grids(g, h, t.as_mut_ptr().add(wt.len()), MLB);
                wt.push(grid::weight(lw[l] * e))
            };
            if s.kind == AND0 {
                for y in 0..ANDS {
                    put(5 * y, &grid::grid_of(col(s, y, k)), &grid::grid_of(col(s, ANDS + y, k)))
                }
            } else {
                let b = &bs[s.at * per + k];
                for y in 0..5 {
                    if !(0..5).any(|x| checked(&pats, p, 5 * y + x)) {
                        continue;
                    }
                    let g: [[Z; 14]; 5] = crate::outer::arr::from_fn(|x| grid::grid_of(b[5 * y + x]));
                    for x in 0..5 {
                        if checked(&pats, p, 5 * y + x) {
                            put(5 * y + x, &g[(x + 1) % 5], &g[(x + 2) % 5])
                        }
                    }
                }
            }
        }
        if wt.len() % 2 == 1 {
            for j in 0..grid::TW {
                t[j * MLB + wt.len()] = _mm512_setzero_si512()
            }
            wt.push([0; grid::NB])
        }
        for (j, a) in acc.iter_mut().enumerate() {
            grid::add(t.as_ptr().add(j * MLB), &wt, a)
        }
        (acc, t, wt)
    };
    let ng = (4 * threads).min(jobs).max(1);
    let zero = { _mm512_setzero_si512() };
    let sums = team::map(ng, |g| {
        (jobs * g / ng..jobs * (g + 1) / ng)
            .fold(
                (vec![BitSum::zero(); grid::TW], vec![zero; grid::TW * MLB], Vec::with_capacity(MLB)),
                &body,
            )
            .0
    })
    .into_iter()
    .reduce(|mut a, b| {
        for (x, y) in a.iter_mut().zip(&b) {
            for i in 0..8 * ED {
                x[i] = x2(x[i], y[i])
            }
        }
        a
    });
    let mut o = vec![E8::zero(); 8 * grid::TW];
    if let Some(s) = sums {
        o.as_chunks_mut::<8>().0.iter_mut().zip(&s).for_each(|(o, a)| grid::read(a, o))
    }
    let o = unpack(&o);
    let mut p: Vec<E> = grid::map().iter().map(|&b| o[b as usize]).collect();
    let mut claim = E::ZERO;
    let rz: Vec<E> = (0..6)
        .map(|k| {
            let mut h = [E::ZERO; 2];
            for (i, e) in eq_table(&r0z[k + 1..]).into_iter().enumerate() {
                let q = &p[3 * tri(i)..];
                h[0] += e * (q[0] + q[1] + q[2]);
                h[1] += e * q[2]
            }
            let x = send(tr, &mut claim, r0z[k], &h);
            p = p.chunks(3).map(|q| q[0] + x * (q[0] + q[1] + q[2] + x * q[2])).collect();
            x
        })
        .collect();
    // The products on the grid of planes and the linear parts, by pattern. A block's weight is e_mid e_hi e_lane: the
    // matrices hold sqrt(e_mid) for factors of products and e_mid for linear parts.
    let lz = pack(&eq_table(&rz));
    // A job takes the blocks of one kind whose numbers agree but for kb low bits of u and, in small banks, kx low bits
    // of b.
    let want = if segs.len() * per >= 32 * threads { 4 } else { 3 };
    let kb = (lu - 3).min(want);
    let kx = (want - kb).min(v - lu - 1);
    let mid = eq_table(
        &r0t[..kb].iter().chain(&r0t[lu - 2..lu - 2 + kx]).map(|&x| sqrt_fast(x)).collect::<Vec<_>>(),
    );
    let mm: Vec<(Mats, Mats)> =
        team::map(mid.len(), |k| (fold_mats(&lz, mid[k]), fold_mats(&lz, mid[k].sq())));
    let (ehi, ej, ebh) =
        (eq_table(&r0t[kb..lu - 3]), eq_table(&r0t[lu - 3..lu - 2]), eq_table(&r0t[lu - 2 + kx..v - 3]));
    let mut order: Vec<usize> = (0..segs.len()).collect();
    let key = |si: usize| ((segs[si].at / 2) >> kx, segs[si].kind);
    order.sort_by_key(|&si| key(si));
    let jobs: Vec<(&[usize], usize)> = order
        .chunk_by(|&a, &b| key(a) == key(b))
        .flat_map(|run| (0..per >> kb).map(move |ch| (run, ch)))
        .collect();
    let zero = { _mm512_setzero_si512() };
    // SAFETY: job reads its blocks of bs and its loads of w, within the bound above, and writes its own accumulators.
    let body = |job: usize| unsafe {
        let (run, ch) = jobs[job];
        let (mut q, mut lin) = ([E8W::zero(); 70], [[zero; ED]; 25]);
        let (mut xb, mut xl, mut f) = ([zero; 25], [zero; 25], [E8::zero(); 25]);
        for kk in 0..run.len() << kb {
            let s = segs[run[kk >> kb]];
            let (low, k) = (kk & ((1 << kb) - 1), (ch << kb) + (kk & ((1 << kb) - 1)));
            let (ms, me) = &mm[low + (((s.at / 2) & ((1 << kx) - 1)) << kb)];
            let t = |x: Z| _mm512_permutexvar_epi8(tb.tr, x);
            if s.kind == AND0 {
                for l in 0..3 * ANDS {
                    xb[l] = t(col(s, l, k))
                }
                fence(xb.as_mut_ptr());
                let m = *ms;
                for l in 0..2 * ANDS {
                    f[l] = back(tb.tr, fold_word(&xb[l], &m))
                }
                let m = *me;
                for y in 0..ANDS {
                    add_fold(&mut lin[y], &xb[2 * ANDS + y], &m)
                }
                let (g, h) = (grid3(&f[..8]), grid3(&f[8..16]));
                for i in 0..27 {
                    super::grid::mac(&mut q[i], &g[i], &h[i])
                }
                continue;
            }
            let b = &bs[s.at * per + k];
            for l in 0..25 {
                let o = match out_col(s.kind, l) {
                    Some(c) => col(s, c, k),
                    None => zero,
                };
                let o = if l == 0 { x2(o, _mm512_set1_epi64(s.rc as i64)) } else { o };
                // Lane-major, so that the five planes of a lane are adjacent.
                (xb[l % 5 * 5 + l / 5], xl[l % 5 * 5 + l / 5]) =
                    (t(b[l]), t(x3(b[l], b[l / 5 * 5 + (l + 2) % 5], o)));
            }
            fence(xb.as_mut_ptr());
            fence(xl.as_mut_ptr());
            let m = *ms;
            for l in 0..25 {
                f[l] = back(tb.tr, fold_word(&xb[l], &m))
            }
            // Products alternate with the folds of the linear parts, which use another port of the processor.
            let (m, first) = (me, sets(&f[5..10]));
            let mut g = first;
            for x in 0..5 {
                let h = if x == 4 { first } else { sets(&f[5 * ((x + 2) % 5)..][..5]) };
                for i in 0..14 {
                    super::grid::mac(&mut q[14 * x + i], &g[i], &h[i]);
                    if i % 3 == 0 {
                        add_fold(&mut lin[5 * x + i / 3], &xl[5 * x + i / 3], m)
                    }
                }
                g = h;
            }
        }
        let s = segs[run[0]];
        let e = E8::splat(ehi[ch] * ej[s.at & 1] * ebh[(s.at / 2) >> kx]) * lanes;
        let mut a = [E::ZERO; 5 * PU];
        if s.kind == AND0 {
            for i in 0..27 {
                a[i] = (q[i].reduce() * e).hsum()
            }
            for y in 0..ANDS {
                a[27 + y] = (back(tb.tr, lin[y]) * e).hsum()
            }
            (np5 * PU, PA, a)
        } else {
            for x in 0..5 {
                for i in 0..14 {
                    a[PU * x + i] = (q[14 * x + i].reduce() * e).hsum()
                }
                for y in 0..5 {
                    a[PU * x + 14 + y] = (back(tb.tr, lin[5 * x + y]) * e).hsum()
                }
            }
            (5 * PU * pat[run[0]], 5 * PU, a)
        }
    };
    let mut ys = vec![E::ZERO; np5 * PU + PA];
    for (at, n, a) in team::map(jobs.len(), body) {
        for (y, &x) in ys[at..at + n].iter_mut().zip(&a) {
            *y += x
        }
    }
    let mut ty: Vec<Vec<E>> = (0..np5)
        .map(|i| {
            let a = &ys[PU * i..PU * (i + 1)];
            let mut g: Vec<E> = (0..27)
                .map(|q| SETS.iter().position(|&s| s == planes(q) & 31).map_or(E::ZERO, |k| a[k]))
                .collect();
            for y in 0..5 {
                g[tri(y)] += a[14 + y]
            }
            if i == 0 {
                let a = &ys[np5 * PU..];
                for q in 0..27 {
                    g[q] += a[q]
                }
                for y in 0..ANDS {
                    g[tri(y)] += a[27 + y]
                }
            }
            g
        })
        .collect();
    let mut wy: Vec<Vec<E>> = (0..np5)
        .map(|i| {
            (0..8).map(|y| if checked(&pats, i / 5, i % 5 + 5 * y) { ap[i % 5] } else { E::ZERO }).collect()
        })
        .collect();
    let ry: Vec<E> = (0..3)
        .map(|k| {
            let mut h = [E::ZERO; 3];
            for (i, e) in eq_table(&r0y[k + 1..]).into_iter().enumerate() {
                let mut s = [E::ZERO; 3];
                for (t, w) in ty.iter().zip(&wy) {
                    let q = &t[3 * tri(i)..];
                    let c = cubic(w[2 * i], w[2 * i + 1], q[0], q[1], q[2]);
                    for d in 0..3 {
                        s[d] += c[d]
                    }
                }
                for d in 0..3 {
                    h[d] += e * s[d]
                }
            }
            let x = send(tr, &mut claim, r0y[k], &h);
            for t in ty.iter_mut() {
                *t = t.chunks(3).map(|q| q[0] + x * (q[0] + q[1] + q[2] + x * q[2])).collect()
            }
            for w in wy.iter_mut() {
                *w = w.chunks(2).map(|p| p[0] + x * (p[0] + p[1])).collect()
            }
            x
        })
        .collect();
    // Rows. The weights w_x of a pattern, and with them the segment's eq.
    let ey = eq_table(&ry);
    let my: Vec<Mats> = team::map(ey.len(), |k| fold_mats(&lz, ey[k]));
    // ey_0 lam(rc) for the round constant of each segment: one for each j.
    let rcv: Vec<E8> = {
        let l = unpack(&lz);
        let mut memo: Vec<(u64, E8)> = Vec::new();
        segs.iter()
            .map(|s| match memo.iter().find(|m| m.0 == s.rc) {
                Some(m) => m.1,
                None => {
                    let v = E8::splat(ey[0] * crate::outer::kernels::fold_bits(&l, s.rc));
                    memo.push((s.rc, v));
                    v
                }
            })
            .collect()
    };
    let ws: Vec<[E8; 5]> = segs
        .iter()
        .zip(&pat)
        .map(|(s, &p)| crate::outer::arr::from_fn(|x| E8::splat(wy[5 * p + x][0] * es[s.at])))
        .collect();
    let mut inv = r0t.to_vec();
    batch_inv(&mut inv);
    let total = |x: E8W| (x.reduce() * lanes).hsum();
    let n = segs.len() * per;
    let mut cur = crate::outer::pool::Buf::<u64>::pooled(n * 80 * ED);
    let mut nxt = crate::outer::pool::Buf::<u64>::pooled(n / 2 * 80 * ED + 8);
    // SAFETY: the pooled buffer holds at least n rows; the rows are written before they are read.
    let rows = |b: &mut crate::outer::pool::Buf<u64>, n: usize| unsafe {
        assert!((b.as_ptr() as usize).is_multiple_of(64));
        core::slice::from_raw_parts_mut(b.as_mut_ptr() as *mut Row, n)
    };
    let (mut cur, mut nxt) = (rows(&mut cur, n), rows(&mut nxt, n / 2));
    let eqs: Vec<Vec<E>> = (0..lu - 3).map(|k| eq_table(&r0t[k + 1..lu - 3])).collect();
    let body = |mut acc: (E8W, E8W), (i, out): (usize, &mut [Row])| {
        let (si, k0) = (2 * i / per, 2 * i % per);
        let s = segs[si];
        let mut x = [[zero; 50]; 2];
        let mut t = [[[zero; ED]; 10]; 2];
        let tp = |x: Z| _mm512_permutexvar_epi8(tb.tr, x);
        if s.kind == AND0 {
            for j in 0..2 {
                for l in 0..3 * ANDS {
                    x[j][l] = tp(col(s, l, k0 + j))
                }
            }
            fence(x.as_mut_ptr());
            for y in 0..ANDS {
                let m = my[y];
                for j in 0..2 {
                    for (k, at) in [1, 2, 5].into_iter().enumerate() {
                        add_fold(&mut t[j][at], &x[j][ANDS * k + y], &m)
                    }
                }
            }
            for j in 0..2 {
                out[j] = crate::outer::arr::from_fn(|l| back(tb.tr, t[j][l]))
            }
        } else {
            for j in 0..2 {
                for l in 0..25 {
                    x[j][l] = tp(bs[s.at * per + k0 + j][l]);
                    if let Some(c) = out_col(s.kind, l) {
                        x[j][25 + l] = tp(col(s, c, k0 + j))
                    }
                }
            }
            fence(x.as_mut_ptr());
            for y in 0..5 {
                let m = my[y];
                for j in 0..2 {
                    for l in 0..5 {
                        add_fold(&mut t[j][l], &x[j][5 * y + l], &m);
                        if out_col(s.kind, 5 * y + l).is_some() {
                            add_fold(&mut t[j][5 + l], &x[j][25 + 5 * y + l], &m)
                        }
                    }
                }
            }
            for j in 0..2 {
                out[j] = crate::outer::arr::from_fn(|l| back(tb.tr, t[j][l]));
                for l in 0..5 {
                    out[j][5 + l] = out[j][5 + l] + out[j][l] + out[j][(l + 2) % 5]
                }
                out[j][5] += rcv[si];
            }
        }
        eval(&out[0], &out[1], &ws[si], eqs[0][k0 / 2], &mut acc);
        acc
    };
    let gq = 2 * (n / 2).div_ceil(4 * threads).max(2);
    let mut s = team::map_chunks(&mut cur[..n], gq, |c, o| {
        o.chunks_mut(2).enumerate().fold(zero2(), |acc, (k, out)| body(acc, (c * gq / 2 + k, out)))
    })
    .into_iter()
    .fold(zero2(), add2);
    let mut rt = Vec::with_capacity(v);
    let mut n = n;
    for k in 0..lu - 3 {
        let (t0, ti) = (total(s.0), total(s.1));
        let h = [(claim + t0) * inv[k] + ti, ti];
        let x = send(tr, &mut claim, r0t[k], &h);
        rt.push(x);
        let (x, h, left) = (E8::splat(x), n / 2, per >> (k + 1));
        let step = |mut acc: (E8W, E8W), (i, (o, p)): (usize, (&mut [Row], &[Row]))| {
            for (y, p) in o.iter_mut().zip(p.chunks(2)) {
                for l in 0..10 {
                    y[l] = p[0][l] + (p[0][l] + p[1][l]) * x
                }
            }
            if left > 1 {
                eval(&o[0], &o[1], &ws[2 * i / left], eqs[k + 1][2 * i % left / 2], &mut acc)
            }
            acc
        };
        s = if h >= 32 {
            let (gq, curr) = (2 * h.div_ceil(2).div_ceil(2 * threads).max(4), &cur[..n]);
            team::map_chunks(&mut nxt[..h], gq, |c, o| {
                o.chunks_mut(2).enumerate().fold(zero2(), |acc, (k, op)| {
                    let q = c * gq / 2 + k;
                    step(acc, (q, (op, &curr[4 * q..(4 * q + 4).min(n)])))
                })
            })
            .into_iter()
            .fold(zero2(), add2)
        } else {
            nxt[..h].chunks_mut(2).zip(cur[..n].chunks(4)).enumerate().fold(zero2(), step)
        };
        core::mem::swap(&mut cur, &mut nxt);
        n = h;
    }
    // One block a segment is left; the rounds on j and b carry the mask. The rows that can hold data (cnt of them;
    // later ones are zero) sit in two pooled buffers that the rounds fold into each other, so that no round touches new
    // pages.
    let mut cnt = 2 * (lay.nb + lay.na);
    let (mut t, mut nt) = (top_take(cnt + 1), top_take(cnt / 2 + 1));
    for b in lay.nb..lay.nb + lay.na {
        (t[2 * b], t[2 * b + 1]) = ([E8::zero(); 10], [E8::zero(); 10])
    }
    if cnt == 0 {
        t[0] = [E8::zero(); 10]
    }
    for (s, r) in segs.iter().zip(cur.iter()) {
        t[s.at] = *r
    }
    let mut wt: Vec<[E; 5]> = (0..es.len())
        .map(|at| {
            let p = pattern(kind(lay, at & 1, at / 2) as u8);
            crate::outer::arr::from_fn(|x| wy[5 * p + x][0])
        })
        .collect();
    for k in lu - 3..v - 3 {
        if cnt % 2 == 1 {
            t[cnt] = [E8::zero(); 10]
        }
        let live = cnt.div_ceil(2);
        let eqk = eq_table(&r0t[k + 1..v - 3]);
        // Pairs go in tasks of JB while many are left. On b, not on j, a pair in one class has equal weights.
        const JB: usize = 2;
        let pairs = |q: usize| -> [E8W; 3] {
            let mut h = [E8W::zero(); 3];
            for pi in JB * q..(JB * (q + 1)).min(live) {
                let (p, w, e) = (&t[2 * pi..2 * pi + 2], &wt[2 * pi..2 * pi + 2], eqk[pi]);
                for x in 0..5 {
                    let (i, j) = ((x + 1) % 5, (x + 2) % 5);
                    let (a0, a2) =
                        (p[0][i] * p[0][j] + p[0][5 + x], (p[0][i] + p[1][i]) * (p[0][j] + p[1][j]));
                    let m = a0 + a2 + p[1][i] * p[1][j] + p[1][5 + x];
                    let w0 = E8::splat(e * w[0][x]);
                    h[0] += w0.mul_wide(m);
                    h[1] += w0.mul_wide(a2);
                    if w[0][x] != w[1][x] {
                        let wd = E8::splat(e * (w[0][x] + w[1][x]));
                        h[0] += wd.mul_wide(a0);
                        h[1] += wd.mul_wide(m);
                        h[2] += wd.mul_wide(a2);
                    }
                }
            }
            h
        };
        let (nq, add3) =
            (live.div_ceil(JB), |a: [E8W; 3], b: [E8W; 3]| [a[0] + b[0], a[1] + b[1], a[2] + b[2]]);
        let h = if live >= 8 {
            team::map(nq, pairs).into_iter().fold([E8W::zero(); 3], add3)
        } else {
            (0..nq).map(pairs).fold([E8W::zero(); 3], add3)
        };
        let x = send(tr, &mut claim, r0t[k], &h.map(total));
        rt.push(x);
        let x8 = E8::splat(x);
        let fold = |i: usize| -> [E8; 10] {
            let p = &t[2 * i..2 * i + 2];
            crate::outer::arr::from_fn(|l| p[0][l] + (p[0][l] + p[1][l]) * x8)
        };
        if live >= 8 {
            team::fill(&mut nt[..live], JB, fold)
        } else {
            for (i, o) in nt[..live].iter_mut().enumerate() {
                *o = fold(i)
            }
        }
        if live == 0 {
            nt[0] = [E8::zero(); 10]
        }
        core::mem::swap(&mut t, &mut nt);
        cnt = live;
        wt =
            wt.chunks(2).map(|p| crate::outer::arr::from_fn(|l| p[0][l] + x * (p[0][l] + p[1][l]))).collect();
    }
    let (wx, cols) = (wt[0], t[0].map(|x| x.to_array()));
    top_give(t);
    top_give(nt);
    let mut t: Vec<[E; 10]> = (0..8).map(|j| crate::outer::arr::from_fn(|l| cols[l][j])).collect();
    for k in v - 3..v {
        let mut h = [E::ZERO; 2];
        for (p, e) in t.chunks(2).zip(eq_table(&r0t[k + 1..])) {
            for x in 0..5 {
                let (i, j, we) = ((x + 1) % 5, (x + 2) % 5, e * wx[x]);
                let a2 = (p[0][i] + p[1][i]) * (p[0][j] + p[1][j]);
                h[0] += we * (a2 + p[0][i] * p[0][j] + p[0][5 + x] + p[1][i] * p[1][j] + p[1][5 + x]);
                h[1] += we * a2;
            }
        }
        let x = send(tr, &mut claim, r0t[k], &h);
        rt.push(x);
        t = t.chunks(2).map(|p| crate::outer::arr::from_fn(|l| p[0][l] + x * (p[0][l] + p[1][l]))).collect();
    }
    let (b, mut c) = (&t[0][..5], Native::new());
    tr.send_e(b);
    let eta = tr.chal_d(5);
    let ep = powers(&mut c, &eta);
    let claim = close(&mut c, &claim, &wx, b, &ep);
    let carried = top_carried(&mut c, lay, &wx, &ey, &ep);
    (Step { ep, ey, rz, rt, claim }, carried)
}
/// Eight plane values on {0, 1, inf}^3, at index d0 + 3 d1 + 9 d2.
#[inline(always)]
fn grid3(v: &[E8]) -> [E8; 27] {
    let a: [E8; 12] = crate::outer::arr::from_fn(|i| {
        let (d, r) = (i % 3, i / 3);
        match d {
            0 => v[2 * r],
            1 => v[2 * r + 1],
            _ => v[2 * r] + v[2 * r + 1],
        }
    });
    let b: [E8; 18] = crate::outer::arr::from_fn(|i| {
        let (lo, d, hi) = (i % 3, i / 3 % 3, i / 9);
        let (p, q) = (a[lo + 6 * hi], a[lo + 3 + 6 * hi]);
        match d {
            0 => p,
            1 => q,
            _ => p + q,
        }
    });
    crate::outer::arr::from_fn(|i| {
        let (lo, d) = (i % 9, i / 9);
        let (p, q) = (b[lo], b[lo + 9]);
        match d {
            0 => p,
            1 => q,
            _ => p + q,
        }
    })
}

/// The pool of rows of the top layer.
static POOL_SEG: std::sync::Mutex<Vec<Vec<[E8; 10]>>> = std::sync::Mutex::new(Vec::new());
/// A pooled buffer of at least n rows, whose contents are whatever they were, as take_raw.
fn top_take(n: usize) -> Vec<[E8; 10]> {
    super::take_raw(&POOL_SEG, n, [E8::zero(); 10])
}
/// Hands a buffer of top_take back.
fn top_give(v: Vec<[E8; 10]>) {
    super::give_raw(&POOL_SEG, v)
}
