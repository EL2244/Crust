//! The program of the ring check (aggregate-inner-proof.md, section 5; two-layer-variants.md, section 1;
//! unregistered-keys.md, section 5): rows and checks over F that the recorder runs once and both halves
//! share. Its rows keep a half within 2^12, 2^13 and 2^15 rows at 2^8, 2^10 and 2^12 registered keys.

use super::weights::Weights;
use super::*;
use crate::lattice::inner::key_table::KeyTableParams;

pub use crate::lattice::inner::digest::DIGITS;
pub use crate::lattice::inner::digest::RX;
pub use crate::lattice::inner::digest::SPARE;
pub use crate::lattice::inner::key_table::ALL_ROWS;
/// The values that the ring check reads after the slot rounds: A_0 to A_10, a_0 to a_5 and TR.
pub const VALUES: usize = DIGITS + L + 2;
/// The columns of a key's pair rows, which stand first in each half of a row of the key table.
pub const MATRIX_COLS: usize = crate::lattice::inner::key_table::PAIR_COLS;

/// The place of column (c, h) among a half's values in a row, with np power columns: the pair rows' columns,
/// then the power columns, then those of the 37 key rows.
pub(crate) fn column_at(c: usize, h: usize, np: usize) -> usize {
    if c >= NP { HI * (c - NP) + h } else { MATRIX_COLS + np + HI * c + h }
}
/// An eq table of five or more coordinates as the product of a table of three and a table of the rest, which
/// takes fewer rows.
fn eq_rows2(c: &mut Rec, site: &'static str, pts: &[Fv]) -> Vec<Fv> {
    if pts.len() < 5 {
        return eq_rows(c, site, pts);
    }
    let (a, b) = (eq_rows(c, site, &pts[..3]), eq_rows(c, site, &pts[3..]));
    c.each(site, a.len() * b.len(), |c, i| c.row(&[pr(b[i >> 3], a[i & 7])]))
}
/// The term -k x for an integer k, reduced modulo each half's prime.
fn less(k: u64, x: Fv) -> Term {
    Term::Two(two(|m| m - k % m), x)
}

/// The program: the four checks, in the order 2, 3, 4, 1. For unregistered slots the key rows, tr and the
/// bitmap leave, and any_keys gives the keys' values and check 3.
pub fn equations(c: &mut Rec, cl: &Clear, p: &KeyTableParams) {
    let (n, nk, t, np) = (p.log_keys, 1usize << p.log_keys, p.queries, p.npow());
    let keyless = p.keyless;
    let nvals = p.vals();
    let mut cur = Cur::new(cl);
    let chal = |c: &mut Rec, cur: &mut Cur| c.chal(cur.next(Kind::Chal));
    let read = |c: &mut Rec, cur: &mut Cur| c.read(cur.next(Kind::Read));
    let sb: Vec<Fv> = (0..=n).map(|_| c.read(cur.next(Kind::Stmt))).collect();
    let sbit = |k: usize| sb[n - k];
    let zero = Fv::Konst(F::ZERO);
    // The constants' rows are made first, so that no loop makes one in its first iteration only.
    for k in [F::ZERO, F::from(Q - 1), F::from(Q - 2)] {
        c.konst_first(k)
    }
    for v in 1..DF {
        c.konst_first(xpow(v))
    }
    let wp = {
        let x = chal(c, &mut cur);
        powers(c, "wr_k", x, Weights::POWERS)
    };
    let wr = &wp[..K + 1];
    let weights = Weights::new(c, &wp);
    let tf: Vec<Fv> = c.each("tf", n, |c, _| chal(c, &mut cur));
    let quot: Vec<Fv> = (0..256).map(|_| read(c, &mut cur)).collect();
    let r = chal(c, &mut cur);
    // A slot round maps its claim to x times it plus terms of the message. So the rounds start at zero here,
    // and check 1 adds the start claim times the product of the challenges.
    let mut claim = zero;
    let xd: Vec<Fv> = c.each("slot round", n, |c, _| {
        let (d0, d2, d3) = (read(c, &mut cur), read(c, &mut cur), read(c, &mut cur));
        let x = chal(c, &mut cur);
        let ha = c.row(&[s1(d2), pr(x, d3)]);
        let hb = c.row(&[s1(claim), sk(Q - 2, d0), minus(d2), minus(d3), pr(x, ha)]);
        claim = c.row(&[s1(d0), pr(x, hb)]);
        x
    });
    let xs: Vec<Fv> = xd.iter().rev().copied().collect();
    let kv: Vec<Fv> = (0..nvals).map(|_| read(c, &mut cur)).collect();
    let va = &kv[..DIGITS];
    let ek: Vec<Fv> = c.each("eq tf", n, |c, i| {
        let p = pr(tf[i], xd[i]);
        c.row(&[s1(one()), minus(tf[i]), minus(xd[i]), p, p])
    });
    let eq_tf = chain(c, "eq tf prod", &ek);
    // et = on eq(tf, xs): the ring equation holds modulo q alone, so half 1 takes zero.
    let on = two(|m| (m == Q as u64) as u64);
    let et = c.row(&[Term::Two(on, eq_tf)]);
    let phi = {
        let x = chal(c, &mut cur);
        powers(c, "phi_i", x, nvals)
    };
    let r8 = powers(c, "r^u", r, 8);
    let r_8 = c.mul(r8[7], r);
    let rr8 = powers(c, "r^8u", r_8, 8);
    let r64 = c.mul(rr8[7], r_8);
    let r128 = c.mul(r64, r64);
    let r192 = c.mul(r128, r64);
    let r256 = c.mul(r128, r128);
    let rhi = [one(), r64, r128, r192];
    let r2k = [r, r8[2], r8[4], rr8[1], rr8[2], rr8[4], r64, r128];
    let mq = chal(c, &mut cur);
    let opened: Vec<usize> = (0..t).map(|_| cur.next(Kind::Opened)).collect();
    let pair_wc = weights.wc(c, &phi, r);
    let wk: Vec<Fv> = c.each("wc", if keyless { 0 } else { NP }, |c, i| {
        if i < K * L {
            c.mul(phi[DIGITS + i % L], wr[i / L])
        } else if i < K * L + K {
            c.mul(phi[DIGITS + L], wr[i - K * L])
        } else {
            c.mul(phi[VALUES - 1], one())
        }
    });
    // (row of the key, wc) in the order of a row's columns. One running sum for each h spares a row for each
    // column.
    let wc: Vec<(usize, Fv)> = (NP..ALL_ROWS).zip(pair_wc).chain(wk.into_iter().enumerate()).collect();
    let mut acc = [zero; HI];
    c.each("y_q", t, |c, q| {
        for (h, x) in acc.iter_mut().enumerate() {
            let mut terms: Vec<Term> = wc
                .iter()
                .map(|&(row, w)| {
                    let y = c.clear_field(opened[q], 32 * column_at(row, h, np));
                    Term::Lane(w, y)
                })
                .collect();
            terms.push(pr(mq, *x));
            *x = c.row(&terms)
        }
    });
    let ys: Vec<Term> = (0..HI).map(|h| pr(rhi[h], acc[h])).collect();
    let ys = c.row(&ys);
    let mut vr: Vec<Term> = (0..nvals).map(|i| pr(phi[i], kv[i])).collect();
    vr.push(pr(mq, ys));
    let mut v = c.row(&vr);
    // The rounds on the key table: bits 5 to 0 of l, then bits nu - 1 to 0 of the key.
    let ch: Vec<Fv> = c.each("key table round", HB + n, |c, _| {
        let (m0, m2) = (read(c, &mut cur), read(c, &mut cur));
        let x = chal(c, &mut cur);
        let y = c.row(&[s1(v), sk(Q - 2, m0), minus(m2), pr(x, m2)]);
        v = c.row(&[s1(m0), pr(x, y)]);
        x
    });
    let xl: Vec<Fv> = (0..HB).map(|k| ch[HB - 1 - k]).collect();
    let xk: Vec<Fv> = (0..n).map(|k| ch[HB + n - 1 - k]).collect();
    let (fs, us) = (read(c, &mut cur), read(c, &mut cur));
    let tb0 = eq_rows(c, "eq xl lo", &xl[..3]);
    let tb1 = eq_rows(c, "eq xl hi", &xl[3..]);
    let r6f: Vec<Fv> = c.each("R6", HB, |c, k| c.row(&[s1(one()), minus(xl[k]), pr(xl[k], r2k[k])]));
    let r6 = chain(c, "R6 prod", &r6f);
    let h2 = n / 2;
    let tb2 = eq_rows2(c, "eq xk lo", &xk[..h2]);
    let tb3 = eq_rows2(c, "eq xk hi", &xk[h2..]);
    let tabs = [&tb0, &tb1, &tb2, &tb3];
    let sites = ["D0", "D1", "D2", "D3"];
    let d: Vec<Vec<Fv>> = (0..4)
        .map(|g| {
            let first = MATRIX_COLS + p.pow_groups()[..g].iter().map(|x| x.1).sum::<usize>();
            c.each(sites[g], t, |c, q| {
                let mut terms = vec![s1(tabs[g][0])];
                for j in 1..tabs[g].len() {
                    let y = c.clear_field(opened[q], 32 * (first + j - 1));
                    terms.push(Term::Lane(tabs[g][j], y));
                }
                c.row(&terms)
            })
        })
        .collect();
    let mut acc = zero;
    c.each("X_q", t, |c, q| {
        let p01 = c.mul(d[0][q], d[1][q]);
        let p012 = c.mul(p01, d[2][q]);
        acc = c.row(&[pr(p012, d[3][q]), pr(mq, acc)])
    });
    let wstar = c.row(&[pr(r6, us), pr(mq, acc)]);
    // Check 2.
    eq_check(c, vec![pr(wstar, fs)], v);
    let lo_s = eq_rows2(c, "eq xs lo", &xs[..h2]);
    let hi_s = eq_rows2(c, "eq xs hi", &xs[h2..]);
    let low = (1 << h2) - 1;
    let mut e0 = vec![one(); nk];
    c.each("we", HI << n, |c, x| {
        let (j, h) = (x / HI, x % HI);
        if h == 0 {
            e0[j] = c.mul(hi_s[j >> h2], lo_s[j & low])
        } else {
            c.mul(rhi[h], e0[j]);
        }
    });
    c.each("wk", nk, |c, k| c.mul(tb3[k >> h2], tb2[k & low]));
    if keyless {
        slot_weights(c, wr, &e0, zero);
        check_own_offset(c, &xk, &xs, sbit, us, zero);
    } else {
        let eh: Vec<Fv> = c.each("eh", nk, |c, k| c.ehat(k));
        let inner: Vec<Fv> = c.each("us part", tb2.len(), |c, l| {
            let terms: Vec<Term> = (0..tb3.len()).map(|h| pr(tb3[h], eh[h * tb2.len() + l])).collect();
            c.row(&terms)
        });
        let terms = (0..tb2.len()).map(|l| pr(tb2[l], inner[l])).collect();
        // Check 3.
        eq_check(c, terms, us);
    }
    // sel(xs) = sum_(j < s) eq(xs, j), by prefix products over the bits of s.
    let sel = {
        let (mut pk, mut qs) = (one(), vec![s1(sbit(n))]);
        c.each("sel", n - 1, |c, i| {
            let (b, om) = (sbit(n - 1 - i), one_minus(c, xd[i]));
            qs.push(Term::Lane(c.mul(om, pk), b));
            let x = Term::Lane(xd[i], b);
            let e = c.row(&[s1(om), minus(b), x, x]);
            pk = c.mul(pk, e)
        });
        let om = one_minus(c, xd[n - 1]);
        qs.push(Term::Lane(c.mul(om, pk), sbit(0)));
        c.row(&qs)
    };
    let lk: Vec<Fv> = c.each("LK", LO * DF, |c, x| c.link(CLASS_LK, (x / DF + LO * (x % DF)) as u32));
    let fu: Vec<Fv> = c.each("F_u", LO, |c, u| {
        let terms: Vec<Term> = (0..DF).map(|v| Term::Scal(xpow(v), lk[u * DF + v])).collect();
        c.row(&terms)
    });
    let folded = dot2(c, "fs fold", &tb0, &tb1, &fu);
    // Check 4.
    eq_check(c, vec![s1(folded)], fs);
    let a = if keyless { key_values(c, &r2k, [&r8, &rr8, &rhi]) } else { kv[DIGITS..VALUES - 1].to_vec() };
    let fk: Vec<Fv> = c.each("S_r", 8, |c, i| c.row(&[s1(one()), s1(r2k[i])]));
    let s_r = chain(c, "S_r prod", &fk);
    // sw1 and sw2, the weights of the digest's elements on the spare slots, and the segment weights ws of
    // check 1.
    let [sw1, sw2] = weights.sw(c, &e0);
    let ta: Vec<Fv> = c.each("T a", L + 1, |c, i| c.mul(et, a[i]));
    let sl = [(1, sw1), (64, sw1), (RX, sw1), (64, sw2), (RX, sw2)];
    let sh = |i: usize| if i == 0 { (1, sw2) } else { (1024 * sl[i].0, sl[i].1) };
    let wlo: Vec<Fv> = c.each("ws lo", L, |c, i| c.row(&[s1(ta[i]), s1(va[i]), less(sl[i].0, sl[i].1)]));
    let whi: Vec<Fv> = c.each("ws hi", L, |c, i| {
        let (k, x) = sh(i);
        c.row(&[sk(1024, ta[i]), s1(va[L + i]), less(k, x)])
    });
    let whc = c.row(&[s1(va[2 * L])]);
    let inv32 = two(|m| m - invm(32, m as u32) as u64);
    let tn = c.row(&[Term::Two(inv32, et)]);
    let wy: Vec<Fv> = c.each("ws y", K, |c, k| c.mul(tn, wr[k]));
    let tw6 = (!keyless).then(|| c.mul(et, wr[K]));
    let wtr = tw6.map_or(zero, |x| c.row(&[minus(x)]));
    let ws: Vec<Fv> = [&wlo[..], &[ta[L], whc], &wy, &[wtr], &whi].concat();
    let px = chain(c, "x prod", &xd);
    let r1 = c.row(&[minus(r256), minus(one())]);
    let g0 = c.mul(px, r1);
    let gh: Vec<Fv> = (0..HI).map(|h| if h == 0 { g0 } else { c.mul(rhi[h], g0) }).collect();
    let ls: Vec<Fv> = (0..SEGMENTS * LO)
        .map(|x| if keyless && x / LO == SEG_TR { zero } else { c.link(CLASS_LS, x as u32) })
        .collect();
    let u: Vec<Fv> = c.each("U", LO, |c, l| {
        let terms: Vec<Term> = (0..SEGMENTS)
            .filter(|m| !keyless || *m != SEG_TR)
            .map(|m| pr(ws[m], ls[LO * m + l]))
            .chain((0..HI).map(|h| pr(gh[h], quot[LO * h + l])))
            .collect();
        c.row(&terms)
    });
    let fold = dot2(c, "FOLD", &r8, &rr8, &u);
    let terms: Vec<Term> = (0..L).map(|p| sk(Q - ZOFF, ta[p])).chain(wy.iter().map(|x| s1(*x))).collect();
    let off = c.row(&terms);
    let ss = c.mul(sel, s_r);
    let tr = tw6.map(|x| pr(x, kv[VALUES - 1]));
    let terms = [s1(fold)].into_iter().chain(tr).chain([pr(ss, off)]).collect();
    // Check 1.
    eq_check(c, terms, claim);
    assert!(cur.it.next().is_none(), "clear words left over");
}
