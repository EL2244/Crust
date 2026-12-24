//! A test of what the arithmetic table means. Its rows run as a program on random words, with junk in each
//! word that no check names, and the rows of CK, WE, WK and WA are compared with the formulas of
//! aggregate-inner-proof.md, section 5, and of unregistered-keys.md, section 5, written here a second time.
use super::arithmetic::{base_row, program_order, slots};
use super::system::InnerSystem;
use crate::lattice::fq::*;
use crate::outer::exponent::{Class, TW};

const LIMB: u64 = (1 << 23) - 1;
fn limb(w: &[u64], at: usize, i: usize) -> u64 {
    w[at + i / 2] >> (32 * (i % 2)) & LIMB
}
fn k<const M: u32>(x: u64) -> G<M> {
    G::from((x % M as u64) as u32)
}
fn read<const M: u32>(w: &[u64], at: usize) -> G<M> {
    G(core::array::from_fn(|i| (limb(w, at, i) % M as u64) as u32))
}
fn eq<const M: u32>(p: &[G<M>]) -> Vec<G<M>> {
    let step =
        |t: Vec<G<M>>, x: &G<M>| [G::ONE - *x, *x].iter().flat_map(|f| t.iter().map(|e| *e * *f)).collect();
    p.iter().fold(vec![G::ONE], step)
}
fn powers<const M: u32>(x: G<M>, n: usize) -> Vec<G<M>> {
    core::iter::successors(Some(G::ONE), |p| Some(*p * x)).take(n).collect()
}
fn sum<const M: u32>(n: core::ops::Range<usize>, f: impl Fn(usize) -> G<M>) -> G<M> {
    n.map(f).sum()
}
fn power(x: u64, e: u64, m: u32) -> u32 {
    (0..64).rev().fold(1, |a, b| a * a % m as u64 * if e >> b & 1 == 1 { x } else { 1 } % m as u64) as u32
}

/// Runs half hf of the table for the count s.
fn half<const M: u32>(sys: &InnerSystem, hf: usize, s: usize) {
    let (t, p, module) = (&sys.shape, &sys.p, cfg!(feature = "module"));
    let (n, queries, any) = (p.log_keys, p.queries, p.keyless);
    let mut state = (2 * s + hf) as u64;
    let mut random = || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        (state ^ state >> 30)
            .wrapping_mul(0xbf58_476d_1ce4_e5b9)
            .rotate_left(31)
            .wrapping_mul(0x94d0_49bb_1331_11eb)
    };
    let mut w: Vec<u64> = (0..1 << t.l3).map(|x| if x < t.kp { 0 } else { random() }).collect();
    sys.konsts[hf].iter().for_each(|(at, x)| w[t.clear + at] = *x);
    for (i, at) in sys.clear_at[..=n].iter().enumerate() {
        w[t.clear + at..][..FW].copy_from_slice(&[(s >> (n - i) & 1) as u64, 0, 0, 0, 0])
    }
    t.link_at.iter().for_each(|x| w[TW * x.2 as usize..][..FW].fill_with(&mut random));
    w[TW * t.one] = 1;
    for r in
        program_order(t).unwrap().into_iter().filter(|r| !matches!(t.class[*r], Class::Link | Class::One))
    {
        let term = |(b, a): (usize, usize)| {
            let (row, v) = base_row(t, b);
            read::<M>(&w, TW * row).mul_x(v) * k(limb(&w, 0, a))
        };
        let v: G<M> = slots(t, r).map(term).sum();
        (0..DF).for_each(|i| w[TW * r + i / 2] |= (v.0[i] as u64) << (32 * (i % 2)))
    }
    let row = |r: usize| read::<M>(&w, TW * r);
    let link = |m: usize, l: usize| row(l + 64 * m);

    // The clear items in their order: values that the prover sends, and challenges of two limbs a coordinate.
    let next = core::cell::Cell::new(n + 1);
    let place = || t.clear + sys.clear_at[next.replace(next.get() + 1)];
    let sent = || read::<M>(&w, place());
    let drawn = || {
        let at = place();
        G::<M>(core::array::from_fn(|i| {
            ((limb(&w, at + i, 0) + (limb(&w, at + i, 1) << 23)) % M as u64) as u32
        }))
    };
    let wr = powers(drawn(), 130);
    let tf: Vec<_> = (0..n).map(|_| drawn()).collect();
    let quotient: Vec<_> = (0..256).map(|_| sent()).collect();
    let r = powers(drawn(), 257);
    let (mut claim, mut xs) = ((r[256] + G::ONE) * sum(0..256, |u| quotient[u] * r[u]), vec![]);
    for _ in 0..n {
        let (d0, d2, d3, x) = (sent(), sent(), sent(), drawn());
        claim = d0 + x * (claim - d0 - d0 - d2 - d3 + x * (d2 + x * d3));
        xs.insert(0, x)
    }
    let a: Vec<_> = (0..p.vals()).map(|_| sent()).collect();
    let (phi, mq) = (powers(drawn(), 18), powers(drawn(), queries + 1));
    let opened: Vec<usize> = (0..queries).map(|_| place()).collect();
    let value = |q: usize, i: usize| k::<M>(limb(&w, opened[q], i));

    // The weights of the key table's rows.
    let (pairs, spare) = if module { (36, 64) } else { (32, 16) };
    let entry = |group: usize, x: usize| match x {
        0..16 => wr[7 + 16 * group + x],
        _ if group + 6 * (x - 16) <= 10 => wr[7 + 96 + group + 6 * (x - 16)],
        _ => G::ZERO,
    };
    let pair = |c: usize| {
        if module {
            return (0..6)
                .filter(|g| g + 6 * (c % 2) <= 10)
                .map(|g| phi[g + 6 * (c % 2)] * entry(g, c / 2))
                .sum();
        }
        sum(0..11, |i| {
            let (at, turn) = ((c % 16 + i) % 16, if c % 16 + i < 16 { G::ONE } else { r[1] });
            if c < 16 || at < 11 { phi[i] * turn * wr[7 + c / 16 * 16 + at] } else { G::ZERO }
        })
    };
    let weight = |c: usize| match c {
        0..30 => phi[11 + c % 5] * wr[c / 5],
        30..36 => phi[16] * wr[c - 30],
        36 => phi[17],
        _ => pair(c - 37),
    };
    let column =
        |c: usize, h: usize| if c >= 37 { 4 * (c - 37) + h } else { 4 * pairs + p.npow() + 4 * c + h };
    let of_query = |q: usize| {
        let held = if any { 37 } else { 0 }..37 + pairs;
        sum(held, |c| weight(c) * sum(0..4, |h| r[64 * h] * value(q, column(c, h))))
    };
    let mut table = sum(0..a.len(), |i| phi[i] * a[i]) + sum(0..queries, |q| mq[queries - q] * of_query(q));
    let mut point = vec![];
    for _ in 0..6 + n {
        let (m0, m2, x) = (sent(), sent(), drawn());
        table = m0 + x * (table - m0 - m0 - m2 + x * m2);
        point.insert(0, x)
    }
    let ((xk, xl), fs, us) = (point.split_at(n), sent(), sent());
    assert_eq!(next.get(), sys.clear_at.len());
    let (ek, es, el) = (eq(xk), eq(&xs), eq(xl));

    // Checks 2 to 4.
    let low = (1 << (n / 2)) - 1;
    let groups =
        [(0, &xl[..3]), (7, &xl[3..]), (14, &xk[..n / 2]), (14 + low, &xk[n / 2..])].map(|g| (g.0, eq(g.1)));
    let at_query = |q: usize| -> G<M> {
        let one = |(first, e): &(usize, Vec<G<M>>)| {
            e[0] + sum(1..e.len(), |j| e[j] * value(q, 4 * pairs + first + j - 1))
        };
        groups.iter().map(one).product()
    };
    let r6: G<M> = (0..6).map(|i| G::ONE - xl[i] + xl[i] * r[1 << i]).product();
    let check2 = fs * (us * r6 + sum(0..queries, |q| mq[queries - q] * at_query(q))) - table;
    let shown = if any {
        sum(0..s, |x| ek[x] * es[x])
    } else {
        sum(0..1 << n, |x| ek[x] * read(&w, t.ehat + TW * x))
    };
    let check4 = sum(0..64, |l| el[l] * sum(0..9, |v| link(19 + v, l).mul_x(v))) - fs;

    // Check 1. Unregistered slots take the key's rows from the planes of lane 31.
    let et: G<M> = (0..n).map(|i| G::ONE - tf[n - 1 - i] - xs[i] + tf[n - 1 - i] * xs[i] * 2).product();
    let et = if hf == 0 { et } else { G::ZERO };
    let inverse = |x: u32| power(x.into(), M as u64 - 2, M);
    let own = |c: usize, u: usize| {
        let root = inverse(power(1753, 2 * (u as u8).reverse_bits() as u64 + 1, M));
        let turn = || r[..256].iter().rev().fold(G::ZERO, |acc, x| acc * root + *x) * inverse(256);
        link(28 + 4 * c + u / 64, u % 64) * if c == 5 { -(r[u] * 8192) } else { turn() }
    };
    let key = |c: usize| {
        if !any {
            a[11 + c]
        } else if hf == 1 {
            G::ZERO
        } else {
            sum(0..256, |u| own(c, u))
        }
    };
    let key: Vec<_> = (0..6).map(key).collect();
    let (even, odd) = if module {
        (sum(0..54, |x| wr[7 + 2 * x] * es[x]), sum(0..53, |x| wr[8 + 2 * x] * es[x]))
    } else {
        (sum(0..16, |x| wr[7 + x] * es[x]), sum(0..11, |x| wr[23 + x] * es[x]))
    };
    let rx = k(67_083_712);
    let held = [even, even * 64, even * rx, odd * 64, odd * rx];
    let segment = |m: usize| match m {
        0..5 => et * key[m] + a[m] - held[m],
        5 => et * key[5],
        6 => a[10],
        7..13 => -(et * wr[m - 7] * inverse(32)),
        13 => -(et * wr[6]),
        14 => et * key[0] * 1024 + a[5] - odd,
        _ => et * key[m - 14] * 1024 + a[m - 9] - held[m - 14] * 1024,
    };
    let segments: Vec<_> = (0..19).filter(|m| *m != 13 || !any).map(|m| (m, segment(m))).collect();
    let planes = sum(0..64, |l| r[l] * segments.iter().map(|(m, x)| *x * link(*m, l)).sum::<G<M>>());
    let offsets = sum(0..5, |i| key[i]) * 524_091 + sum(0..6, |i| wr[i]) * inverse(32);
    let tr = if any { G::ZERO } else { wr[6] * a[17] };
    let check1 = planes + et * (tr - sum(0..s, |j| es[j]) * sum(0..256, |u| r[u]) * offsets) - claim;

    let found: Vec<G<M>> = (0..4).map(|i| row(t.ck.0 + i)).collect();
    for (i, want) in [check1, check2, shown - us, check4].into_iter().enumerate() {
        assert!(found.contains(&want) || found.contains(&-want), "check {} in half {hf} at s = {s}", i + 1)
    }
    assert!((0..4 << n).all(|x| row(t.we.0 + x) == es[x / 4] * r[64 * (x % 4)]));
    assert!((0..1 << n).all(|x| row(t.wk.0 + x) == ek[x]));
    let wa = |x: usize| if x / 8 >= spare && x % 8 < 6 { wr[x % 8] * es[x / 8] } else { G::ZERO };
    assert!(!any || (0..8 << n).all(|x| row(t.wa.0 + x) == wa(x)))
}
fn both(sys: InnerSystem) {
    for s in [1 << sys.p.log_keys, (1 << sys.p.log_keys) / 2 + 5] {
        half::<Q>(&sys, 0, s);
        half::<P2>(&sys, 1, s)
    }
}
#[test]
fn the_table_makes_the_checks_for_registered_keys() {
    [8, 10, 12].into_iter().map(InnerSystem::registered).for_each(both)
}
#[cfg(not(feature = "module"))]
#[test]
fn the_table_makes_the_checks_for_unregistered_keys() {
    [6, 8, 10].into_iter().map(InnerSystem::any).for_each(both)
}
