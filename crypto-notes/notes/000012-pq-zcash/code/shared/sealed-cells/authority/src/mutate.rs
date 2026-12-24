//! Random changes to honest witnesses, on which the circuits and the integer model must agree.
use crate::chain::*;
use crate::relation::*;
use crate::sample::*;
use crate::*;
use base::Rng;
use step::Registry;
use values::value::Witness;
use values::*;

fn word(g: &mut Rng, x: &mut u64) {
    let edge = [0, 1, 2, 3, 15, 16, 255, 256, (1 << 32) - 1, 1 << 32, (1 << 51) - 1, 1 << 51, 1 << 62, (1 << 63) - 1, 1 << 63, !0];
    *x = match g.below(5) {
        0 => *x ^ 1 << g.below(64),
        1 => x.wrapping_add(1),
        2 => x.wrapping_sub(1),
        3 => *x ^ 1,
        _ => edge[g.below(16) as usize],
    }
}
fn dig(g: &mut Rng, pool: &[Dg], x: &mut Dg) {
    match g.below(3) {
        0 => x[g.below(4) as usize] ^= 1 << g.below(64),
        1 => *x = Z,
        _ => *x = pool[g.below(pool.len() as u64) as usize],
    }
}

fn value_change(g: &mut Rng, w: &mut Witness) {
    let j = g.below(2) as usize;
    let pool = [w.fact.root, w.fact.nf[0], w.fact.nf[1], w.fact.cm[0], w.fact.rk, w.fact.lk, w.input[0].pol, w.input[1].pol];
    let (s, o, x) = (&mut w.input[j], &mut w.output[j], &mut w.fact);
    match g.below(24) {
        0 => word(g, &mut x.first),
        1 => word(g, &mut x.last),
        2 => word(g, &mut x.out),
        3 | 4 => word(g, &mut w.e[j]),
        5 | 6 => word(g, &mut s.v),
        7 => word(g, &mut s.meta.mode),
        8 | 9 => word(g, &mut s.meta.amt),
        10 => word(g, &mut s.meta.w2),
        11 | 12 => word(g, &mut o.v),
        13 => dig(g, &pool, &mut s.pol),
        14 => dig(g, &pool, &mut s.nk.x),
        15 => dig(g, &pool, &mut s.rho),
        16 => dig(g, &pool, &mut o.pk),
        17 => dig(g, &pool, &mut x.root),
        18 => dig(g, &pool, &mut x.nf[j]),
        19 => dig(g, &pool, &mut x.cm[j]),
        20 => dig(g, &pool, [&mut x.rk, &mut x.lk][j]),
        21 => dig(g, &pool, &mut x.lk_next),
        22 => s.path[g.below(48) as usize].0 ^= 1,
        _ => (s.v, s.meta.amt, o.v) = (0, 0, o.v.wrapping_sub(s.v)),
    }
}

fn seat_change(g: &mut Rng, pool: &[Dg], seats: &[Seat], s: &mut Seat) {
    match g.below(11) {
        0 => word(g, &mut s.act),
        1 => word(g, &mut s.new),
        2 => word(g, &mut s.t),
        3 => s.idx = g.below(16),
        4 => dig(g, pool, &mut s.kr),
        5 => dig(g, pool, &mut s.kd),
        6 => dig(g, pool, &mut s.uw),
        7 => dig(g, pool, &mut s.msg),
        8 => dig(g, pool, &mut s.path[(s.idx % 4) as usize]),
        _ => *s = seats[g.below(seats.len() as u64) as usize].clone(),
    }
}

fn step_change(g: &mut Rng, pool: &[Dg], seats: &[Seat], w: &mut Step) {
    w.mask.resize(32, 0);
    w.open.resize(32, Opening::default());
    w.rk.resize(32, Z);
    let (i, k) = (g.below(4) as usize, g.below(3) as usize);
    match g.below(22) {
        0 => word(g, &mut w.on_p),
        1 => word(g, &mut w.on_o),
        2 => word(g, &mut w.cov),
        3 => word(g, &mut w.state.need),
        4 => word(g, &mut w.state.last),
        5 => dig(g, pool, &mut w.state.ak[i]),
        6 => dig(g, pool, &mut w.p),
        7 => dig(g, pool, &mut w.o),
        8 => dig(g, pool, &mut w.msg),
        9 => dig(g, pool, &mut w.m[k]),
        10 => dig(g, pool, &mut w.rk[i]),
        11 | 12 => word(g, &mut w.close[k]),
        13 | 14 => word(g, &mut w.mask[i]),
        15 => word(g, &mut w.replace[k]),
        16 | 17 => word(g, &mut w.open[i].pick[k % 2][i % 2]),
        18 => word(g, &mut w.keep),
        _ => seat_change(g, pool, seats, &mut w.seat),
    }
}

/// Runs n cases of each circuit; returns (cases, accepted) for P, Au0, Au and J, and panics on a disagreement.
pub fn compare(wl: &Wallet, r: &Registry, seed: u64, n: usize) -> [(usize, usize); 4] {
    let (p, g) = (&wl.auth, &mut Rng::new(seed));
    let acc: Vec<Account> = [(1, 1), (2, 3), (6, 9), (1, 2)].iter().map(|x| Account::new(p, g, x.0, x.1)).collect();
    let pols = [[0, 1], [1, 0], [2, 2], [3, 2]].map(|q| q.map(|i| acc[i].pol()));
    let cells = values::sample::cells(&wl.value, g, &pols, 9);
    let s = subject(g, &cells);
    let masks = [masked(p, &s, &cells, &[2, 3], 1, &[(&acc[2], &[0, 1, 3, 4, 6, 8]), (&acc[3], &[1])]),
        masked(p, &s, &cells, &[0, 1], 0, &[(&acc[0], &[0]), (&acc[1], &[0, 2])])];
    let pl = plan(p, &s, &masks);
    let start = pl.start.clone().unwrap();
    let mut roots = vec![model::au0(p, &start).unwrap()];
    pl.steps.iter().for_each(|w| roots.push(model::au(p, roots.last().unwrap(), w).unwrap()));
    let mut seats: Vec<Seat> = start.seats.iter().chain(pl.steps.iter().map(|w| &w.seat)).cloned().collect();
    seats.push(Seat::idle(p));
    let mut pool: Vec<Dg> = acc.iter().map(|a| a.pol()).chain(s.m).chain(s.rk.clone()).chain(roots.clone()).collect();
    pool.extend(pl.steps.iter().flat_map(|w| [w.p, w.o, w.msg]));
    pool.extend(seats.iter().flat_map(|x| [x.kd, x.kr]));
    let mut out = [(n, 0); 4];
    let mut same = |k: usize, a: Option<Dg>, b: Option<Dg>| {
        base::failed();
        assert_eq!(a, b, "circuit {k}");
        out[k].1 += a.is_some() as usize;
    };
    for _ in 0..n {
        let times = 1 + g.below(3);
        let mut w = cells[g.below(4) as usize].clone();
        (0..times).for_each(|_| value_change(g, &mut w));
        // half of the cases recompute the digests, so that the arithmetic decides
        if g.below(2) == 0 {
            w.seal_fact(wl.value.suite);
        }
        same(0, r.apply(P, &[], &w), model::p(&wl.value, &w));

        let mut w = start.clone();
        for _ in 0..times {
            match g.below(8) as usize {
                0 => word(g, &mut w.keep),
                1 => dig(g, &pool, &mut w.msg),
                i => seat_change(g, &pool, &seats, &mut w.seats[i % 4]),
            }
        }
        same(1, r.apply(AU0, &[], &w), model::au0(p, &w));

        let i = g.below(pl.steps.len() as u64) as usize;
        let (mut w, mut kid) = (pl.steps[i].clone(), roots[i]);
        (0..times).for_each(|_| step_change(g, &pool, &seats, &mut w));
        if g.below(2) == 0 {
            let t = Subject { m: w.m, rk: w.rk.clone(), ..Default::default() };
            (w.p, w.o) = (t.part(w.cov & 0xffff_ffff), ok(&Tally { need: w.state.need & 255, last: w.state.last & 255, ..w.state }, &w.msg));
            kid = sn(&w.p, &w.o);
        }
        same(2, r.apply(AU, &[kid], &w), model::au(p, &kid, &w));

        let mut w = Join { m: classes(&s.m), r: s.r(), cov: [3, 12], o: [pool[0], Z], free: Z };
        let kids = |w: &Join| [0, 1].map(|i| sn(&part(w.cov[i] & 0xffff_ffff, &w.m, &w.r), &w.o[i]));
        let mut k = kids(&w);
        for _ in 0..times {
            match g.below(6) as usize {
                0 => dig(g, &pool, &mut w.m),
                1 => dig(g, &pool, &mut w.r),
                2 => dig(g, &pool, &mut w.o[0]),
                i => word(g, &mut w.cov[i % 2]),
            }
        }
        if g.below(2) == 0 {
            k = kids(&w);
        }
        same(3, r.apply(J, &k, &w), model::join(&k, &w));
    }
    out
}
