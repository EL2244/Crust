//! The tests of prepare::tests on key generation: the key and all opened values against a program in the clear on the dealt
//! values, a run in which the masks move, and one in which pads turn.
use std::collections::BTreeSet;

use harness::seed::Seeds;
use moulin_core::clear;
use moulin_core::dist::CANDIDATE_BITS;
use moulin_core::gauss::widths::square;

use super::*;
use crate::coordinator::{Keying, Turn};
use crate::deal::Deal;
use crate::deal::tests::{as_specified, through};
use crate::ext::encapsulate;
use crate::fold;
use crate::prepare::tests::*;
use crate::run::World;
use crate::suite::{D, DQ, FOR_KEM, PARAMS};

/// The count of plain values.
fn plain() -> usize {
    let [k1, k2] = fold::pieces(SIZES.products);
    SIZES.signs + SIZES.masks + D * (4 + 2 * k1 + 2 * k2)
}

/// The sources whose signs must turn, so that these candidates and no other of the first four lie out of range.
fn turned(out: &[usize], t: usize) -> Vec<usize> {
    let (f, place) = ((t - 1) / 2, |c, j| QUOTIENT_BITS * LEN_K + CANDIDATE_BITS * c + j);
    let plain =
        RUN.with_borrow(|run| read(&run.log, "plain", &Vec::from_iter(1..=t as u8), f + 1, &[Fp::ZERO]));
    let top =
        |c| (if out.contains(&c) { 40 } else { 43 }..44).map(move |j| (place(c, j), out.contains(&c) as u8));
    (0..4).flat_map(top).filter(|&(n, due)| bit(plain[n]) != due).map(|(n, _)| n).collect()
}

/// One run on these seeds. It gives the log, and the shares if the key passes.
fn run(world: &World, t: usize, seed: u8, out: &[usize], moves: bool) -> (Log, Vec<Share>) {
    RUN.take();
    let (n, kept) = (world.nodes.len(), [SIZES.kept[0] + D, SIZES.kept[1] + DQ]);
    let (committee, seeds) = (world.committee(t, 0, n), |i: usize, k: u8| [seed, i as u8, k, 0].repeat(16));
    let seeds = |i, k| seeds(i, k).try_into().unwrap();
    let (mut desk, task) = Keying::keygen(&committee);
    let start = |i: usize| {
        KeyGen::start(
            &committee,
            world.nodes[i].kem[..].try_into().unwrap(),
            &task,
            &[seeds(i, 0), seeds(i, 1)],
        )
    };
    let (mut parties, first): (Vec<_>, Vec<_>) = (0..n).flat_map(start).unzip();
    let (mut messages, mut shares) = (Vec::from_iter(first.into_iter().map(Some)), Vec::new());
    for round in 1..if moves { 17 } else { 28 } {
        note_sent(round, parties[0].ch.fields(), &messages);
        let Ok(Turn::Reply(reply)) = desk.round(&messages) else { break };
        let turned = if round == 3 { turned(out, t) } else { Vec::new() };
        for (i, party) in parties.iter_mut().enumerate() {
            let engine = &mut party.engine;
            if round == 2 {
                let landed =
                    Landed::cut(party.ch.fields().to_vec(), &party.ch.group, i, &reply.to(i)).unwrap();
                let deals = [Deal { kept: false, counts: [plain(), DQ] }, Deal { kept: true, counts: kept }];
                let [a, b] = [0, 1].map(|n| as_specified(&party.ch, deals[n], &landed, n));
                note("plain", i, &a.0);
                note("kept", i, &b.0);
                note("kept q", i, &b.1);
            } else if round > 2 && round < if moves { 4 } else { 22 } {
                still("plain", i, &engine.work.plain);
                still("kept", i, &engine.kept.0);
                still("kept q", i, &engine.kept.1);
            }
            if round == 3 && engine.deals_in() {
                turned.iter().for_each(|&n| engine.work.plain[n] = -engine.work.plain[n]);
                note("plain", i, &engine.work.plain);
            }
            for n in SIZES.signs..if moves && round == 3 && engine.deals_in() {
                SIZES.signs + SIZES.masks
            } else {
                0
            } {
                engine.work.plain[n] = engine.work.plain[n] + moved(0, n, 0);
            }
            for n in FIRST_MASK..if moves && round == 3 { SIZES.kept[0] } else { 0 } {
                engine.kept.0[n] = engine.kept.0[n] + moved(1, n, 0);
            }
            messages[i] = match party.round(&reply.to(i), &seeds(i, 2)) {
                Ok(Step::Send(message)) => Some(message),
                Ok(Step::Done(share, message)) => {
                    shares.push(share);
                    Some(message)
                }
                Err(_) => None,
            };
        }
    }
    (RUN.take().log, shares)
}

/// The trit of a source a: with b the cube root of a^3 that is itself a cube, a/b is 1, omega or omega^2.
fn trit(a: Fp) -> i64 {
    let order = (P - 1) / 3;
    let third = (1..3).map(|x| x * order + 1).find(|x| x % 3 == 0).unwrap() / 3;
    let (u, omega) = (a * a.pow(3).pow(third).inv(), Fp::from_i64(7).pow(order));
    (u == omega) as i64 - (u == omega * omega) as i64
}

fn audit(t: usize, n: usize, out: &[usize]) -> Result<(), &'static str> {
    let world = World::unsealed(n, Seeds::Fixed("audit"));
    let (seed, (base, shares)) = (0..8)
        .map(|seed| (seed, run(&world, t, seed, out, false)))
        .find(|run| run.1.1.len() == n)
        .ok_or("no key")?;
    let (old, f, masks) = (Vec::from_iter(1..=n as u8), (t - 1) / 2, run(&world, t, seed, out, true).0);
    let p = |name: &str| read(&base, name, &old, f + 1, &[Fp::ZERO]);
    let q = |name: &str| read(&base, name, &old, f + 1, &[Fq::ZERO]);
    let (plain, kept, kept_q) = (p("plain"), p("kept"), q("kept q"));
    ensure(!base.contains_key(&("changed".into(), 0)), "a dealt value changes")?;
    ensure(distinct(&[&plain[..], &kept].concat()), "a dealt value repeats")?;
    let count = move |round| if round == 0 { n } else { 2 * f + 1 };
    let turned = turning(f, count, || run(&world, t, seed, out, false).0);
    for round in (3..17).chain([18, 20]) {
        padded([&base, &turned], &format!("{round} 0 0"), round, 2 * f + 1)?;
    }
    ["24 0 0", "24 0 1"].into_iter().try_for_each(|name| padded([&base, &turned], name, 0, n))?;
    // Each ciphertext of round 1 has coins of its own.
    for i in 0..n {
        let mut coins = source(&[seed, i as u8, 0, 0].repeat(16).try_into().unwrap(), FOR_KEM);
        for (k, &j) in old.iter().filter(|&&j| j as usize != i + 1).enumerate() {
            let due = encapsulate(shares[0].public.committee.key(j), &coins.bytes()).unwrap().0;
            ensure(due.map(u64::from) == base[&(format!("1 1 {k}"), i)][..], "a ciphertext has other coins")?;
        }
    }
    // Squares, cubes, the bits [r < P] and the two sums under candidates do not move.
    let each = (SIZES.signs..SIZES.signs + SIZES.masks).map(|n| moved::<Fp>(0, n, 0));
    let each = each.chain((FIRST_MASK..SIZES.kept[0]).map(|n| moved(1, n, 0)));
    let (mut unused, opened) =
        (BTreeSet::from_iter(each.map(Fp::value)), |log: &Log, n: usize| sum::<Fp>(log, &format!("{n} 0 0")));
    for n in 3..17 {
        for (j, x) in less(&opened(&base, n), &opened(&masks, n)).into_iter().enumerate() {
            let bare = n == 3 || n == 5 && j < TRITS || n == 10 || n == 11;
            ensure(
                if bare { x == Fp::ZERO } else { unused.remove(&x.value()) },
                "a value has no mask of its own",
            )?;
        }
    }
    let a = &kept[ROWS + SEEDS..FIRST_MASK];
    ensure(
        a.iter().map(|a| a.pow(3)).eq(opened(&base, 5)[..TRITS].iter().copied()),
        "an opened value is no cube",
    )?;
    let s = Vec::from_iter(a.chunks(2).map(|a| 3 * trit(a[0]) + trit(a[1])));
    let (gram, number) =
        (clear::gram(&s, &PARAMS), |bits: &[Fp]| bits.iter().rev().fold(0, |x, &a| 2 * x + bit(a) as u64));
    let held =
        through(&old[..f + 1], &Vec::from_iter(shares[..f + 1].iter().map(|x| &x.mod_p[..])), Fp::ZERO);
    let held_q =
        through(&old[..f + 1], &Vec::from_iter(shares[..f + 1].iter().map(|x| &x.mod_q[..])), Fq::ZERO);
    ensure(
        held.iter().map(|x| x.centred()).eq(s.iter().chain(&gram).copied()),
        "the key differs from the clear",
    )?;
    ensure(s[..LEN_L].iter().map(|&x| Fq::from_i64(x)).eq(held_q), "s1 mod q differs from the clear")?;
    // A share of s is the party's point of a kept mask plus the value that opened under it.
    let masks = |i: usize| base[&("kept".into(), i)][FIRST_MASK..].iter().map(|&x| Fp::reduce(x));
    let own = |i: usize| masks(i).zip(opened(&base, 6)).map(|(a, b)| a + b).take(COORDINATES);
    let masks_q =
        |i: usize| Vec::from_iter(base[&("kept q".into(), i)][..LEN_L].iter().map(|&x| Fq::reduce(x)));
    let over = |i: usize| less(&shares[i].mod_q, &masks_q(i));
    let fits = |i: usize| own(i).eq(shares[i].mod_p[..COORDINATES].iter().copied()) && over(i) == over(0);
    ensure((0..n).all(fits), "a share has another polynomial")?;
    // The key test opens its two values under the first two candidates below P.
    let (quotients, candidates) = plain[..SIZES.signs].split_at(QUOTIENT_BITS * LEN_K);
    let r = Vec::from_iter(candidates.chunks(CANDIDATE_BITS).map(number));
    ensure(r.iter().map(|&r| Fp::from_i64((r < P) as i64)).eq(opened(&base, 10)), "an opened bit is false")?;
    ensure((0..4).all(|c| (r[c] >= P) == out.contains(&c)), "the forced paths are not taken")?;
    let free = Vec::from_iter(gram.iter().map(|x| x / PARAMS.scale(0).pow(2)));
    let tested = [free[0], free[1..].iter().map(|x| x * x).sum()].map(Fp::from_i64);
    let masked = r.iter().filter(|&&r| r < P).zip(tested).map(|(&r, x)| x + Fp::reduce(r));
    ensure(masked.eq(opened(&base, 11)), "the key test opens under other masks")?;
    // s1 and the masks of the random sums open less wide masks, and these less their own masks mod q.
    let s = Vec::from_iter(s.iter().map(|&x| Fp::from_i64(x)));
    let wide = less(&[&s[..LEN_L], &kept[..ROWS]].concat(), &opened(&base, 24));
    let due = 13.2 * (n as f64 * square(WIDE_MASK) as f64).sqrt();
    let width = deviation(&Vec::from_iter(wide.iter().map(|x| x.centred() as f64)));
    ensure((width / due - 1.0).abs() < 0.1 && distinct(&wide), "the wide masks have another width")?;
    let narrowed = Vec::from_iter(wide.iter().map(|&x| narrow(x)));
    ensure(
        less(&narrowed, &kept_q[..WIDE]) == sum::<Fq>(&base, "24 0 1"),
        "a wide mask opens under another mask",
    )?;
    let seeds = p("25 0 0");
    ensure(seeds == kept[ROWS..ROWS + SEEDS], "the seed of A comes from other values")?;
    // t opens over the integers under a multiple of q for each coefficient.
    let key = &shares[0].public.key;
    let centred = |x: Fq| x.value() as i64 - if x.value() > Q / 2 { Q as i64 } else { 0 };
    let entry = |j: usize, c: usize| {
        let mut entry = Vec::from_iter((0..N).map(|i| key.matrix().entry(N * j + i, c)));
        inverse_ntt(&mut entry);
        let s = Vec::from_iter(s[N * c..N * (c + 1)].iter().map(|x| x.centred()));
        clear::product(&Vec::from_iter(entry.into_iter().map(centred)), &s)
    };
    let image = (0..LEN_K / N).flat_map(|j| {
        let row = Vec::from_iter((0..PART_1).map(|c| entry(j, c)));
        (0..N).map(move |i| row.iter().map(|x| x[i]).sum::<i64>())
    });
    let multiples = quotients.chunks(QUOTIENT_BITS).map(|bits| Fp::reduce(Q as u64 * number(bits)));
    let image = image.zip(multiples).zip(&s[LEN_L..]).map(|((a, b), &c)| Fp::from_i64(a) + b + c);
    ensure(
        *key.matrix().rho() == rho(&seeds) && image.eq(p("26 0 0")),
        "t opens under other multiples of q",
    )?;
    // Each random sum opens under a mask of its own.
    let [y, y_q] = [
        p("27 0 2").iter().map(|x| x.value()).collect(),
        q("27 0 3").iter().map(|x| x.value() as u64).collect::<Vec<_>>(),
    ];
    let nonces = Vec::from_iter((0..n).flat_map(|i| base[&("1 0 0".into(), i)].iter().map(|&x| x as u8)));
    let session = Task::keygen(&shares[0].public.committee).session(&nonces);
    for l in 0..ROWS {
        let row = weight_row(&session, &write_values(&seeds), l as u16);
        let sum = row.iter().zip(&s).fold(kept[l], |sum, (&w, &x)| sum + Fp::from_i64(w as i64 - 128) * x);
        let start = kept_q[LEN_L + l];
        let sum_q =
            row.iter().zip(&kept_q).fold(start, |sum, (&w, &x)| sum + Fq::from_i64(w as i64 - 128) * x);
        ensure(
            sum.value() == y[l] && sum_q.value() as u64 == y_q[l],
            "a random sum opens under another mask",
        )?;
    }
    ensure(p("27 0 1") == [Fp::ONE; 2], "the bits of the key test are false")
}

#[test]
fn each_value_has_one_role_from_the_deal_to_the_key() {
    assert_eq!([audit(3, 3, &[]), audit(3, 3, &[1]), audit(5, 6, &[0, 2])], [Ok(()); 3]);
    if std::env::var_os("FULL").is_some() {
        assert_eq!([audit(17, 25, &[0, 1]), audit(67, 100, &[0])], [Ok(()); 2]);
    }
}

#[test]
fn empty_places_leave_nothing_to_wipe() {
    let committee = World::unsealed(3, Seeds::Fixed("audit")).committee(3, 0, 3);
    let follower = KeyGen::follow(&committee);
    assert_eq!(size_of_val(&follower.matrix), size_of::<usize>());
}
