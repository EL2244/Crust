//! Plays on the tag test of helped Moulin's resharing. The first T parties of the old committee give, and all are honest.
#[path = "../../../../moulin/helped/support/run.rs"]
mod run;

mod driver;
mod keys;
mod shift;
mod stored;

use attacks_moulin_helped::linear::System;
use attacks_moulin_helped::{forges, report};
use driver::{Move, add, entry, through};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_majority::committee::{Committee, Share, Shared};
use moulin_majority::extension::Ext;
use moulin_majority::suite::{D, DQ};
use run::World;
use stored::{Form, block, key, powers, read, sizes, tag, truth, weighed};

/// A key at 2 of 3 on the first three machines, and further machines.
fn keyed(sealed: bool, more: usize) -> (World, Shared) {
    let mut w = World::new(3 + more, Seeds::Fixed("tags"));
    w.sealed = sealed;
    let on = w.keygen(&mut Meter::new(3 + more), &w.committee(2, 1, 0, 3), 0).ok().unwrap();
    (w, on)
}

/// For judges alone.
fn old_shares(w: &World) -> Vec<&Share> {
    w.nodes[..3].iter().map(|node| node.share.as_ref().unwrap()).collect()
}

fn layer(sealed: bool) -> &'static str {
    if sealed { "layer on" } else { "layer off" }
}

fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}

/// The equations of one run in both fields, as the judge counts them.
fn one_run(name: &str, [n, cheaters]: [usize; 2], play: fn(&mut Move) -> Both, none: [usize; 2]) {
    for sealed in [false, true] {
        let (w, on) = keyed(sealed, n);
        let (p, q) = play(&mut Move::start(&w, &on, &w.committee(2, 1, 3, n), 3, cheaters, 0));
        let (p, q) = (p.met(&truth(&old_shares(&w))), q.met(&truth(&old_shares(&w))));
        let line =
            |p: &str, q: &str| format!("{name}, {}: true equations {p} mod P, {q} mod q", layer(sealed));
        report(&line(&p, &q), &line(&format!("0 of {}", none[0]), &format!("0 of {}", none[1])));
    }
}

/// Failed runs under the layer, until the equations mod q are solved for s1 or contradict each other.
fn to_the_key(
    name: &str,
    [t, f, n, cheaters]: [usize; 4],
    play: impl Fn(&World, &mut Move) -> Form<Fq, DQ>,
) -> String {
    let (w, on) = keyed(true, n);
    let (to, [all, part]): (Committee, _) = (w.committee(t, f, 3, n), sizes::<DQ>());
    let mut system = System::new(all);
    for runs in 1..200 {
        let mut run = Move::start(&w, &on, &to, 3, cheaters, runs);
        system.add(play(&w, &mut run).rows());
        assert!(run.stored.is_empty());
        if let Some(s1) = system.solve_from(all - part) {
            return format!(
                "{name}: the equations are solved after {runs} runs, forgery {}",
                yes(forges(&on, &s1))
            );
        } else if !system.consistent() {
            return format!("{name}: the equations contradict each other");
        }
    }
    format!("{name}: the equations stay open")
}

type Both = (Form<Fp, D>, Form<Fq, DQ>);

/// The coordinator alone adds 1 to the first sum of the triples, and withholds the reply to the last list. It then knows
/// a2, b2 and m2. The masks, a1, b1 and m1 are linear in the stored values. It takes all coefficients of the blind but
/// the first for 0.
fn spoil(run: &mut Move) -> Both {
    let last = run.until(8, |reply| {
        add(reply, 1, &[(0, Fp::ONE)]);
        add(reply, 1, &[(0, Fq::ONE)]);
    });
    run.withhold(last.unwrap());
    (behind_the_blind(run), behind_the_blind(run))
}

fn behind_the_blind<F: Scalar, const N: usize>(run: &Move) -> Form<F, N> {
    let at = |round, e| run.opened::<F, N>(round, &[1, 2], e);
    let (r, o1, o2, (d, [s1, s2]), all) = (at(5, 0), at(6, 0), at(6, 1), run.sums::<F, N>(), sizes::<N>()[0]);
    let (w, a2, b2) = (powers(r, all + 6 * N), at(8, 0), Ext::ONE - at(7, 0));
    let of = |e: usize, x: Ext<F, N>| (0..N).fold(Ext::ZERO, |sum, c| sum + w[all + N * e + c].scale(x.0[c]));
    let known = [Ext::ZERO - o1, Ext::ZERO - o2, o1 * o2 - (s1 - Ext::ONE), a2, b2, a2 * b2 - s2];
    let mut form = Form::new((0..6).fold(at(6, 2), |sum, e| sum - of(e, known[e])));
    for k in 0..all {
        (form.factors[k], form.value) = (w[k], form.value + w[k].scale(d[k]));
    }
    form.on(key(), |x| of(0, x) - of(2, o2 * x));
    form.on_sum(r, block, |x| of(1, x) - of(2, o1 * x));
    form.on_sum(r, tag, |x| of(2, x));
    Form { from: 1, ..form }
}

#[test]
fn blind_one_run() {
    one_run("a spoiled run", [3, 0], spoil, [7, 15]);
}

#[test]
#[ignore = "half a minute"]
fn blind_to_the_key() {
    let name = "spoiled runs, by the coordinator alone";
    let outcome = to_the_key(name, [2, 1, 3, 0], |_, run| spoil(run).1);
    report(&outcome, &format!("{name}: the equations contradict each other"));
}

/// How far the entry of new party 1 lies off the line through the entry of party 2 and the true point of cheater 3.
fn off<F: Scalar, const N: usize>(run: &Move, round: usize, e: usize, third: Ext<F, N>) -> Ext<F, N> {
    run.listed(round, 1, e) - through(&[(2, run.listed(round, 2, e)), (3, third)], 1)
}

/// The cheater's points of the stored values, and of element e of the test.
fn own<F: Scalar, const N: usize>(run: &Move) -> (Vec<F>, impl Fn(usize) -> Ext<F, N>) {
    let (dealt, d) = (run.cheaters[0].dealt::<F>(), run.sums::<F, N>().0);
    let held = Vec::from_iter(d.iter().zip(&dealt).map(|(&d, &mask)| d + mask));
    (held, move |e| Ext::at(&dealt[d.len()..], e))
}

/// The factor by which a sum moves if its powers start at r^0.
fn slip<F: Scalar, const N: usize>(r: Ext<F, N>) -> Ext<F, N> {
    r.inv() - Ext::ONE
}

/// The equation that a weighed sum has this value.
fn sum_is<F: Scalar, const N: usize>(
    r: Ext<F, N>,
    of: fn(usize) -> [usize; N],
    value: Ext<F, N>,
) -> Form<F, N> {
    let mut form = Form::new(value);
    form.on_sum(r, of, |x| x);
    form
}

/// The weighed sum of the blocks, from the list of step 3, if party 1 starts its powers at r^0.
fn blocks<F: Scalar, const N: usize>(run: &Move) -> Ext<F, N> {
    let (r, held) = (run.opened(5, &[2, 3], 0), own::<F, N>(run).0);
    let first = off(run, 6, 1, run.listed(6, 3, 1)) * slip(r).inv();
    through(&[(1, first), (3, weighed(r, &held, block))], 0)
}

fn beside_a_cheater(run: &mut Move) -> Both {
    let list = run.until(6, |_| ()).unwrap();
    run.withhold(list);
    (
        sum_is(run.opened(5, &[2, 3], 0), block, blocks(run)),
        sum_is(run.opened(5, &[2, 3], 0), block, blocks(run)),
    )
}

/// The weighed sum of the blocks with no cheater, if parties 1 and 4 start their powers at r^0.
fn two_groups(run: &mut Move) -> Both {
    fn form<F: Scalar, const N: usize>(run: &Move) -> Form<F, N> {
        let r = run.opened(5, &[2, 3], 0);
        sum_is(r, block, (run.opened(6, &[1, 4], 1) - run.opened(6, &[2, 3], 1)) * slip(r).inv())
    }
    let list = run.until(6, |_| ()).unwrap();
    run.withhold(list);
    (form(run), form(run))
}

/// The weighed sum of the tags, from the list of step 4, if party 1 starts its powers at r^0. Parties 1 and 2 fix the
/// values that step 3 opened.
fn tags<F: Scalar, const N: usize>(run: &Move) -> Ext<F, N> {
    let (r, o1, o2) = (run.opened(5, &[2, 3], 0), run.opened(6, &[1, 2], 0), run.opened(6, &[1, 2], 1));
    let ((held, test), s1) = (own::<F, N>(run), run.sums::<F, N>().1[0]);
    let third = o1 * (o2 + test(1)) + o2 * test(0) + test(2) + s1 - weighed(r, &held, tag) - test(4);
    let first = Ext::ZERO - off(run, 7, 0, third) * slip(r).inv();
    through(&[(1, first), (3, weighed(r, &held, tag))], 0)
}

/// The cheater puts its points of step 3 on the lines of the honest parties, so that the list fits and step 4 follows.
fn past_the_fit(run: &mut Move) -> [(Ext<Fp, D>, Ext<Fq, DQ>); 2] {
    let mut list = run.until(6, |_| ()).unwrap();
    let true_list = list.messages.clone();
    fn line<F: Scalar, const N: usize>(list: &[Option<Vec<u8>>], e: usize) -> Ext<F, N> {
        through(&[1, 2].map(|i| (i, driver::element(list[i as usize + 1].as_ref().unwrap(), e))), 3)
    }
    let points = entry(&[0, 1, 2].map(|e| (line(&true_list, e), line(&true_list, e))));
    run.put(&mut list, 0, points);
    run.answer(list, |_| ()).unwrap();
    // The adversary keeps the true points that the cheater did not send.
    run.rounds[5].inner = true_list;
    let next = run.open().unwrap();
    run.withhold(next);
    [(blocks(run), blocks(run)), (tags(run), tags(run))]
}

/// Whether these are the true MAC keys.
fn true_keys(w: &World, (p, q): (Ext<Fp, D>, Ext<Fq, DQ>)) -> String {
    let (x, y) = (read(&truth(&old_shares(w)), key()), read(&truth(&old_shares(w)), key()));
    format!("MAC key mod P {}, mod q {}", yes(p == x), yes(q == y))
}

#[test]
fn weights_one_run() {
    one_run("blocks at party 1, beside a cheater", [3, 1], beside_a_cheater, [D, DQ]);
    one_run("blocks at parties 1 and 4 against 2 and 3, no cheater", [4, 0], two_groups, [D, DQ]);
    for sealed in [false, true] {
        let (w, on) = keyed(sealed, 3);
        let [x, y] = past_the_fit(&mut Move::start(&w, &on, &w.committee(2, 1, 3, 3), 3, 1, 0));
        let line = |keys: &str| format!("the cheater makes the list fit, {}: {keys}", layer(sealed));
        report(
            &line(&true_keys(&w, (y.0 * x.0.inv(), y.1 * x.1.inv()))),
            &line("MAC key mod P no, mod q no"),
        );
    }
}

#[test]
#[ignore = "ten seconds"]
fn weights_to_the_key() {
    let name = "failed runs, blocks at party 1, beside a cheater";
    let outcome = to_the_key(name, [2, 1, 3, 1], |_, run| beside_a_cheater(run).1);
    report(&outcome, &format!("{name}: the equations are solved after 81 runs, forgery no"));
}

#[test]
fn other_weights_on_tags() {
    let play = |run: &mut Move| {
        let list = run.until(7, |_| ()).unwrap();
        run.withhold(list);
        (sum_is(run.opened(5, &[2, 3], 0), tag, tags(run)), sum_is(run.opened(5, &[2, 3], 0), tag, tags(run)))
    };
    one_run("tags at party 1, beside a cheater", [3, 1], play, [D, DQ]);
}

/// A sum of masks, if party 1 lists the mask of x_0 before those of the key in the test of fit.
#[test]
fn other_order_of_masks() {
    fn form<F: Scalar, const N: usize>(run: &Move) -> Form<F, N> {
        let (r, n, d) = (run.opened::<F, N>(5, &[2, 3], 0), sizes::<N>()[1], run.sums::<F, N>().0);
        let (w, masks) = (powers(r, n + N), run.cheaters[0].dealt::<F>());
        let moved = Vec::from_iter((0..n + N).map(|k| w[(k + N) % (n + N)] - w[k]));
        let sum = |x: &[F]| moved.iter().zip(x).fold(Ext::ZERO, |sum, (w, &x)| sum + w.scale(x));
        let first = off(run, 6, 2, run.listed(6, 3, 2));
        let mut form = Form::new(through(&[(1, first), (3, sum(&masks))], 0) + sum(&d));
        form.factors[..n + N].copy_from_slice(&moved);
        form
    }
    let play = |run: &mut Move| {
        let list = run.until(6, |_| ()).unwrap();
        run.withhold(list);
        (form(run), form(run))
    };
    one_run("masks at party 1, beside a cheater", [3, 1], play, [D, DQ]);
}

/// The new parties are copied after the reply to round 3. The copies hear a sum whose first value is 1 more, so step 4
/// moves by r^2 times the MAC key. The old parties are good, and their messages can only be replayed.
#[test]
fn copies_beside_good_old_parties() {
    for sealed in [false, true] {
        let (w, on) = keyed(sealed, 3);
        let to = w.committee(2, 1, 3, 3);
        let mut first = Move::start(&w, &on, &to, 3, 0, 0);
        let last = first.until(9, |_| ()).unwrap();
        first.answer(last, |_| ()).unwrap();
        assert_eq!(first.confirmed, 3);
        let mut second = Move::start(&w, &on, &to, 3, 0, 0).beside(&first);
        let list = second.until(7, |reply| {
            add(reply, 0, &[(0, Fp::ONE)]);
            add(reply, 0, &[(0, Fq::ONE)]);
        });
        fn gap<F: Scalar, const N: usize>(a: &Move, b: &Move) -> Ext<F, N> {
            let r = a.opened::<F, N>(5, &[1, 2], 0);
            (b.opened(7, &[1, 2], 0) - a.opened(7, &[1, 2], 0)) * (r * r).inv()
        }
        assert!(list.is_some() || (second.rounds.len() == 4 && second.all_sent() && second.open().is_none()));
        let keys = list.map_or("the messages of the copies stay shut".into(), |list| {
            second.withhold(list);
            true_keys(&w, (gap(&first, &second), gap(&first, &second)))
        });
        let line = |keys: &str| format!("copies of the new parties, {}: {keys}", layer(sealed));
        let due =
            if sealed { "the messages of the copies stay shut" } else { "MAC key mod P yes, mod q yes" };
        report(&line(&keys), &line(due));
    }
}
