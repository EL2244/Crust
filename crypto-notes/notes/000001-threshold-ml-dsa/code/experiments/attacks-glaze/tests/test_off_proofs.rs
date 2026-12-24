//! Rules of the argument, at 8 of 8 beside seven cheaters. As built each false proof is refused, and the files
//! variants/test-off-*.toml drop the rules. Three of the moves prove scores of nats and switch the test off. A free
//! shell and a second mask add tenths of a nat, so these plays show only that the false proofs pass.
//! calc/security/attacks-glaze-test-off.py computes what they do to the chance of a release at v_H below zero.
use attacks_glaze::plain::World;
use attacks_glaze::report;
use attacks_glaze::test_off::*;
use attacks_glaze::test_off_provers::*;
use glaze::params::{CUT, P};
use glaze::session::Coin;
use glaze::tables::{HIGH, LOW};
use glaze_proof::params::log2_binom;
use glaze_proof::proof::{Setup, any};
use glaze_proof::relation::{FB, SLACK, half};
use glaze_proof::{Fp, Params, Pre};
use harness::seed::Seeds;
use std::sync::Arc;

fn world() -> World {
    World::dealt(8, Seeds::Fixed("attacks-glaze/test-off-proofs"))
}

fn pool(w: &World, number: u64) -> Result<Run<'_>, String> {
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        Cheater::new(&w.group, id, place, drawn(id, place, &w.stores[place].tested.kappa, coins))
    };
    Run::ready(w, number, BLOCKS, 1, list, Fp::ZERO)
}

/// The score of a claim in nats.
fn score(c: &Claim) -> f64 {
    nats((c.sent - c.from.0.e).centered())
}

/// The last cheater proves its claim with these entries set anew, and the others prove true scores.
fn call(run: &mut Run, at: &Attempt, claims: &[Claim], edits: Edits) -> String {
    let (g, seeds): (_, Vec<_>) = (&run.w.group, run.cheaters.iter().map(|c| c.seed).collect());
    let end = run.call(at, claims, |i, st| {
        argue(g, st, &claims[i], &seeds[i], if i == 6 { edits.clone() } else { vec![] })
    });
    format!("{:.2} nat listed; {}", score(&claims[6]), end.map_or_else(|why| why, |shown| shown.line(g)))
}

#[test]
fn a_false_f_under_known_combinations() {
    let w = world();
    let (mut run, at) = search(|n| pool(&w, n)).unwrap();
    let (g, mut claims, seeds): (_, _, Vec<_>) =
        (&w.group, run.truths(&at), run.cheaters.iter().map(|c| c.seed).collect());
    let lack = run.lack(&at, &claims);
    claims[6].sent += lack;
    let end = run.call(&at, &claims, |i, st| match i {
        6 => false_f(g, st, &claims[i], &seeds[i]),
        _ => argue(g, st, &claims[i], &seeds[i], vec![]),
    });
    let end =
        format!("{:.2} nat listed; {}", score(&claims[6]), end.map_or_else(|why| why, |shown| shown.line(g)));
    report("a false f", &end, "4.13 nat listed; refused at Answer (Party(7))");
}

#[test]
fn a_cut_that_wraps() {
    // The cut holds modulo P for the inner product plus a multiple of P, with n1 in nine digits.
    let w = world();
    let (mut run, at) = search(|n| pool(&w, n)).unwrap();
    let (d, l, mut claims) = (&w.group.derived(), Setup::new(w.group.proof()).layout, run.truths(&at));
    let (pre, radius, _) = claims[6].from.clone();
    let product = at.public[6].product(&w.group, &pre);
    let (turns, n1) = (-6..=6)
        .map(|j| (j, (product + j * P as i64 + CUT / 2).div_euclid(CUT)))
        .find(|&(_, n1)| {
            claims[6].sent = pre.e - Fp::from_i64(d.half_b2_units + d.m0 * radius as i64 * n1);
            n1.abs() <= half(9) && run.lack(&at, &claims) == Fp::ZERO
        })
        .unwrap();
    let mut edits = digits(&l, l.plan().n1, l.plan().n0 - l.plan().n1, n1);
    edits.extend(digits(&l, l.plan().n0, 6, product + turns * P as i64 - CUT * n1));
    edits.push((l.at(FB, 257), Fp::from_i64(n1)));
    let end = format!("by {turns} P, {}", call(&mut run, &at, &claims, edits));
    report("a wrap", &end, "by 4 P, 3.69 nat listed; refused at Answer (Party(7))");
}

#[test]
fn a_cut_with_any_top_part() {
    // Each n0 in range gives one n1 modulo P, and some of them put the slack of the listed score in range.
    let w = world();
    let (mut run, at) = search(|n| pool(&w, n)).unwrap();
    let (d, l, mut claims) = (&w.group.derived(), Setup::new(w.group.proof()).layout, run.truths(&at));
    let lack = run.lack(&at, &claims);
    claims[6].sent += lack;
    let (pre, radius, _) = claims[6].from.clone();
    let (product, inverse) = (at.public[6].product(&w.group, &pre), Fp::from_i64(CUT).inverse());
    let top = |n0: i64| Fp::from_i64(product - n0) * inverse;
    let slack = |n0: i64| {
        let proved = -Fp::from_i64(d.half_b2_units) - Fp::from_i64(d.m0 * radius as i64) * top(n0);
        (claims[6].sent - pre.e - proved).centered()
    };
    let fit: Vec<i64> = (-half(6)..=half(6)).filter(|&n0| slack(n0).abs() <= half(10)).collect();
    let mut edits = digits(&l, l.plan().n0, 6, fit[0]);
    edits.extend(digits(&l, l.plan().slack, 10, slack(fit[0])));
    edits.push((l.at(FB, 257), top(fit[0])));
    let end = format!("{} values of n0 fit, {}", fit.len(), call(&mut run, &at, &claims, edits));
    report("any n1", &end, "113 values of n0 fit, 4.13 nat listed; refused at Answer (Party(7))");
}

/// The first attempt at which the choices after the toss put the sum in the window, while each fixed list of claims
/// stays under the level with all its slack. It gives the sums in nats.
#[allow(clippy::type_complexity)]
fn gained<'a, C>(
    pool: impl Fn(u64) -> Run<'a>,
    choose: impl Fn(&Run, &Attempt) -> (Vec<Vec<Claim>>, Vec<Claim>, C),
) -> (Run<'a>, Attempt, Vec<Claim>, C, String) {
    for number in 0..16 {
        let mut run = pool(number);
        for b in 0..BLOCKS {
            let (mut block, seen) = run.scored(b);
            for k in (0..seen.len()).filter(|&k| (1.2..2.8).contains(&nats(seen[k]))) {
                let at = run.attempt(block, k, seen[k]).unwrap();
                let (fixed, chosen, more) = choose(&run, &at);
                let sum = |c: &[Claim]| run.listed(&at, c).iter().fold(Fp::ZERO, |v, s| v + *s).centered();
                let under = fixed.iter().all(|c| sum(c) + 7 * SLACK < run.w.group.derived().level);
                if under && run.lack(&at, &chosen) == Fp::ZERO {
                    let sums: Vec<String> = fixed.iter().map(|c| format!("{:.2}", nats(sum(c)))).collect();
                    let text = format!(
                        "the sum is {} as fixed and {:.2} by choice",
                        sums.join(" or "),
                        nats(sum(&chosen))
                    );
                    return (run, at, chosen, more, text);
                }
                block = at.block;
            }
        }
    }
    panic!("no such attempt")
}

#[test]
fn a_shell_picked_after_the_toss() {
    // Each cheater names the top end of the last shell or the low end of the first, whatever its leaf holds.
    let w = world();
    let free = |run: &Run, at: &Attempt| {
        let any = |(c, public): (&Claim, &Public)| {
            let (mut pre, up) = (c.from.0.clone(), public.product(&w.group, &c.from.0) < 0);
            let back = |to: u8, shift: u8| (to + 32 - shift) % 32;
            pre.index = back(if up { 31 } else { 0 }, public.shifts[0]);
            pre.index_top = back(31, public.shifts[1]);
            let radius = if up { HIGH[62] } else { LOW[0] };
            let sent = pre.e + Fp::from_i64(public.proved(&w.group, &pre, radius));
            Claim { sent, from: (pre, radius, sent) }
        };
        let forced = run.truths(at);
        let chosen = forced.iter().zip(&at.public).map(any).collect();
        (vec![forced], chosen, ())
    };
    let (mut run, at, claims, (), sums) = gained(|n| pool(&w, n).unwrap(), free);
    let end = run.call_plainly(&at, &claims).map_or_else(|why| why, |shown| shown.line(&w.group));
    let expected = "the sum is 2.37 as fixed and 2.60 by choice; refused at Answer (Party(1))";
    report("free radii", &format!("{sums}; {end}"), expected);
}

/// A key whose group opens fewer positions and asks less work, so that the search for a nonce ends.
fn weak(queries: usize, grind: u32) -> World {
    let mut w = world();
    *Arc::get_mut(&mut w.group).unwrap().parts().proof = Params { queries, grind, ..Params::level192() };
    w
}

/// A signer refuses these parameters, so the play runs in variants/test-off-bare-root.toml, where both runs take them.
#[test]
fn two_masks_in_one_tree() {
    let w = weak(10, 4);
    let (g, all) = (&w.group, BLOCKS * w.group.per_block());
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        let mut leaves = drawn(id, place, &w.stores[place].tested.kappa, coins);
        let a = leaves[0].a;
        leaves.iter_mut().for_each(|pre| pre.a = a);
        let blocks =
            (0..BLOCKS).map(|b| Split::new(g.proof(), &context(id, place, b), &leaves[0]).digest).collect();
        let opened = (0..all).map(|n| leaves[n].entries().unwrap().to_vec()).collect();
        Cheater::on_blocks(g, id, place, leaves, blocks, opened)
    };
    let better = |run: &Run, at: &Attempt| {
        let claim = |pre: Pre, public: &Public| {
            let (radius, score) = public.best(g, &pre);
            let sent = pre.e + Fp::from_i64(score);
            Claim { sent, from: (pre, radius, sent) }
        };
        let first = run.truths(at);
        let second: Vec<Claim> =
            first.iter().zip(&at.public).map(|(c, p)| claim(flipped(&c.from.0), p)).collect();
        let halves: Vec<usize> =
            first.iter().zip(&second).map(|(x, y)| (score(y) > score(x)) as usize).collect();
        let chosen = (0..7).map(|i| [&first[i], &second[i]][halves[i]].clone()).collect();
        (vec![first, second], chosen, halves)
    };
    let play = "two masks, 10 positions, 4 bits of work";
    if let Err(why) = Run::ready(&w, 0, BLOCKS, 1, list, Fp::ZERO) {
        return report(play, &why, "refused at Pool1 (Nobody)");
    }
    let (mut run, at, claims, halves, sums) =
        gained(|n| Run::ready(&w, n, BLOCKS, 1, list, Fp::ZERO).unwrap(), better);
    let firsts: Vec<Pre> = run.cheaters.iter().map(|c| c.leaves[0].clone()).collect();
    let end = run.call(&at, &claims, |i, st| {
        let split = Split::new(g.proof(), st.block_context, &firsts[i]);
        split.prove(st, halves[i], &claims[i].from.0, claims[i].from.1).0
    });
    let end = format!("masks {halves:?}; {sums}; {}", end.map_or_else(|why| why, |shown| shown.line(g)));
    report(play, &end, "refused at Pool1 (Nobody)");
}

#[test]
fn two_masks_take_two_to_the_positions_and_the_work() {
    let full = Params::level192();
    let n = 1 << full.log_n;
    let rule = |q: usize, grind: u32| grind as f64 + log2_binom(n, q as u64) - log2_binom(n / 2, q as u64);
    for (queries, grind, expected) in
        [(6, 4, "10.0 tries, 2^10.0"), (10, 4, "14.2 tries, 2^14.0"), (10, 8, "18.2 tries, 2^18.0")]
    {
        let w = weak(queries, grind);
        let (g, id, toss) = (&w.group, [1; 32], [2; 64]);
        let pre = drawn(&id, 7, &w.stores[7].tested.kappa, &made_up(&id, 7, Fp::ONE, 1)).remove(0);
        let challenge = |i: u8| glaze::fips::challenge(g.row().format, &[i; 64], &[[0; 256]; 6]).1;
        let c = (0..).map(challenge).find(|c| glaze::steer::admissible(g.row().format, c)).unwrap();
        let public = Public::new(g, &id, &toss, 7, 0, 0, &c);
        let (split, opened) = (Split::new(g.proof(), &context(&id, 7, 0), &pre), pre.entries().unwrap());
        let links = std::array::from_fn(|j| pre.mu[j] + lambda(&id, &toss)[j] * pre.e);
        let runs = apart(&[0u8, 1, 2, 3, 4, 5, 6, 7], |&thread| {
            let one = |i: u8| {
                let (h, content) = (i as usize % 2, [thread, i]);
                let pre = [pre.clone(), flipped(&pre)][h].clone();
                let (radius, score) = public.best(g, &pre);
                let st =
                    public.statement(g, &content, pre.e + Fp::from_i64(score), links, &split.digest, &opened);
                let (proof, tries) = split.prove(&st, h, &pre, radius);
                (h, any::verify(g.proof(), &st, &proof).is_ok(), tries)
            };
            (0..8).map(one).collect::<Vec<_>>()
        });
        let passed = |h: usize| runs.iter().flatten().filter(|r| r.0 == h && r.1).count();
        let mean = (runs.iter().flatten().map(|r| r.2).sum::<u64>() as f64 / 64.0).log2();
        let tries = format!("2^{mean:.1} tries, 2^{:.1} by the rule", rule(queries, grind));
        let end = format!("{tries}; of 32 proofs on each mask {} and {} pass", passed(0), passed(1));
        let expected = format!("2^{expected} by the rule; of 32 proofs on each mask 32 and 0 pass");
        report(&format!("{queries} positions, {grind} bits of work"), &end, &expected);
    }
    let end = format!("2^{:.1} tries by the rule", rule(full.queries, full.grind));
    report(
        &format!("{} positions, {} bits of work", full.queries, full.grind),
        &end,
        "2^39.1 tries by the rule",
    );
}
