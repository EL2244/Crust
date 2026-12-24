//! The joint test switched off at 8 of 8: a false share of E, a claimed score, and a direction on the pad coordinate.
//! The cheaters ask for an attempt with v_H below zero, which the test passes only if their proved scores reach the
//! level, ten deviations of the sum of seven. As built each move is refused. The files variants/test-off-*.toml drop
//! the rules, and calc/security/attacks-glaze-test-off.py goes from such releases to a forgery.
use attacks_glaze::plain::World;
use attacks_glaze::report;
use attacks_glaze::test_off::*;
use glaze::session::Coin;
use glaze_proof::{Fp, Pre};
use harness::seed::Seeds;

fn world() -> World {
    World::dealt(8, Seeds::Fixed("attacks-glaze/test-off"))
}

/// A cheater whose leaves are drawn as an honest party draws them, and then changed.
fn cheater(w: &World, id: &[u8; 32], place: usize, coins: &[Coin], change: impl Fn(&mut Pre)) -> Cheater {
    let mut leaves = drawn(id, place, &w.stores[place].tested.kappa, coins);
    leaves.iter_mut().for_each(change);
    Cheater::new(&w.group, id, place, leaves)
}

/// The cheater at place 7 changes its leaves, and the others keep theirs.
fn last<'a>(
    w: &'a World,
    change: impl Fn(&[u8; 32], &mut Pre) + Sync + 'a,
) -> impl Fn(&[u8; 32], usize, &[Coin]) -> Cheater + Sync + 'a {
    move |id, place, coins| {
        cheater(w, id, place, coins, |pre| {
            if place == 7 {
                change(id, pre)
            }
        })
    }
}

/// The cheaters list the scores that their leaves prove. The last one adds what the sum lacks, which it cannot prove.
fn finish(run: &mut Run, at: &Attempt) -> Result<Shown, String> {
    let mut claims = run.truths(at);
    let lack = run.lack(at, &claims);
    claims.last_mut().unwrap().sent += lack;
    run.call_plainly(at, &claims)
}

fn line(w: &World, end: Result<Shown, String>) -> String {
    end.map_or_else(|why| why, |shown| shown.line(&w.group))
}

/// The last cheater commits to its share of E plus the middle of the window, beside h honest parties.
fn false_share(w: &World, h: usize, moved: bool) -> String {
    let d = middle(&w.group);
    let pool =
        |n| Run::ready(w, n, BLOCKS, h, last(w, |_, pre| pre.e += d), if moved { d } else { Fp::ZERO });
    line(w, search(pool).and_then(|(mut run, at)| finish(&mut run, &at)))
}

#[test]
fn a_false_share_under_moved_links() {
    let w = world();
    report(
        "false share, moved links, seven cheaters",
        &false_share(&w, 1, true),
        "refused at Pool7 (Nobody)",
    );
    report("false share, moved links, one cheater", &false_share(&w, 7, true), "refused at Pool7 (Nobody)");
}

#[test]
fn a_false_share_under_true_links() {
    let w = world();
    report(
        "false share, true links, seven cheaters",
        &false_share(&w, 1, false),
        "refused at Answer (Nobody)",
    );
    report("false share, true links, one cheater", &false_share(&w, 7, false), "refused at Answer (Nobody)");
}

/// Moves a share of E by d, and the masks of its link by what keeps the link under lambda.
fn fit(pre: &mut Pre, d: Fp, lambda: &[Fp; 4]) {
    pre.e += d;
    (0..4).for_each(|j| pre.mu[j] -= lambda[j] * d);
}

#[test]
fn a_root_sent_again() {
    let w = world();
    let (mut run, at) = search(|n| Run::ready(&w, n, BLOCKS, 1, last(&w, |_, _| ()), Fp::ZERO)).unwrap();
    let (d, l) = (middle(&w.group), lambda(&run.id, &run.toss));
    run.cheaters[6] = cheater(&w, &run.id, 7, &run.own[6], |pre| fit(pre, d, &l));
    run.first[7] = run.cheaters[6].first();
    let again = run.honest[0].pool_echo(&run.first.concat()).map_or("refused", |_| "taken");
    let end = format!("the second list is {again}; {}", line(&w, finish(&mut run, &at)));
    report("a root sent again", &end, "the second list is refused; refused at Answer (Party(7))");
}

#[test]
fn a_root_sent_again_for_known_rotations() {
    // With kappa zero the score reads the last row of the rotation alone, and two cheaters put a against it.
    let w = world();
    let (mut run, at) = search(|n| Run::ready(&w, n, BLOCKS, 1, last(&w, |_, _| ()), Fp::ZERO)).unwrap();
    for i in [5, 6] {
        let a = at.public[i].last_row().map(|x| -(x as i32 + 2).div_euclid(4));
        run.cheaters[i] = cheater(&w, &run.id, i + 1, &run.own[i], |pre| (pre.kappa, pre.a) = ([0; 128], a));
        run.first[i + 1] = run.cheaters[i].first();
    }
    let again = run.honest[0].pool_echo(&run.first.concat()).map_or("refused", |_| "taken");
    let scores = deviations(&w, &run.truths(&at)[5..]);
    let end = format!("the second list is {again}; {scores} deviations; {}", line(&w, finish(&mut run, &at)));
    let expected = "the second list is refused; 16.8, 16.4 deviations; refused at Answer (Party(6))";
    report("roots for known rotations", &end, expected);
}

/// The score of a claim, in deviations of an honest score from its mean.
fn deviation(w: &World, c: &Claim) -> f64 {
    let half = nats(w.group.derived().half_b2_units);
    (nats((c.sent - c.from.0.e).centered()) + half) / (2.0 * half).sqrt()
}

fn deviations(w: &World, claims: &[Claim]) -> String {
    claims.iter().map(|c| format!("{:.1}", deviation(w, c))).collect::<Vec<_>>().join(", ")
}

#[test]
fn a_link_challenge_known_first() {
    let w = world();
    let d = middle(&w.group);
    let pool = |n| Run::ready(&w, n, BLOCKS, 1, last(&w, |id, pre| fit(pre, d, &early(id))), Fp::ZERO);
    let end = search(pool).and_then(|(mut run, at)| finish(&mut run, &at));
    report("masks fitted to a hash of the pool id", &line(&w, end), "refused at Answer (Nobody)");
}

#[test]
fn a_claimed_score() {
    let w = world();
    let (mut run, at) = search(|n| Run::ready(&w, n, BLOCKS, 1, last(&w, |_, _| ()), Fp::ZERO)).unwrap();
    let lack = nats(run.lack(&at, &run.truths(&at)).centered());
    let end = format!("{lack:.2} nat claimed; {}", line(&w, finish(&mut run, &at)));
    report("a claimed score", &end, "4.21 nat claimed; refused at Answer (Party(7))");
}

#[test]
fn a_direction_on_the_pad_coordinate() {
    // With kappa zero, k is B times the last unit vector. An entry of a has four digits, so it ends at 3,280 of 4,096.
    let w = world();
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        cheater(&w, id, place, coins, |pre| {
            if place >= 5 {
                (pre.kappa, pre.a) = ([0; 128], [0; 257]);
                pre.a[256] = -3280;
            }
        })
    };
    let (mut run, at) = search(|n| Run::ready(&w, n, BLOCKS, 1, list, Fp::ZERO)).unwrap();
    let scores = deviations(&w, &run.truths(&at)[4..]);
    let end = format!("they prove {scores} deviations; {}", line(&w, finish(&mut run, &at)));
    report(
        "three directions on the pad",
        &end,
        "they prove 1.4, -2.0, 0.8 deviations; refused at Answer (Party(7))",
    );
}

#[test]
fn a_direction_on_the_pad_and_one_root() {
    // The last cheater puts kappa on one pair of roots, and the length that a has left in their plane. If c is long
    // at this root and in phase, the score reads all of a. Two more stand on the pad, so that the sum passes.
    let w = world();
    let cos = |t: usize, size: f64| (size * (std::f64::consts::PI * t as f64 / 256.0).cos()) as i32;
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        cheater(&w, id, place, coins, |pre| {
            if place >= 5 {
                pre.kappa = std::array::from_fn(|t| if place == 7 { cos(t, 280.0) } else { 0 });
                pre.a = std::array::from_fn(|t| if place == 7 { cos(t, -217.0) } else { 0 });
                pre.a[256] = -3280;
            }
        })
    };
    let pool = |&n: &u64| {
        let (mut run, mut scores, mut end) = (Run::ready(&w, n, 2, 1, list, Fp::ZERO).unwrap(), vec![], None);
        for b in 0..2 {
            let (mut block, seen) = run.scored(b);
            let mut best = None;
            for k in 0..12 {
                let at = run.attempt(block, k, seen[k]).unwrap();
                let claims = run.truths(&at);
                scores.push(deviation(&w, &claims[6]));
                if deviation(&w, &claims[6]) >= 16.0 && run.lack(&at, &claims) == Fp::ZERO {
                    best = Some(k);
                }
                block = at.block;
            }
            if let Some(at) = best.and_then(|k| run.attempt(block, k, seen[k])) {
                let score = deviation(&w, &run.truths(&at)[6]);
                end = Some(format!(
                    "{score:.1} is {}",
                    finish(&mut run, &at).map_or("refused", |_| "accepted")
                ));
            }
        }
        (scores, end)
    };
    let (scores, ends): (Vec<_>, Vec<_>) = apart(&[0, 1, 2, 3, 4, 5, 6, 7], pool).into_iter().unzip();
    let (scores, end) =
        (scores.concat(), ends.into_iter().flatten().next().unwrap_or("none is called".into()));
    let (high, mean) = (scores.iter().filter(|&&x| x >= 16.0).count(), scores.iter().sum::<f64>() / 192.0);
    let end = format!("{high} of 192 attempts prove 16 deviations or more, the mean is {mean:.1}, and {end}");
    let expected = "0 of 192 attempts prove 16 deviations or more, the mean is 0.0, and none is called";
    report("kappa on one root", &end, expected);
}

#[test]
#[ignore = "half a minute on eight cores"]
fn releases_lean_toward_the_share() {
    // The judge measures the mean of z along c x, in units of c x. The test puts it at 0.
    let w = world();
    let d = middle(&w.group);
    let lean = |all: Vec<Shown>| {
        let (top, low) = all.iter().map(|s| s.lean(&w, 1)).fold((0.0, 0.0), |a, x| (a.0 + x.0, a.1 + x.1));
        assert!(all.iter().all(|s| s.bare()));
        match all.len() {
            0 => "0 releases".into(),
            n => format!("{n} releases lean {:.1} with a standard error of {:.1}", top / low, low.powf(-0.5)),
        }
    };
    let pools: Vec<u64> = (0..8).collect();
    let calls = apart(&pools, |&n| {
        let mut run = Run::ready(&w, n, 10, 1, last(&w, |_, pre| pre.e += d), Fp::ZERO).unwrap();
        (0..10).filter_map(|b| run.low(b).map(|at| finish(&mut run, &at))).collect::<Vec<_>>()
    });
    let count = calls.iter().flatten().count();
    let end = format!("{count} calls, {}", lean(calls.into_iter().flatten().flatten().collect()));
    report("a false share in 80 blocks", &end, "30 calls, 0 releases");
    // With true shares the coordinator names the attempt of least v_H among those that pass.
    let true_shares = apart(&pools, |&n| {
        let mut run = Run::ready(&w, 8 + n, 5, 1, last(&w, |_, _| ()), Fp::ZERO).unwrap();
        let mut out = Vec::new();
        for b in 0..5 {
            let (mut block, seen) = run.scored(b);
            let mut order: Vec<usize> = (0..seen.len()).filter(|&k| nats(seen[k]) > 1.4).collect();
            order.sort_by_key(|&k| seen[k]);
            for k in order {
                let at = run.attempt(block, k, seen[k]).unwrap();
                let claims = run.truths(&at);
                if run.lack(&at, &claims) == Fp::ZERO {
                    out.push(run.call_plainly(&at, &claims).unwrap());
                    break;
                }
                block = at.block;
            }
        }
        out
    });
    report(
        "true shares in 40 blocks",
        &lean(true_shares.into_iter().flatten().collect()),
        "21 releases lean -2.1 with a standard error of 3.1",
    );
}
