//! Keys and batches, put together from all shares and held against the signing layer in the clear.
#![allow(clippy::result_large_err)]
mod common;
use common::*;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::dist::{ALPHA, CELL_LOG, CELLS, COORDINATES};
use moulin_core::field::{Fp, Fq, P, Q};
use moulin_core::fips::LEN_L;
use moulin_core::gauss::widths::square;
use moulin_core::{clear, ntt, statistic};
use moulin_majority::Abort;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::coordinator::Failure;
use moulin_majority::sign::{self, Attempt};
use moulin_majority::suite::PARAMS;

fn centred(x: Fq) -> i64 {
    x.value() as i64 - if x.value() > Q / 2 { Q as i64 } else { 0 }
}

/// The key of the n machines from first on, after the tests of all that their shares hold.
fn key(world: &run::World, on: &Shared, first: usize) -> Vec<i64> {
    let (n, f) = (on.committee.n(), on.committee.f());
    let (shares, indices) = (
        Vec::from_iter(world.nodes[first..first + n].iter().flat_map(|x| &x.share)),
        Vec::from_iter(1..=n as u8),
    );
    let p = opened(&indices, f, &Vec::from_iter(shares.iter().map(|s| &s.mod_p[..])));
    let q = opened(&indices, f, &Vec::from_iter(shares.iter().map(|s| &s.mod_q[..])));
    let s = Vec::from_iter(p[..COORDINATES].iter().map(|x| x.centred()));
    assert!(p[COORDINATES..].iter().map(|x| x.centred()).eq(clear::gram(&s, &PARAMS)), "the autocorrelation");
    assert!(q.iter().map(|&x| centred(x)).eq(s[..LEN_L].iter().copied()), "s1 mod q");
    let t = sign::image(&on.key, &Vec::from_iter(s.iter().map(|&x| Fq::from_i64(x))));
    assert!(t[..] == *on.key.t(), "t = A s1 + s2");
    s
}

/// The chi-square statistic of these values against the uniform distribution on [-4, 4], with 8 degrees of freedom.
fn chi_square(values: &[i64]) -> f64 {
    let due = values.len() as f64 / 9.0;
    (-4..=4).map(|v| (values.iter().filter(|&&x| x == v).count() as f64 - due).powi(2) / due).sum()
}

#[test]
fn keys_have_the_standard_distribution_and_pass_the_test_of_size() {
    let one = |label: &'static str| {
        let mut world = run::World::unsealed(3, Seeds::Fixed(label));
        let (committee, mut all, mut again) = (world.committee(3, 0, 3), Vec::new(), 0);
        for _ in 0..80 {
            match forget(&mut world, 0..3).keygen_once(&mut Meter::new(3), &committee, 0) {
                Ok(shared) => all.push(key(&world, &shared, 0)),
                Err(Failure::Abort(Abort::Retry)) => again += 1,
                Err(_) => panic!("an honest key generation failed"),
            }
        }
        (all, again)
    };
    let runs = std::thread::scope(|scope| {
        ["a", "b", "c", "d"].map(|label| scope.spawn(move || one(label))).map(|run| run.join().unwrap())
    });
    let (keys, again) =
        (Vec::from_iter(runs.iter().flat_map(|run| &run.0)), runs.iter().map(|run| run.1).sum::<usize>());
    // About 4% of honest runs end on the test of size or the range of t.
    assert!((3..=30).contains(&again), "{again} of 320 runs start again");
    assert!(keys.iter().all(|s| clear::key_passes(&clear::gram(s, &PARAMS), &PARAMS)));
    for part in [0..LEN_L, LEN_L..COORDINATES] {
        let values = Vec::from_iter(keys.iter().flat_map(|s| s[part.clone()].to_vec()));
        assert!(values.iter().all(|x| x.abs() <= 4) && chi_square(&values) < 40.0, "{}", chi_square(&values));
        let skewed = Vec::from_iter(values.iter().enumerate().map(|(i, &x)| if i % 50 == 0 { 0 } else { x }));
        assert!(chi_square(&skewed) > 40.0, "the statistic sees a change of one value in fifty");
    }
    let pairs = keys.iter().flat_map(|s| s.chunks(2)).map(|pair| pair[0] * pair[1]);
    let (count, sum) = pairs.fold((0.0f64, 0.0f64), |(count, sum), x| (count + 1.0, sum + x as f64));
    assert!(sum.abs() < 5.0 * 20.0 / 3.0 * count.sqrt(), "neighbours are uncorrelated");
}

#[test]
fn resharing_keeps_the_key_under_fresh_shares() {
    let (mut world, shared) = keyed("clear reshare", 3, 5);
    let (before, next) = (key(&world, &shared, 0), world.committee(5, 5, 5));
    let moved = world.reshare(&mut Meter::new(10), &shared, 0, &[2, 3, 5], &next, 5).ok().unwrap();
    assert!(
        key(&world, &moved, 5) == before
            && moved.key.bytes() == shared.key.bytes()
            && moved.name != shared.name
    );
    let rows = Vec::from_iter(world.nodes[5..].iter().flat_map(|x| x.share.as_ref().unwrap().mod_p.to_vec()));
    assert!(
        moulin_core::shamir::Fit::<Fp>::at_zero(&[1, 2, 3, 4, 5], 1).open(&rows).is_none(),
        "the new degree is 2"
    );
}

fn deviation(values: &[f64]) -> f64 {
    (values.iter().map(|x| x * x).sum::<f64>() / values.len() as f64).sqrt()
}

/// Prepares batches, opens each attempt from all holders, and holds the online phase against the test in the clear. It
/// gives the count of attempts and of signatures.
fn batches(
    label: &'static str,
    t: usize,
    n: usize,
    task: impl Fn(&Shared) -> Task,
    count: usize,
) -> (usize, usize) {
    let (mut world, shared) = keyed(label, t, n);
    let (s, task, f) = (key(&world, &shared, 0), task(&shared), shared.committee.f());
    let (holders, message, mut made, mut signed) =
        (task.group.points(&task.group.holders), run::framed(b"", b"m"), 0, 0);
    let (mut nonces, mut errors) = (Vec::new(), [Vec::new(), Vec::new()]);
    for _ in 0..count {
        let mut batch = world.prepare(&mut Meter::new(2 * n), &shared, 0, task.clone()).ok().unwrap();
        for number in batch.left() {
            let held = |i: &u8| world.nodes[*i as usize - 1].batch.as_ref().unwrap();
            let attempts =
                Vec::from_iter(holders.iter().map(|i| held(i).attempts[number as usize].as_ref().unwrap()));
            let open = |part: fn(&Attempt) -> &[Fp]| {
                opened(&holders, f, &Vec::from_iter(attempts.iter().map(|a| part(a))))
            };
            let (mut slots, coin) = (open(|a| &a.statistic[..COORDINATES]), open(|a| &a.coin));
            ntt::inverse_each(&mut slots);
            let x = Vec::from_iter(slots.iter().map(|x| x.centred()));
            // One cell is marked, and E + r lies above its low end by at most a cell and the largest noise.
            let cell = (0..CELLS).find(|&j| coin[1 + j] == Fp::ONE).unwrap();
            assert!((0..CELLS).all(|j| j == cell || coin[1 + j] == Fp::ZERO));
            assert!(
                (coin[0] - Fp::reduce((cell as u64) << CELL_LOG)).value()
                    < (3 << 42) + (5 << 31) + (1 << CELL_LOG)
            );
            // The nonce mod q is the scaled nonce plus the dithers.
            let (mask, public) = (
                opened(&holders, f, &Vec::from_iter(attempts.iter().map(|a| &a.mask[..]))),
                batch.attempts[number as usize].as_ref().unwrap(),
            );
            let part = sign::image(&shared.key, &mask);
            let mut y = Vec::from_iter((0..LEN_L).map(|k| mask[k] + public.public[k]));
            let ay = shared.key.matrix().times(&y);
            y.extend((0..part.len()).map(|k| part[k] + public.image[k] - ay[k]));
            for g in 0..COORDINATES {
                errors[(g >= LEN_L) as usize]
                    .push(centred(y[g]) as f64 - x[g] as f64 * PARAMS.lift(g) as f64 * Q as f64 / P as f64);
            }
            // The opened statistic and the accept bit.
            let accepts =
                sign::challenge(&batch, &shared.key.mu(&message), public, &part).is_some_and(|pick| {
                    let points = Vec::from_iter(
                        holders.iter().zip(&attempts).map(|(i, a)| [sign::statistic(held(i), &pick, a)]),
                    );
                    let v = opened(&holders, f, &Vec::from_iter(points.iter().map(|p| &p[..])))[0];
                    let (u, gram) = (clear::cross(&PARAMS, &x, &s), clear::gram(&s, &PARAMS));
                    assert_eq!(v, statistic::plain(&pick.c, &pick.cc, &u, &gram, coin[0].value(), 0));
                    statistic::admitted(&PARAMS, v)[cell]
                });
            nonces.extend(x.iter().map(|&x| x as f64));
            let mut meter = Meter::new(2 * n);
            let signatures = world.sign(&mut meter, &mut batch, 0, &task, &[number], &message).ok().unwrap();
            assert_eq!(
                meter.of(Phase::Online).rounds == 6,
                accepts,
                "a response leaves just when the test accepts"
            );
            signatures.iter().for_each(|signature| {
                harness::stock::assert_verifies(shared.key.bytes(), b"", b"m", signature)
            });
            (made, signed) = (made + 1, signed + signatures.len());
        }
    }
    assert!((deviation(&nonces) / (ALPHA as f64).sqrt() - 1.0).abs() < 0.03, "the nonce's deviation");
    // Any f + 1 of the 2f + 1 rounding parties supply the whole dither.
    for part in 0..2 {
        let whole = 13.2 * (square(PARAMS.dithers[part]) as f64).sqrt() / P as f64;
        let ratio = deviation(&errors[part]) / (whole * ((2 * f + 1) as f64 / (f + 1) as f64).sqrt());
        assert!((0.97..1.04).contains(&ratio), "the dither of part {part} has {ratio} of its due deviation");
    }
    (made, signed)
}

#[test]
fn plain_batches_meet_the_clear_form_and_the_rate_of_acceptance() {
    let (made, signed) =
        batches("clear plain", 3, 4, |on| Task::batch(on, &[1, 2, 3, 4], 32, 0, 0).unwrap(), 3);
    // The rate is 0.58, with a deviation of 0.05 on 96 attempts.
    assert!(made >= 92 && (0.43..0.73).contains(&(signed as f64 / made as f64)), "{signed} of {made}");
}

#[test]
fn plain_batches_at_degree_two_meet_the_clear_form() {
    batches("clear five", 5, 6, |on| Task::batch(on, &[1, 2, 4, 5, 6], 8, 0, 0).unwrap(), 1);
}

#[test]
fn packed_batches_meet_the_clear_form() {
    batches("clear packed", 3, 7, |on| Task::batch(on, &[1, 2, 3, 4, 5, 6, 7], 8, 3, 4).unwrap(), 1);
    batches("clear packed", 5, 7, |on| Task::batch(on, &[1, 2, 3, 4, 5, 6, 7], 8, 2, 5).unwrap(), 1);
}
