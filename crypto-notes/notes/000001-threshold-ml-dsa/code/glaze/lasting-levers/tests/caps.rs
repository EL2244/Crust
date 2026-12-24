//! Sessions up to the caps of their classes, and the room that their carries leave.
#[allow(dead_code)]
#[path = "common/session.rs"]
mod common;
use common::{Honest, Run, World, run};
use glaze_lasting_levers::check::Claim;
use glaze_lasting_levers::class::Class::{self, A, B, C, HashedA, HashedB, HashedC};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::params::{Chain, Form, MOST_GROUPS, product_bits};
use glaze_lasting_levers::session::Plan;
use harness::seed::fixed;
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::{Vector, read_long};

const ALL: [Class; 6] = [A, B, C, HashedA, HashedB, HashedC];

/// All squares, and crosses of near samples up to the cap of five products for two samples.
fn filled(class: Class, samples: usize, groups: usize) -> Plan {
    let crosses = (0..samples).flat_map(|a| (a + 1..samples.min(a + 3)).map(move |b| [a, b]));
    let products = (0..samples).map(|j| [j, j]).chain(crosses).take(5 * samples / 2).collect();
    Plan { class, samples, products, last: samples - 1, groups }
}

/// The products whose shares do not add up to the product of the slots.
fn false_products(x: &Run) -> usize {
    let a = x.slots();
    let held = |i| x.seats.iter().fold(Fp::ZERO, |sum, s| sum + s.session().products()[i]);
    let wrong = |(e, [j, k]): (usize, [usize; 2])| {
        (0..256).any(|i| held(256 * e + i) != a[256 * j + i] * a[256 * k + i])
    };
    x.plan.products.iter().copied().enumerate().filter(|&p| wrong(p)).count()
}

/// For each coefficient of a product, how far the sum of top bits lies from its carry, with 1 at the edge. It is the
/// true distance if the carry is right.
fn used(x: &Run) -> Vec<f64> {
    let (s, count) = (x.set.len(), 256 * x.plan.products.len());
    let (bits, mut sums) = (product_bits(s) - 43, vec![0; count]);
    for sent in &x.messages[5] {
        let tops = read_long(Vector::integers(count, bits), sent);
        sums.iter_mut().zip(tops).for_each(|(sum, top)| *sum += top);
    }
    let off = |c: u128| ((2 * c + s as u128 + (1 << bits)) % (2 << bits)) as f64 / (1 << bits) as f64 - 1.0;
    sums.into_iter().map(off).collect()
}

fn float(x: I192) -> f64 {
    x.0.iter().rev().fold(0.0, |sum, &word| sum * 2f64.powi(64) + word as f64)
}

/// The squared width of a chain.
fn squared(chain: Chain) -> f64 {
    let (mut weights, mut sum) = ([1.0, 6.0], float(chain.extra).powi(2));
    for _ in 0..chain.draws {
        sum += weights[0] * weights[0];
        weights = [weights[1], 7.0 * weights[1] - weights[0]];
    }
    13.2 * 13.2 * sum
}

/// The deviation of that distance in the script of the proof (slip in calc/variants/_lasting_fit.py): masks, rounding,
/// and products of phases of two parties. The script takes a square, and on a cross the last term is half as large.
fn figure(class: Class, signers: usize, square: bool) -> f64 {
    let (c, s, q) = (class.constants(), signers as f64, 2f64.powi(132));
    let phase = (squared(c.noise) + 4f64.powi(c.cut as i32) / 12.0) / q;
    let mixed = 256.0 * (1 + square as usize) as f64 * s * (s - 1.0) * phase * phase;
    let rounding = s / 4f64.powi(product_bits(signers) as i32 - 43) / 12.0;
    2.0 * (s * squared(c.product) / q / q + rounding + mixed).sqrt()
}

/// What some sessions on one plan show.
#[derive(Default)]
struct Seen {
    /// On squares and on crosses, the count of coefficients and the sum of squared distances.
    sums: [(f64, f64); 2],
    most: f64,
}

impl Seen {
    fn add(&mut self, x: &Run) {
        for (i, d) in used(x).into_iter().enumerate() {
            let sum = &mut self.sums[(i >= 256 * x.plan.samples) as usize];
            *sum = (sum.0 + 1.0, sum.1 + d * d);
            self.most = self.most.max(d.abs());
        }
    }

    /// The deviations on squares and crosses over their figures, each within four standard errors and a hundredth of 1.
    fn fits(&self, class: Class, signers: usize) -> [f64; 2] {
        [0, 1].map(|kind| {
            let (count, sum) = self.sums[kind];
            let ratio = (sum / count).sqrt() / figure(class, signers, kind == 0);
            assert!((ratio - 1.0).abs() < 0.01 + 4.0 / (2.0 * count).sqrt(), "{class:?}, {signers}: {ratio}");
            ratio
        })
    }
}

/// An honest session with true products. Check accepts true claims on both ends of each sample in the last and the
/// first group, and refuses a false claim on the last sample in another one.
fn session(w: &mut World, signers: usize, plan: &Plan, number: u64) -> Run {
    let set = Vec::from_iter(w.members.len() - signers..w.members.len());
    let mut x = run(w, &set, plan, number, 5, &mut Honest).expect("a session");
    assert_eq!(false_products(&x), 0);
    let (a, by) = (x.slots(), Fp::from_i64(-3));
    let claim = |j: usize| Claim {
        terms: vec![(256 * j, Fp::ONE), (256 * j + 255, by)],
        value: a[256 * j] + by * a[256 * j + 255],
    };
    let mut claims = Vec::from_iter((0..plan.samples).map(claim));
    for group in [plan.groups - 1, 0] {
        assert!(x.check(w, group, &|_| claims.clone(), &mut |_| ()).iter().all(Result::is_ok));
    }
    claims[plan.samples - 1].value = claims[plan.samples - 1].value + Fp::ONE;
    assert_eq!(x.check(w, 1, &|_| claims.clone(), &mut |_| ()), vec![Err(Abort::LaneClass); signers]);
    x
}

#[test]
fn carries_spread_as_the_proof_has_it() {
    let mut w = World::new(Form::small(1, 1, [1, 1]), 2, 17, 11);
    for (class, signers) in ALL.into_iter().zip([17, 5, 8, 9, 16, 12]) {
        let mut seen = Seen::default();
        seen.add(&session(&mut w, signers, &filled(class, 8, 3), class.number() as u64));
        seen.fits(class, signers);
    }
}

/// The pinned digest shows a pad or a mask that repeats from product 256 on.
#[test]
fn the_largest_class_runs_at_its_cap_on_the_small_form() {
    let (mut w, mut seen) = (World::new(Form::small(1, 1, [1, 1]), 2, 5, 12), Seen::default());
    let x = session(&mut w, 5, &filled(C, 256, MOST_GROUPS), 0);
    seen.add(&x);
    seen.fits(C, 5);
    let digest = Xof::labelled(b"caps").with(&x.messages[5].concat()).digest64();
    assert_eq!(digest[..8], [207, 107, 16, 24, 26, 90, 146, 119]);
}

/// The control: a carry that is off by one spoils its product, and no other.
#[test]
fn a_false_carry_is_counted() {
    struct Off;
    impl common::Play for Off {
        fn handed(&mut self, round: usize, _: &mut Vec<u8>, own: &mut [Vec<u8>]) {
            own[1].iter_mut().take((round == 5) as usize).for_each(|b| *b ^= 1);
        }
    }
    let mut w = World::new(Form::small(1, 1, [1, 1]), 2, 4, 13);
    let x = run(&mut w, &[0, 1, 2], &filled(A, 6, 1), 0, 5, &mut Off).expect("a session");
    assert_eq!(false_products(&x), 1);
}

/// cargo test --release -p glaze-lasting-levers --test caps -- --ignored --nocapture each_class
#[test]
#[ignore = "some minutes on the full form"]
fn each_class_runs_at_its_cap_on_the_full_form() {
    for (t, n) in [(3, 5), (17, 25), (32, 32)] {
        let (mut w, signers) = (World::new(Form::SAMPLES, t, n, 15), t.max(5));
        for class in ALL {
            let (plan, mut seen) =
                (filled(class, class.constants().slots / 256, MOST_GROUPS), Seen::default());
            seen.add(&session(&mut w, signers, &plan, class.number() as u64));
            let (products, ratios) = (plan.products.len(), seen.fits(class, signers));
            println!(
                "{class:?}, {signers} signers, {products} products: largest share of the room {:.2}, deviation {:.3}, \
                 on squares and crosses {ratios:.3?} of the figure",
                seen.most,
                figure(class, signers, true)
            );
        }
        assert!((0..n).all(|j| w.marked(j).is_empty()));
    }
}

/// The room is least in class A with 32 signers, and the form of the store does not change it.
/// CAPS_RUNS=3000 cargo test --release -p glaze-lasting-levers --test caps -- --ignored --nocapture many
#[test]
#[ignore = "counts the failures of honest sessions"]
fn many_sessions_where_the_room_is_least() {
    let runs = std::env::var("CAPS_RUNS").map_or(20, |x| x.parse().expect("a number"));
    let (mut w, set) = (World::new(Form::small(1, 1, [1, 1]), 2, 32, 17), Vec::from_iter(0..32));
    let (mut seen, mut ended, mut spoiled, mut far) = (Seen::default(), Vec::new(), 0, [0; 2]);
    for number in 0..runs {
        match run(&mut w, &set, &filled(A, 16, 1), number, 5, &mut Honest) {
            Err((_, said)) => ended.extend(said.into_iter().flatten().next()),
            Ok(x) => {
                seen.add(&x);
                spoiled += (false_products(&x) > 0) as usize;
                used(&x)
                    .iter()
                    .for_each(|d| far = [0, 1].map(|i| far[i] + (d.abs() >= [0.75, 0.875][i]) as usize));
            }
        }
    }
    println!("{runs} sessions, ended early: {ended:?}, with a false carry: {spoiled}");
    println!(
        "of {} coefficients, from 3/4 and from 7/8 of the room on: {far:?}",
        seen.sums[0].0 + seen.sums[1].0
    );
    println!("deviations over the figure: {:.4?}", seen.fits(A, 32));
    assert!((0..32).all(|j| w.marked(j).is_empty()));
}

/// cargo test --release -p glaze-lasting-levers --test caps -- --ignored --nocapture long
#[test]
#[ignore = "counts the matrices that K2 refuses"]
fn long_matrices_at_the_caps() {
    let count = |class: Class| {
        let (slots, runs) = (class.constants().slots, (1 << 25) / class.constants().slots as u64);
        let long =
            (0..runs).filter(|&x| !Matrix::read(class, &fixed("caps/matrix", x), slots).short()).count();
        println!("{class:?}: {long} of {runs}");
        assert!(100 * long < runs as usize);
    };
    std::thread::scope(|s| ALL.into_iter().for_each(|class| drop(s.spawn(move || count(class)))));
}
