//! Altered messages cause no panic, and no pass on false outputs at any target.
mod common;

use common::covered::{Parted, folded};
use common::dots::{Dots, SHAPES};
use common::large::Large;
use common::programs::{Adder, Exact, Spread, spare};
use common::rings::{Primes, Product, Rings, flat};
use common::short::Short;
use common::signer::{Attempt, SETTINGS, metered};
use common::ties::Ties;
use common::{End, Play, dealt, honest, parties, plain, terms};
use harness::Meter;
use harness::hostile::{Watch, altered, campaign};
use harness::seed::Seeds;
use seed_engine::Abort;
use seed_engine::keys::Terms;
use seed_engine::program::Parties;
use seed_engine::program::Ring;

#[global_allocator]
static WATCH: Watch = Watch;

/// A target passes on the view of the run with no change, or all pass on one view with true outputs. All pass only if
/// the change met the empty call for salts or an unchecked place, whose round is given.
fn play(terms: &Terms, program: &dyn Play, unchecked: usize, check: &(dyn Fn(&End) + Sync)) {
    // Replays take these seeds.
    let first = Seeds::Fixed("hostile/first");
    let view =
        honest(&mut Meter::new(terms.n), &dealt(terms, first), program, first, 0).unwrap().relay.digest();
    let run = |m: &mut Meter, seeds: Seeds| {
        let end = plain(m, &dealt(terms, seeds), program, seeds, 0)?;
        let passed: Vec<_> = end.ends.iter().flatten().collect();
        if passed.len() < end.ends.len() {
            assert!(passed.iter().all(|g| **g == view));
            return Err(Abort::Test);
        }
        assert!(passed.iter().all(|g| *g == passed[0]));
        check(&end);
        let place = |step, from_party| step == unchecked + 2 - from_party as usize;
        assert!(
            altered().is_none_or(|h| (h.step, h.from_party) == (0, false) || place(h.step, h.from_party))
        );
        Ok(())
    };
    campaign(|| Meter::new(terms.n), run).assert_clean();
}

#[test]
fn an_adder_with_an_outsider() {
    let a = Adder::new(&terms(4, 1), parties(1, 3, 4), 20).unwrap();
    play(&a.terms, &a, a.plan.round(a.tags[0].0), &|end| assert_eq!(a.wrong(end), 0));
}

#[test]
fn residues_modulo_p_with_folds_and_on_slots() {
    let packed = (Terms { slots: 2, ..terms(4, 1) }, Parties { wide: 15, folds: false, ..parties(1, 4, 4) });
    for (t, parties) in [(terms(3, 1), parties(1, 3, 3)), packed] {
        let p = Short::new(&t, parties, 30).unwrap();
        play(&t, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), (0, 0)));
    }
}

#[test]
fn residues_modulo_the_large_prime() {
    for (t, parties) in [(terms(3, 1), parties(1, 3, 3)), flat(4, 1, 2)] {
        let p = Large::new(&t, parties);
        play(&t, &p, usize::MAX / 2, &|end| p.check(end));
    }
}

#[test]
fn dots_on_bits_and_modulo_p() {
    for (t, ring) in [(terms(3, 1), Ring::Bit), (Terms { slots: 2, ..terms(4, 1) }, Ring::Short)] {
        let d = Dots::new(&t, ring, t.slots == 1, &[SHAPES[2], SHAPES[8]], 0);
        play(&t, &d, usize::MAX - 2, &|end| assert_eq!(d.wrong(end), (0, 0)));
    }
}

#[test]
fn ties_under_both_moduli_on_slots() {
    let p = Ties::new(common::ties::spare(1), 5);
    play(&p.terms, &p, usize::MAX / 2, &|_| {});
}

/// The driver tests what a party holds when it sends the last place, whose reply nothing checks.
#[test]
fn runs_in_both_schedules() {
    for (n, f, slots, online, flat) in [SETTINGS[0], SETTINGS[5]] {
        let t = common::signer::terms(n, f, slots);
        let a = Attempt::new(&t, 1);
        let run = |m: &mut Meter, seeds| metered(m, &dealt(&t, seeds), &a, online, flat).map(|_| ());
        campaign(|| Meter::new(n), run).assert_clean();
    }
}

#[test]
fn sums_squares_and_cubes() {
    let e = Exact::new(&terms(3, 1), parties(1, 3, 3), 44).unwrap();
    play(&e.terms, &e, e.plan.round(e.cut.0), &|end| assert_eq!((e.wrong(end), e.outside(end)), (0, 0)));
}

#[test]
fn bundles_on_slots() {
    let p = Spread::new(&spare(1), 20);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), (0, 0)));
}

#[test]
fn a_product_modulo_2_n_with_folds_and_an_outsider() {
    let p = Product::new(&terms(4, 1), parties(1, 3, 4), 9, 20, true);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), 0));
}

#[test]
fn rings_on_slots() {
    let p = Rings::new(&flat(4, 1, 2).0, flat(4, 1, 2).1, true);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), 0));
}

#[test]
fn rings_with_folds() {
    let p = Rings::new(&terms(3, 1), parties(1, 3, 3), true);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), 0));
}

#[test]
fn folds_on_slots_and_parts() {
    let p = Parted::new(folded(4, 1, 2), 520, false);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), 0));
    let p = Product::new(&p.terms, p.plan.parties(), 9, 20, true);
    play(&p.terms, &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), 0));
}

#[test]
fn products_and_a_star_modulo_p() {
    let p = Primes::new(&terms(3, 1), parties(1, 3, 3));
    play(&terms(3, 1), &p, usize::MAX / 2, &|end| assert_eq!(p.wrong(end), [0; 4]));
}
