//! Layout, program, lanes and claims on dealt shares.
#[allow(dead_code)]
#[path = "common/coins.rs"]
mod dealt;
use dealt::{Dealt, FAR};
use glaze_joined::slots::{Shape, Slots};
use glaze_lasting::claims::Lanes;
use glaze_lasting::error::Abort;
use glaze_lasting::layout::Layout;
use glaze_lasting::program::{self, Program, Record};
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

const LAMBDA: [Fp; 4] = [Fp::from_i64(3), Fp::from_i64(-5), Fp::from_i64(1 << 40), Fp::from_i64(11)];

fn honest(_: Option<usize>, _: &mut [Fp]) {}

#[test]
fn counts_are_those_of_the_prices() {
    let used = |k, b, g, n, tree| Layout::new(k, b, g, n, 128, tree).expect("a layout").used();
    assert_eq!(
        [used(12, 5, 2, 13, true), used(10, 5, 2, 13, true), used(6, 6, 1, 11, true)],
        [4220, 3620, 2238]
    );
    assert_eq!(
        [used(12, 5, 2, 13, false), used(10, 5, 2, 13, false), used(6, 6, 1, 11, false)],
        [3870, 3320, 2115]
    );
    assert_eq!(
        [used(6, 5, 2, 11, true), used(10, 2, 1, 13, true), used(6, 3, 1, 11, true)],
        [2180, 1508, 1254]
    );
    let rounds: Vec<usize> =
        (6..24).map(|n| Layout::new(1, 1, 1, n, 128, true).expect("a layout").rounds()).collect();
    assert_eq!(rounds, [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5]);
    let l = Layout::new(10, 5, 2, 13, 128, true).expect("a layout");
    assert_eq!([l.squares(), l.sources(), l.sevens(), Lanes::count(&l)], [59, 20, 19, 295]);
    assert_eq!((0..=l.rounds()).map(|r| l.openings(r)).sum::<usize>(), 50 * 40 + 10);
    let plan = l.plan(3);
    assert_eq!((plan.opened.len(), plan.groups, plan.lanes), (3840, 2, 3));
    assert_eq!(Layout::new(10, 5, 2, 13, 128, false).expect("a layout").rounds(), 7);
    assert_eq!(Layout::new(1, 1, 1, 4, 64, false).expect("a layout").rounds(), 3);
}

#[test]
fn each_value_has_a_slot_of_its_own_and_only_sources_open() {
    let l = Layout::new(3, 2, 2, 12, 64, true).expect("a layout");
    let (mut all, plan) = (Vec::new(), l.plan(5));
    for k in 0..6 {
        all.extend((0..l.sources()).map(|i| l.source(k, i)));
        all.extend((0..l.masks()).map(|m| l.mask(k, m)).chain([l.plain(k)]));
    }
    all.extend((0..8).map(|x| l.mu(x / 4, x % 4)));
    for x in 0..10 {
        all.extend((0..l.squares()).map(|i| l.spare(x / 5, x % 5, i)).chain([l.spare_plain(x / 5, x % 5)]));
    }
    assert_eq!(all, Vec::from_iter(0..l.used()));
    let source = |s: usize| s < l.mu(0, 0) && s % (l.squares() + 1) < l.sources();
    assert!((0..plan.opened.len()).all(|s| plan.opened[s] == source(s)));
}

#[test]
fn a_layout_outside_the_caps_is_refused() {
    let fits = |k, b, g, n, comb, tree| Layout::new(k, b, g, n, comb, tree).is_some();
    assert!(fits(1, 1, 1, 23, 128, true) && !fits(1, 1, 1, 24, 128, true));
    assert!(fits(1, 1, 1, 4, 64, true) && !fits(1, 1, 1, 3, 64, true));
    assert!(!fits(0, 1, 1, 13, 128, true) && !fits(1, 0, 1, 13, 128, true) && !fits(1, 1, 0, 13, 128, true));
    assert!(!fits(1, 1, 1, 13, 32, true) && !fits(1, 1, 1, 13, 256, true) && !fits(1, 1, 1, 13, 96, true));
    assert!(fits(1, 1, 64, 4, 64, false) && !fits(1, 1, 65, 4, 64, false));
    assert!(!fits(usize::MAX, 1, 1, 13, 128, true) && !fits(1, usize::MAX, 1, 13, 128, true));
    // 16,384 slots: coins of 60, four for a block and 300 for a group.
    assert!(fits(268, 1, 1, 13, 128, true) && !fits(134, 2, 1, 13, 128, true));
    // n_7 against n_s: 12 and 11 at a chain of four, 13 and 12 at five, and 13 and 13 at six, which fits.
    assert!(!fits(1, 1, 1, 4, 128, false) && !fits(1, 1, 1, 5, 128, false));
    assert!(
        (6..24).all(|n| fits(1, 1, 1, n, 128, true)
            && fits(1, 1, 1, n, 128, false)
            && fits(1, 1, 1, n, 64, true))
    );
}

#[test]
fn tables_and_forms_are_those_of_the_joined_form() {
    for index in [6, 7] {
        assert_eq!(program::comb(index), glaze_joined::gates::comb(index));
        assert!(program::forms(program::comb(index)) == glaze_joined::squares::forms(program::comb(index)));
    }
    assert!((4..24).all(|n| program::upper(n, FAR) == glaze_joined::squares::upper(n, FAR)));
}

#[test]
fn openings_are_those_of_the_pool_of_squares() {
    for (chain, comb, tree) in
        [(13, 128, true), (11, 128, false), (22, 64, true), (6, 128, true), (17, 64, false)]
    {
        let layout = Layout::new(4, 1, 1, chain, comb, tree).expect("a layout");
        let dealt = Dealt::new(&layout, 1, 1, &[]);
        let record = dealt.run(&layout, &honest).expect("a run");
        let shape = Shape { cross: [0; 3], tree: tree as usize, groups: [0; 3] };
        let slots = Slots::new(1, chain, comb, shape).expect("places");
        let mut values = dealt.slots.clone();
        values.resize(16_384, Fp::ONE);
        let products: Vec<Fp> = values.iter().map(|&a| a * a).collect();
        let mut engine = moulin_mpc::program::Program::new(slots.layout(), Secret::new(values), true);
        engine.take_products(&products, &dealt.opened(&layout));
        let (mut squares, mut used) = (glaze_joined::squares::Squares::new(slots, FAR), 0);
        while squares.stage(&mut engine).expect("a stage") {
            let sums = engine.pending().to_vec();
            let each = sums.len() / 4;
            for x in 0..sums.len() {
                assert!(sums[x] == record.opened[x / each * (layout.masks() + 1) + used + x % each]);
            }
            engine.receive(&sums);
            used += each;
        }
        assert_eq!(used, layout.masks());
    }
}

/// Runs coins with these bits, and tests each against its formula.
fn meets(chain: usize, comb: usize, tree: bool, bits: &[Vec<bool>]) {
    for (seed, part) in bits.chunks(150).enumerate() {
        let layout = Layout::new(part.len(), 1, 1, chain, comb, tree).expect("a layout");
        let dealt = Dealt::new(&layout, 1, seed as u64, part);
        let record = dealt.run(&layout, &honest).expect("a run");
        for k in 0..part.len() {
            let e = record.last(&layout, k) + dealt.slots[layout.plain(k)];
            assert!(
                e == dealt.coin(&layout, k),
                "chain {chain}, comb {comb}, tree {tree}, bits {:?}",
                part[k]
            );
        }
    }
}

#[test]
fn each_coin_meets_its_formula() {
    let string = |x: usize, len: usize| (0..len).map(move |i| x >> i & 1 == 1);
    let one = |(chain, comb, tree): (usize, usize, bool)| {
        let (half, mut bits) = (chain.div_ceil(2), Vec::new());
        // Each count of the chain beside each index, and each string of one half beside each count of the other.
        for x in 0..(chain + 1) * comb {
            let index = string(x % comb, comb.ilog2() as usize);
            bits.push(string((1 << (x / comb)) - 1, chain).chain(index).collect());
        }
        for x in 0..(chain - half + 1) << half {
            bits.push(string(x, half).chain(string((1 << (x >> half)) - 1, chain - half)).collect());
        }
        for x in 0..(half + 1) << (chain - half) {
            bits.push(
                string((1 << (x >> (chain - half))) - 1, half).chain(string(x, chain - half)).collect(),
            );
        }
        meets(chain, comb, tree, &bits);
    };
    let all = (6..24).flat_map(|n| [(n, 128, true), (n, 128, false), (n, 64, true), (n, 64, false)]);
    let jobs: Vec<_> = all.chain([(4, 64, true), (4, 64, false), (5, 64, true), (5, 64, false)]).collect();
    std::thread::scope(|s| {
        for t in 0..4 {
            let (jobs, one) = (&jobs, &one);
            s.spawn(move || jobs.iter().skip(t).step_by(4).for_each(|&job| one(job)));
        }
    });
}

#[test]
fn shared_coins_meet_their_formulas() {
    let layout = Layout::new(10, 5, 2, 13, 128, true).expect("a layout");
    let dealt = Dealt::new(&layout, 5, 2, &[]);
    let record = dealt.run(&layout, &honest).expect("a run");
    assert!(
        (0..50).all(|k| record.last(&layout, k) + dealt.slots[layout.plain(k)] == dealt.coin(&layout, k))
    );
}

#[test]
fn a_false_square_or_count_ends_the_program() {
    let layout = Layout::new(2, 1, 1, 6, 128, true).expect("a layout");
    let dealt = Dealt::new(&layout, 2, 3, &[]);
    for at in [0, 25] {
        for times in [0, 7] {
            let lie = |r: Option<usize>, x: &mut [Fp]| {
                if r.is_none() {
                    x[at] = x[at] * Fp::from_i64(times);
                }
            };
            assert_eq!(dealt.run(&layout, &lie).err(), Some(Abort::Square));
        }
    }
    for count in [25, 27] {
        let made = Program::start(&layout, FAR, &[], &[], false, vec![Fp::ONE; count]);
        assert_eq!(made.err(), Some(Abort::Form));
    }
}

/// The claims that a call on coin k and a group misses, after changes of the sums and of the link.
fn call(
    (layout, dealt, record): (&Layout, &Dealt, &Record),
    (k, group): (usize, usize),
    change: &dyn Fn(&mut [Fp], &mut [Fp; 4]),
) -> Vec<usize> {
    let lanes = Lanes::new(layout, FAR, record, k, group, &[k as u8; 64]);
    let (mut sums, mut link) = (dealt.differences(&lanes), dealt.link(layout, k, &LAMBDA));
    change(&mut sums, &mut link);
    let claims = lanes.claims(layout, record, &sums, &LAMBDA, &link);
    assert_eq!(claims.len(), 5 * layout.squares() + 9);
    dealt.missed(&claims)
}

fn unchanged(_: &mut [Fp], _: &mut [Fp; 4]) {}

#[test]
fn all_claims_hold_on_true_values() {
    for (chain, comb, tree) in
        [(13, 128, true), (11, 128, false), (22, 64, true), (6, 128, true), (23, 128, true)]
    {
        let layout = Layout::new(3, 3, 2, chain, comb, tree).expect("a layout");
        let dealt = Dealt::new(&layout, 3, 4, &[]);
        let record = dealt.run(&layout, &honest).expect("a run");
        for x in 0..18 {
            assert_eq!(call((&layout, &dealt, &record), (x / 2, x % 2), &unchanged), []);
        }
    }
}

#[test]
fn each_false_value_breaks_a_claim() {
    let layout = Layout::new(2, 2, 2, 13, 128, true).expect("a layout");
    let (dealt, lanes) = (Dealt::new(&layout, 3, 5, &[]), Vec::from_iter(299..304));
    let missed = |d: &Dealt, record: &Record, k| call((&layout, d, record), (k, 1), &unchanged);
    // An opened value of coin 2 breaks all five equations there, and none at another coin.
    for r in 0..=layout.rounds() {
        let each = (layout.openings(r) - if r == 0 { 10 } else { 0 }) / 4;
        for j in 0..each {
            let lie = |round: Option<usize>, x: &mut [Fp]| {
                if round == Some(r) {
                    x[2 * each + j] = x[2 * each + j] + Fp::ONE;
                }
            };
            let record = dealt.run(&layout, &lie).expect("a run");
            assert_eq!((missed(&dealt, &record, 2), missed(&dealt, &record, 3)), (lanes.clone(), vec![]));
        }
    }
    for i in 0..layout.sources() {
        let lie = |round: Option<usize>, x: &mut [Fp]| {
            if round.is_none() {
                x[40 + i] = x[40 + i] * Fp::from_i64(4);
            }
        };
        let record = dealt.run(&layout, &lie).expect("a run");
        assert_eq!((missed(&dealt, &record, 2), missed(&dealt, &record, 1)), (lanes.clone(), vec![]));
    }
    // A false share of a hidden square: of a mask, of a spare slot, and of a slot whose square nobody reads.
    let moved = |slot: usize| {
        let mut d = dealt.clone();
        d.shares[1][1][slot] = d.shares[1][1][slot] + Fp::ONE;
        missed(&d, &d.run(&layout, &honest).expect("a run"), 2)
    };
    assert!((0..layout.masks()).all(|m| moved(layout.mask(2, m)) == lanes));
    assert!((0..layout.squares()).all(|i| moved(layout.spare(1, 3, i)) == [302]));
    assert!(moved(layout.spare(0, 3, 0)).is_empty() && moved(layout.plain(2)).is_empty());
    for x in 0..10 {
        let lie = |round: Option<usize>, sums: &mut [Fp]| {
            if round == Some(0) {
                let at = sums.len() - 10 + x;
                sums[at] = sums[at] + Fp::ONE;
            }
        };
        let due = if x < 5 { vec![] } else { vec![294 + x] };
        assert_eq!(missed(&dealt, &dealt.run(&layout, &lie).expect("a run"), 2), due);
    }
    let record = dealt.run(&layout, &honest).expect("a run");
    for x in 0..295 {
        let missed = call((&layout, &dealt, &record), (2, 1), &|sums, _| sums[x] = sums[x] + Fp::ONE);
        assert_eq!(missed, [x, 299 + x / 59]);
    }
    for j in 0..4 {
        assert_eq!(
            call((&layout, &dealt, &record), (2, 1), &|_, link| link[j] = link[j] + Fp::ONE),
            [295 + j]
        );
    }
}

#[test]
fn a_false_difference_that_mends_its_lane_breaks_its_own_claim() {
    let layout = Layout::new(1, 1, 1, 13, 128, true).expect("a layout");
    let dealt = Dealt::new(&layout, 2, 6, &[]);
    let record = dealt.run(&layout, &honest).expect("a run");
    let lanes = Lanes::new(&layout, FAR, &record, 0, 0, &[0; 64]);
    let claims = lanes.claims(&layout, &record, &dealt.differences(&lanes), &LAMBDA, &[Fp::ZERO; 4]);
    // df + sp and its negative have one square.
    let spare = dealt.slots[claims[7].terms[1].0];
    let turn = |sums: &mut [Fp], _: &mut [Fp; 4]| sums[7] = -sums[7] - spare - spare;
    assert_eq!(call((&layout, &dealt, &record), (0, 0), &turn), [7]);
}
