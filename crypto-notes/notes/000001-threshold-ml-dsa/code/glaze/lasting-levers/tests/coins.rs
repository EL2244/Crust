//! Layout, program, lanes and claims on dealt shares.
#[allow(dead_code)]
#[path = "common/coins.rs"]
mod dealt;
use dealt::{Dealt, FAR};
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::program::{self, Program, Record};
use moulin_core::field::Fp;

const LAMBDA: [Fp; 4] = [Fp::from_i64(3), Fp::from_i64(-5), Fp::from_i64(1 << 40), Fp::from_i64(11)];

fn honest(_: Option<usize>, _: &mut [Fp]) {}

fn layout(k: usize, b: usize, g: usize, chain: usize, comb: usize, tree: bool) -> Layout {
    Layout::new(k, b, g, chain, comb, tree, Class::C).expect("a layout")
}

#[test]
fn counts_are_those_of_the_prices() {
    let counts =
        |l: Layout| [l.masks(), l.rounds(), l.plan().samples, l.plan().products.len(), l.plan().last];
    assert_eq!(counts(layout(10, 5, 2, 13, 128, true)), [24, 3, 11, 17, 10]);
    assert_eq!(counts(layout(10, 5, 2, 13, 128, false)), [23, 6, 11, 17, 10]);
    assert_eq!(counts(layout(6, 6, 1, 11, 128, true)), [21, 3, 7, 13, 6]);
    // 64 points leave sample 3 to pairs, and the second four holds pairs alone.
    let wide = layout(100, 1, 1, 13, 64, true).plan();
    assert_eq!(wide.products[wide.samples..], [[0, 1], [0, 2], [1, 2], [2, 3], [4, 5], [6, 7]]);
    let rounds = Vec::from_iter((4..24).map(|n| layout(1, 1, 1, n, 64, true).rounds()));
    assert_eq!(rounds, [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4]);
    let l = layout(10, 5, 2, 13, 128, true);
    assert_eq!([l.squares(), l.sources(), l.sevens(), Lanes::count(&l)], [44, 20, 12, 220]);
    assert_eq!(Vec::from_iter((0..4).map(|r| l.openings(r))), [110, 120, 10, 10]);
    assert!(l.plan().groups == 2 && l.plan().class == Class::C);
    assert_eq!(layout(1, 1, 1, 7, 64, true).units(), [[10, 3], [7, 3], [0, 2], [2, 2], [4, 2]]);
    assert_eq!(layout(1, 1, 1, 7, 128, false).units(), [[10, 4], [7, 3], [0, 2], [4, 2]]);
}

#[test]
fn places_are_those_of_the_specification() {
    for (k, b, g, chain, comb, tree) in [
        (3, 2, 2, 12, 64, true),
        (1, 1, 1, 4, 64, true),
        (33, 2, 1, 4, 64, true),
        (50, 3, 1, 13, 128, true),
        (150, 2, 3, 9, 128, false),
    ] {
        let l = layout(k, b, g, chain, comb, tree);
        let (plan, c, units) = (l.plan(), k * b, l.units());
        let (mut taken, p) = (std::collections::BTreeSet::new(), units.len() - 2);
        for (coin, u) in (0..c).flat_map(|coin| (0..units.len()).map(move |u| (coin, u))) {
            let z = if u < 2 { 0 } else { p * coin + u - 2 };
            let y = if u < 2 { c * u + coin } else { 2 * c + z / 2 };
            let sample = |a| 4 * (y / 256) + 2 * (z % 2) + a;
            for a in 0..units[u][1] {
                assert!(taken.insert(l.source(coin, units[u][0] + a)));
                assert_eq!(l.source(coin, units[u][0] + a), 256 * sample(a) + y % 256);
                for t in a + 1..units[u][1] {
                    let at = l.cross(coin, units[u][0] + a, units[u][0] + t);
                    assert_eq!((plan.products[at / 256], at % 256), ([sample(a), sample(t)], y % 256));
                }
            }
        }
        let (fours, values) =
            ((2 * c + (p * c).div_ceil(2)).div_ceil(256), (c + 5 * g) * (l.squares() + 1) + 4 * b);
        assert_eq!(plan.samples, values.div_ceil(256).max(4 * fours));
        let empty = Vec::from_iter((0..256 * plan.samples).filter(|s| !taken.contains(s)));
        let coin = |x| (0..l.squares()).map(move |i| (x, i));
        let rest = (0..c).flat_map(coin).map(|(x, i)| l.source(x, i)).filter(|s| !taken.contains(s));
        let lane = |x: usize| (0..=l.squares()).map(move |i| (x / 5, x % 5, i));
        let rest = Vec::from_iter(rest.chain((0..5 * g).flat_map(lane).map(|(g, a, i)| l.spare(g, a, i))));
        let late = Vec::from_iter((0..c).map(|x| l.plain(x)).chain((0..4 * b).map(|x| l.mu(x / 4, x % 4))));
        assert!(empty.starts_with(&rest) && empty.ends_with(&late) && rest.len() + late.len() <= empty.len());
        assert!(plan.last == late[0] / 256 && l.mask(1, 2) == l.source(1, l.sources() + 2));
        assert!(l.spare_plain(0, 4) == l.spare(0, 4, l.squares()));
        assert!((0..plan.samples).all(|j| plan.products[j] == [j, j]));
        assert!(plan.products[plan.samples..].windows(2).all(|w| w[0] < w[1]));
        let places = (0..k * l.sources()).map(|x| l.source(k + x / l.sources(), x % l.sources()));
        assert_eq!(program::square_places(&l, 1), Vec::from_iter(places));
    }
}

#[test]
fn a_layout_outside_the_caps_is_refused() {
    let within = |class, k, b, g, n, comb, tree| Layout::new(k, b, g, n, comb, tree, class).is_some();
    let fits = |k, b, g, n, comb, tree| within(Class::B, k, b, g, n, comb, tree);
    assert!(fits(1, 1, 1, 23, 128, true) && !fits(1, 1, 1, 24, 128, true));
    assert!(fits(1, 1, 1, 4, 64, true) && !fits(1, 1, 1, 3, 64, true));
    assert!(!fits(0, 1, 1, 13, 128, true) && !fits(1, 0, 1, 13, 128, true) && !fits(1, 1, 0, 13, 128, true));
    assert!(!fits(1, 1, 1, 13, 32, true) && !fits(1, 1, 1, 13, 256, true) && !fits(1, 1, 1, 13, 96, true));
    assert!(fits(1, 1, 64, 4, 64, false) && !fits(1, 1, 65, 4, 64, false));
    assert!(!fits(usize::MAX, 1, 1, 13, 128, true) && !fits(2, usize::MAX, 1, 13, 128, true));
    // Coins of 45 slots, four for a block and 225 for a group.
    for (class, most) in [(Class::A, 85), (Class::HashedA, 85), (Class::B, 359), (Class::HashedC, 1451)] {
        assert!(within(class, most, 1, 1, 13, 128, true) && !within(class, most + 1, 1, 1, 13, 128, true));
    }
    assert!(
        (4..24).all(|n| [128, 64].iter().all(|&x| fits(1, 1, 1, n, x, true) && fits(1, 1, 1, n, x, false)))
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

/// Runs coins with these bits, and tests each against its formula.
fn meets(chain: usize, comb: usize, tree: bool, bits: &[Vec<bool>]) {
    for (seed, part) in bits.chunks(150).enumerate() {
        let layout = layout(part.len(), 1, 1, chain, comb, tree);
        let dealt = Dealt::new(&layout, 1, seed as u64, part);
        let record = dealt.run(&layout, 0, &honest).expect("a run");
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
    let jobs = Vec::from_iter(
        (4..24).flat_map(|n| [(n, 128, true), (n, 128, false), (n, 64, true), (n, 64, false)]),
    );
    std::thread::scope(|s| {
        for t in 0..4 {
            let (jobs, one) = (&jobs, &one);
            s.spawn(move || jobs.iter().skip(t).step_by(4).for_each(|&job| one(job)));
        }
    });
}

#[test]
fn shared_coins_meet_their_formulas() {
    let layout = layout(10, 5, 2, 13, 128, true);
    let dealt = Dealt::new(&layout, 5, 2, &[]);
    for b in 0..5 {
        let record = dealt.run(&layout, b, &honest).expect("a run");
        let holds = |k| record.last(&layout, k) + dealt.slots[layout.plain(k)] == dealt.coin(&layout, k);
        assert!((10 * b..10 * b + 10).all(holds));
    }
}

#[test]
fn a_false_square_or_count_ends_the_program() {
    let layout = layout(2, 1, 1, 6, 128, true);
    let dealt = Dealt::new(&layout, 2, 3, &[]);
    for at in [0, 25] {
        for times in [0, 7] {
            let lie = |r: Option<usize>, x: &mut [Fp]| {
                if r.is_none() {
                    x[at] = x[at] * Fp::from_i64(times);
                }
            };
            assert_eq!(dealt.run(&layout, 0, &lie).err(), Some(Abort::Square));
        }
    }
    for count in [25, 27] {
        let made = Program::start(&layout, FAR, 0, &[], &[], false, vec![Fp::ONE; count]);
        assert_eq!(made.err(), Some(Abort::Form));
    }
}

/// The claims that a call on coin k and a group misses, after changes of the sums and of the link.
#[allow(clippy::type_complexity)]
fn call(
    (layout, dealt, record): (&Layout, &Dealt, &Record),
    (k, group): (usize, usize),
    change: &dyn Fn(&mut [Fp], &mut [Fp; 4], &mut [Fp]),
) -> Vec<usize> {
    let lanes = Lanes::new(layout, FAR, record, k, group, &[k as u8; 64]);
    let (mut sums, mut link) = (dealt.differences(&lanes), dealt.link(layout, k, &LAMBDA));
    let mut spare = dealt.spare(layout);
    change(&mut sums, &mut link, &mut spare);
    let claims = lanes.claims(layout, &spare, &sums, &LAMBDA, &link);
    assert_eq!(claims.len(), 5 * layout.squares() + 9);
    dealt.missed(&claims)
}

fn unchanged(_: &mut [Fp], _: &mut [Fp; 4], _: &mut [Fp]) {}

#[test]
fn all_claims_hold_on_true_values() {
    for (chain, comb, tree) in
        [(13, 128, true), (11, 128, false), (22, 64, true), (6, 128, true), (23, 128, true)]
    {
        let layout = layout(3, 3, 2, chain, comb, tree);
        let dealt = Dealt::new(&layout, 3, 4, &[]);
        for x in 0..18 {
            let record = dealt.run(&layout, x / 6, &honest).expect("a run");
            assert_eq!(call((&layout, &dealt, &record), (x / 2, x % 2), &unchanged), []);
        }
    }
}

#[test]
fn each_false_value_breaks_a_claim() {
    let layout = layout(2, 2, 2, 13, 128, true);
    let (dealt, lanes) = (Dealt::new(&layout, 3, 5, &[]), Vec::from_iter(224..229));
    let missed = |d: &Dealt, record: &Record, k| call((&layout, d, record), (k, 1), &unchanged);
    // An opened value of coin 2 breaks all five equations there, and none at another coin.
    for r in 0..=layout.rounds() {
        for j in 0..layout.openings(r) / 2 {
            let lie = |round: Option<usize>, x: &mut [Fp]| {
                if round == Some(r) {
                    x[j] = x[j] + Fp::ONE;
                }
            };
            let record = dealt.run(&layout, 1, &lie).expect("a run");
            assert_eq!((missed(&dealt, &record, 2), missed(&dealt, &record, 3)), (lanes.clone(), vec![]));
        }
    }
    for i in 0..layout.sources() {
        let lie = |round: Option<usize>, x: &mut [Fp]| {
            if round.is_none() {
                x[20 + i] = x[20 + i] * Fp::from_i64(4);
            }
        };
        let record = dealt.run(&layout, 1, &lie).expect("a run");
        assert_eq!((missed(&dealt, &record, 3), missed(&dealt, &record, 2)), (lanes.clone(), vec![]));
    }
    // A false share of a product: of a mask, of a cross, of a spare slot, and of a slot whose square nobody reads.
    let moved = |at: usize| {
        let mut d = dealt.clone();
        d.shares[1][1][at] = d.shares[1][1][at] + Fp::ONE;
        missed(&d, &d.run(&layout, 1, &honest).expect("a run"), 2)
    };
    assert!((0..layout.masks()).all(|m| moved(layout.mask(2, m)) == lanes));
    for [first, size] in layout.units() {
        for (s, t) in (first..first + size).flat_map(|s| (s + 1..first + size).map(move |t| (s, t))) {
            assert!(moved(layout.cross(2, s, t)) == lanes && moved(layout.cross(3, s, t)).is_empty());
        }
    }
    assert!((0..layout.squares()).all(|i| moved(layout.spare(1, 3, i)) == [227]));
    assert!(moved(layout.spare(0, 3, 0)).is_empty() && moved(layout.plain(2)).is_empty());
    let record = dealt.run(&layout, 1, &honest).expect("a run");
    let all = (&layout, &dealt, &record);
    for x in 0..10 {
        let due = if x < 5 { vec![] } else { vec![219 + x] };
        assert_eq!(call(all, (2, 1), &|_, _, spare| spare[x] = spare[x] + Fp::ONE), due);
    }
    for x in 0..220 {
        assert_eq!(call(all, (2, 1), &|sums, _, _| sums[x] = sums[x] + Fp::ONE), [x, 224 + x / 44]);
    }
    for j in 0..4 {
        assert_eq!(call(all, (2, 1), &|_, link, _| link[j] = link[j] + Fp::ONE), [220 + j]);
    }
}

#[test]
fn a_false_difference_that_mends_its_lane_breaks_its_own_claim() {
    let layout = layout(1, 1, 1, 13, 128, true);
    let dealt = Dealt::new(&layout, 2, 6, &[]);
    let record = dealt.run(&layout, 0, &honest).expect("a run");
    let lanes = Lanes::new(&layout, FAR, &record, 0, 0, &[0; 64]);
    let claims = lanes.claims(&layout, &[Fp::ZERO; 5], &dealt.differences(&lanes), &LAMBDA, &[Fp::ZERO; 4]);
    // df + sp and its negative have one square.
    let spare = dealt.slots[claims[7].terms[0].0];
    assert_eq!(
        call((&layout, &dealt, &record), (0, 0), &|sums, _, _| sums[7] = -sums[7] - spare - spare),
        [7]
    );
}

#[test]
fn each_difference_has_a_spare_slot_of_its_own_and_weights_read_view_and_lane() {
    let layout = layout(1, 1, 2, 13, 128, true);
    let dealt = Dealt::new(&layout, 1, 8, &[]);
    let record = dealt.run(&layout, 0, &honest).expect("a run");
    let terms = |view: u8| {
        let lanes = Lanes::new(&layout, FAR, &record, 0, 1, &[view; 64]);
        lanes.claims(&layout, &[Fp::ZERO; 10], &[Fp::ZERO; 220], &LAMBDA, &[Fp::ZERO; 4])
    };
    // Enough views meet both counts of factors with no root.
    for view in 0..40 {
        let claims = terms(view);
        let mut spare = Vec::from_iter(claims[..220].iter().map(|c| c.terms[0].0));
        spare.sort_unstable();
        let mut due = Vec::from_iter((0..220).map(|x| layout.spare(1, x / 44, x % 44)));
        due.sort_unstable();
        assert_eq!(spare, due);
        // A form begins with a factor that is not zero, and the root on a mask lies below P/2.
        assert!((0..220).all(|x| if x % 44 < 20 {
            claims[x].terms[1].1 != Fp::ZERO
        } else {
            claims[x].terms[1].1.centred() >= 0
        }));
    }
    let (a, b) = (terms(1), terms(2));
    assert!(a[0].terms[1].1 != a[44].terms[1].1 && a[0].terms[1].1 != b[0].terms[1].1);
}
