//! Tests of the program on squares that a build runs for the chains and combs of its rows.
use crate::dealt::{FAR, lambda, run, shape};
use glaze::params::UNITS_PER_LN2;
use glaze_joined::gates::comb;
use glaze_joined::slots::{Shape, Slots};
use moulin_core::field::Fp;
use moulin_mpc::testing::World;

/// Each choice of flags, with groups that hold its units in different ways.
pub fn shapes() -> Vec<Shape> {
    let flat = (0..8).flat_map(|f| [[1, 0, 0], [1, 1, 1]].map(|g| shape(f, 0, g)));
    flat.chain((0..4).map(|f| shape(f, 1, [1, 1, 0])))
        .chain([shape(0, 0, [0; 3]), shape(0, 1, [0; 3])])
        .collect()
}

/// Each choice of flags once.
pub fn flags() -> impl Iterator<Item = Shape> {
    (0..12).map(|f| shape(f % 8, f / 8, [f.min(1), 0, 0]))
}

/// A world whose sources give these bits. Each source has a square of its own, so a wire to the root of another one
/// shows. The root r that the program takes gives the bit 1, and -r gives 0.
pub fn with_bits(slots: &Slots, parties: usize, bit: &dyn Fn(usize, usize) -> bool) -> World {
    let each = slots.chain + slots.index;
    let squares =
        Vec::from_iter((3..3 + (slots.coins * each) as i64).map(|x| Fp::from_i64(x) * Fp::from_i64(x)));
    let inverses = Fp::inverse_roots(&squares);
    World::with(slots.layout(), parties, "bits", |values| {
        for (k, i) in (0..slots.coins).flat_map(|k| (0..each).map(move |i| (k, i))) {
            let root = squares[k * each + i] * inverses[k * each + i];
            values[slots.source(k, i)] = if bit(k, i) { root } else { -root };
        }
    })
}

/// Each pair (K, J) gives its value, and each link is true, for these chains and combs.
pub fn pairs(sizes: Vec<(usize, usize)>) {
    for ((chain, points), s) in sizes.into_iter().flat_map(|x| shapes().into_iter().map(move |s| (x, s))) {
        let make = || Slots::new((chain + 1) * points / 4, chain, points, s).expect("within the caps");
        let bit = |k: usize, i: usize| match i < chain {
            true => i != k / points && (i < k / points || !(i + k).is_multiple_of(3)),
            false => (k % points) >> (i - chain) & 1 == 1,
        };
        let (run, all) = run(&make, with_bits(&make(), 2, &bit), &|_, _| ());
        assert!(run.world.openings_hold());
        let (slots, e) = (all[0].view().0, run.world.values(all[0].view().1));
        for k in 0..slots.coins {
            let steps = if k / points == chain { FAR } else { (k / points) as u64 * UNITS_PER_LN2 };
            assert_eq!(e[k].value(), steps + comb(slots.index)[k % points], "chain {chain}, {s:?}, coin {k}");
        }
        let kept = Vec::from_iter((0..2).map(|i| all[i].keep(&run.world.programs[i])));
        let values = moulin_mpc::program::audit::public(&run.world.programs[0])[0];
        let links = &values[values.len() - slots.coins..];
        for g in 0..slots.coins / 4 {
            let [x, y] = [0, 1].map(|i| {
                glaze_joined::listing::link(&kept[i].e[4 * g..4 * g + 4], &kept[i].mu[g], &lambda())
            });
            assert!((0..4).all(|j| (x[j] + y[j]).to_u64() == links[4 * g + j].value()));
            assert_ne!((x[0] + y[0]).to_u64(), links[4 * g + 1].value(), "the control");
        }
    }
}

/// On a count a bit equals its prefix product, so each half runs on all its strings beside each count of the other.
pub fn strings(sizes: Vec<(usize, usize)>) {
    for ((chain, points), s) in sizes.into_iter().flat_map(|x| flags().map(move |s| (x, s))) {
        let low = chain.div_ceil(2);
        for (from, len, other) in [(0, low, low), (low, chain - low, 0)] {
            for count in 0..=chain - len {
                let make = || Slots::new(1 << (len - 2), chain, points, s).expect("within the caps");
                let bit = |k: usize, i: usize| match (from..from + len).contains(&i) {
                    true => k >> (i - from) & 1 == 1,
                    false => i < chain && i - other < count,
                };
                let (run, all) = run(&make, with_bits(&make(), 1, &bit), &|_, _| ());
                for (k, e) in run.world.values(all[0].view().1).into_iter().enumerate() {
                    let ones = (0..chain).take_while(|&i| bit(k, i)).count();
                    let steps = if ones == chain { FAR } else { ones as u64 * UNITS_PER_LN2 };
                    let first = comb(points.ilog2() as usize)[0];
                    assert_eq!(e.value(), steps + first, "chain {chain}, {s:?}, {from} {count} {k}");
                }
            }
        }
    }
}
