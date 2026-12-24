use moulin_core::params::KeyDist;

use crate::Abort;
use crate::field::Fp;
use crate::gadgets::*;
use crate::placement::Placement;
use crate::program::Program;
use crate::testing::World;

fn trits_of(world: &mut World, p: &Placement, change: impl FnOnce(&mut [Fp])) -> Result<Vec<i64>, Abort> {
    let mut made = world.each(|program| {
        let [a, masks] = p.trit_sources(program);
        Trits::new(program, a, masks)
    });
    world.open();
    world.programs.iter_mut().zip(&mut made).for_each(|(program, trits)| trits.open(program));
    world.open_with(change);
    let wires: Result<Vec<_>, _> =
        world.programs.iter_mut().zip(&made).map(|(x, trits)| trits.trits(x)).collect();
    Ok(world.values(wires?[0]).iter().map(|x| x.centred()).collect())
}

#[test]
fn trits_are_uniform_and_their_openings_hold() {
    let p = Placement::keygen(KeyDist::Fips204);
    let mut world = World::new(p.layout(), 2, "trits");
    let trits = trits_of(&mut world, &p, |_| ()).unwrap();
    let counts = [-1, 0, 1].map(|j| trits.iter().filter(|&&x| x == j).count() as f64);
    let (mean, total) = (trits.len() as f64 / 3.0, counts.iter().sum::<f64>());
    assert_eq!(total, 5_632.0);
    // Chi-squared with two degrees of freedom passes 27.6 with chance 10^-6.
    assert!(counts.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>() < 27.6, "{counts:?}");
    assert!(world.openings_hold());
}

#[test]
fn an_opened_zero_or_non_cube_is_refused() {
    let p = Placement::keygen(KeyDist::Fips204);
    let run = |change: fn(&mut [Fp])| trits_of(&mut World::new(p.layout(), 1, "cubes"), &p, change).is_ok();
    assert!(run(|_| ()));
    assert!(!run(|y| y[9] = Fp::ZERO));
    assert!(!run(|y| y[9] = y[9] * Fp::from_i64(7)));
    // A false cube passes here, and the final check catches it.
    let mut world = World::new(p.layout(), 1, "cubes");
    assert!(trits_of(&mut world, &p, |y| y[9] = y[9] * Fp::from_i64(8)).is_ok() && !world.openings_hold());
}

#[test]
fn a_zero_source_gives_no_sign() {
    let p = Placement::keygen(KeyDist::Wide);
    let run = |zero: bool| {
        let mut probe = Program::public(p.layout());
        let signs = p.key_signs(&mut probe);
        let at = probe.at(signs, 5).0 as usize;
        let mut world =
            World::with(p.layout(), 1, "signs", |slots| slots[at] = if zero { Fp::ZERO } else { slots[at] });
        world.each(|program| {
            let a = p.key_signs(program);
            let mut sound = true;
            wide_key(program, a, &mut sound);
            sound
        })[0]
    };
    assert!(run(false) && !run(true));
}

#[test]
fn comparisons_are_exact_at_their_edges() {
    let p = Placement::keygen(KeyDist::Wide);
    let mut world = World::new(p.layout(), 2, "compare");
    let mut made = world.each(|program| {
        let (a, masks) = (p.candidate_bits(program, 0), p.test_masks(program));
        let (b, mut masks) = (bits(program, a, &mut true), Masks::new(masks));
        let taken = masks.take(22);
        (b, bit_pairs(program, b, taken), masks, Comparisons::new())
    });
    world.open();
    let number = world.values(made[0].0).iter().enumerate().map(|(j, bit)| bit.value() << j).sum::<u64>();
    let ks = [0, number - 1, number, number + 1, number ^ 1 << 43, (1 << 44) - 1];
    for round in 0..5 {
        for (program, (b, pairs, masks, comparisons)) in world.programs.iter_mut().zip(&mut made) {
            if round == 0 {
                ks.iter().for_each(|&k| comparisons.push(program, *b, *pairs, k));
            }
            comparisons.round(program, masks);
        }
        world.open();
    }
    for (c, &k) in ks.iter().enumerate() {
        assert_eq!(world.value(made[0].3.result(c)).value(), (number < k) as u64);
    }
    assert!(world.openings_hold());
}
