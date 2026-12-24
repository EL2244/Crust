//! Digests, coins, pads, gadgets and the audit, each on its own.
use std::collections::BTreeSet;

use moulin_core::field::Fp;
use moulin_mpc::channel::{Channel, Round};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Step};
use moulin_mpc::error::Abort;
use moulin_mpc::gadgets::{Comparisons, Masks, Trits, bit_pairs};
use moulin_mpc::hash::hash;
use moulin_mpc::labels;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::pads::{pad_check, pad_openings, pad_reveal};
use moulin_mpc::prep::Prep;
use moulin_mpc::program::audit::{Walk, play};
use moulin_mpc::program::{Factor, Input, Wire, Wires};
use moulin_mpc::rounds::{around, commitments};
use moulin_mpc::testing::{World, channels, coins, landed};
use moulin_mpc::wire::{Field, write_values};

fn slots(first: usize, count: usize) -> Wires {
    Wires::run(Wire::slot(first), count)
}

#[test]
fn outside_a_resharing_the_digest_takes_the_common_part_whole() {
    let mut parties = channels(2);
    let (before, round) =
        (parties[0].digest, || Round::new(vec![Field::values(1)], vec![write_values(&[Fp::ONE])]));
    let replies = landed(&mut parties, vec![round(), round()]);
    assert_eq!(parties[0].digest, hash(labels::VIEW, &[&before, replies[0].all_common()]));
}

#[test]
fn dithers_read_streams_of_their_own() {
    let coins = coins(&channels(2)[0]);
    let streams = (0..2).flat_map(|d| coins.dither(d, &[1; 64]).unwrap());
    assert_eq!(BTreeSet::from_iter(streams.map(|mut stream| stream.bytes::<16>())).len(), 8);
}

#[test]
fn pads_hide_each_share_and_cancel_on_one_digest_alone() {
    for pad in [pad_openings, pad_reveal, pad_check] {
        let total = |parties: &[Channel]| {
            let mut sum = [Fp::ZERO; 4];
            parties.iter().for_each(|party| pad(party, &mut sum));
            sum
        };
        let mut parties = channels(3);
        assert!(total(&parties[..2]).iter().all(|&x| x != Fp::ZERO));
        assert!(total(&parties) == [Fp::ZERO; 4]);
        parties[1].digest[0] ^= 1;
        assert!(total(&parties).iter().all(|&x| x != Fp::ZERO));
    }
}

#[test]
fn the_key_step_goes_under_a_pad_of_pair_key_and_digest() {
    let (layout, mut crs) = (Layout::new(2, &[[0, 1]], &[], 3, 0), Crs::new());
    crs.expand_for(None, &[1, 2], &layout);
    let step = |change: fn(&mut Channel)| {
        let (mut parties, mut preps) = (channels(2), [0, 1].map(|_| Prep::<Lattice>::new(&layout)));
        let fields = || around::<Lattice>(vec![commitments(3)], Step::Upload, &layout, 2, Vec::new());
        let upload = |(prep, party): (&mut Prep<Lattice>, &Channel)| {
            Round::with_first(fields(), prep.upload(&crs, party, &coins(party)).unwrap())
        };
        let rounds = preps.iter_mut().zip(&parties).map(upload).collect();
        let replies = landed(&mut parties, rounds);
        change(&mut parties[0]);
        preps[0].key(&parties[0], &coins(&parties[0]), &replies[0], 1).unwrap()
    };
    let honest = step(|_| ());
    assert!(step(|_| ()) == honest);
    assert!(step(|party| party.set_key(1, &[7; 32])) != honest);
    assert!(step(|party| party.digest[0] ^= 1) != honest);
}

#[test]
fn trits_take_three_values_and_need_cubes() {
    let run = |change: fn(&mut [Fp])| {
        let mut world = World::new(&Layout::new(2, &[[0, 0], [0, 1]], &[], 0, 0), 2, "trits");
        let mut gadgets = world.each(|program| Trits::new(program, slots(0, 40), slots(SLOTS, 40)));
        world.open();
        world.programs.iter_mut().zip(&mut gadgets).for_each(|(program, gadget)| gadget.open(program));
        world.open_with(change);
        let trits = world.each(|program| gadgets[0].trits(program)).swap_remove(0)?;
        Ok(BTreeSet::from_iter(world.values(trits).iter().map(|&x| (x + Fp::ONE).value())))
    };
    assert_eq!(run(|_| ()), Ok(BTreeSet::from([0, 1, 2])));
    assert_eq!(run(|sums| sums[39] = Fp::ZERO), Err(Abort::OpenedValue));
    assert_eq!(run(|sums| sums[0] = sums[0] * Fp::from_i64(7)), Err(Abort::OpenedValue));
}

#[test]
fn comparisons_of_even_and_odd_length_run_side_by_side() {
    // Each row holds the count of digits in base 4, the hidden number and the public one.
    let rows =
        [(4, 0x9c, 0x9d), (3, 0x27, 0x27), (4, 0x9c, 0x9c), (3, 0x27, 0x30), (4, 0x9c, 0x8f), (4, 0, 1)];
    let bits = |slots: &mut [Fp]| {
        for (r, &(_, b, _)) in rows.iter().enumerate() {
            (0..8).for_each(|i| slots[8 * r + i] = Fp::from_i64(b >> i & 1));
        }
    };
    let mut world = World::with(&Layout::new(2, &[[1, 1]], &[], 0, 0), 2, "comparisons", bits);
    let mut masks = world.each(|_| Masks::new(slots(SLOTS, 100)));
    let mut pairs = Vec::new();
    for (program, masks) in world.programs.iter_mut().zip(&mut masks) {
        let pair = |(r, &(g, _, _))| bit_pairs(program, slots(8 * r, 2 * g), masks.take(g));
        pairs = rows.iter().enumerate().map(pair).collect();
    }
    world.open();
    let mut all = world.each(|program| {
        let mut all = Comparisons::new();
        for (r, &(g, _, k)) in rows.iter().enumerate() {
            all.push(program, slots(8 * r, 2 * g), pairs[r], k as u64);
        }
        all
    });
    for _ in 0..2 {
        (0..3).for_each(|i| all[i].round(&mut world.programs[i], &mut masks[i]));
        world.open();
    }
    for (r, &(_, b, k)) in rows.iter().enumerate() {
        assert!(world.value(all[0].result(r)) == Fp::from_i64((b < k) as i64), "row {r}");
    }
}

#[test]
fn a_value_made_next_to_one_that_waits_opens_at_once() {
    let mut world = World::new(&Layout::new(1, &[], &[], 0, 0), 2, "next");
    let opened = world.each(|program| {
        let factor = Factor::opened(Fp::ONE, program.open(slots(0, 1)));
        program.lanes(&[Input { wires: slots(1, 1), factor }]);
        let sum = program.combine(slots(2, 1), Fp::ONE, slots(3, 1), Fp::ONE);
        program.open(sum)
    });
    world.open();
    assert!(world.programs[0].opened(opened[0].first) == world.slots[2] + world.slots[3]);
}

/// Slot 0 opens under the mask 1 in round 1. The sum of slots 2 and 1 opens under the mask 3 in the given round.
#[test]
fn the_audit_follows_a_mask_to_its_value_and_to_its_round() {
    for (round, later) in [(1, false), (2, true)] {
        let (world, mut at) = (World::new(&Layout::new(1, &[], &[], 0, 0), 2, "audit"), [0; 3]);
        let mut sum = Wire(0);
        let stage = |i: usize, program: &mut moulin_mpc::program::Program| {
            at[i] += 1;
            if at[i] == 1 {
                program.open_masked(slots(0, 1), slots(1, 1));
            }
            if at[i] == round {
                let made = program.combine(slots(2, 1), Fp::ONE, slots(1, 1), Fp::ONE);
                program.open_masked(made, slots(3, 1));
                sum = program.at(made, 0);
            }
            at[i] < 3
        };
        let run = play(world, stage, |_| ());
        let mut walk = Walk::new(&run).unwrap();
        assert_eq!(walk.read_later(&run.rounds), later);
        assert_eq!(walk.reads(&[sum.0]), [0, 2]);
    }
}
