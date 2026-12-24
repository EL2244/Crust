//! Packed Moulin as built: a rounding party spoils one candidate in a batch, and the audit catches it only at times.
//! In a packed batch the share of audited candidates reads the count of attempts alone. Whole batches run at 3 of 5 in
//! two slots, a size that parties accept and that an honest coordinator does not pick.
#[path = "../../../moulin/majority/support/run.rs"]
mod run;

use attacks_moulin_helped::{at_zero, centred};
use harness::seed::{Seeds, fixed};
use harness::{Hop, Meter, Phase};
use moulin_core::dist::COORDINATES;
use moulin_core::pack::Vector;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::rounding::{Audit, candidates};
use moulin_majority::select::Selector;
use moulin_majority::sign::Batch;
use run::World;

fn keyed(t: usize, n: usize) -> (World, Shared) {
    let mut world = World::new(n, Seeds::Fixed("rounding"));
    let on = world.keygen(&mut Meter::new(n), &world.committee(t, 0, n), 0).ok().unwrap();
    (world, on)
}

#[test]
fn the_draw_misses_one_candidate() {
    let (on, mut choice) = (keyed(7, 10).1, Selector::new(10, 7, 16));
    let pick = choice.pick(&Vec::from_iter(1..=10)).unwrap();
    let missed = |(set, k, w): (Vec<u8>, usize, usize)| {
        let task = Task::batch(&on, &set, 16, k, w).unwrap();
        let live = |i| Audit::draw(&task, &[0; 64], &fixed::<64>("salt", i)).unwrap().live[0] == 0;
        (0..2_000).filter(|&i| live(i)).count()
    };
    let counts = [missed(choice.widen(&pick)), missed((pick.parties.clone(), 0, 0))];
    println!(
        "play: 7 of 10, of 2,000 draws for 16 attempts {counts:?} miss the first candidate, packed and not"
    );
    let each = counts.map(|missed| missed as f64 / (2_000 - missed) as f64);
    println!("play: so {:.1} and {:.1} misses for each catch", each[0], each[1]);
    assert!(counts[0].abs_diff(1_600) < 60 && counts[1].abs_diff(1_000) < 75);
}

/// Party 1 changes one bit of the first rounded value of the first candidates, batch after batch, until it is named or
/// so many batches have run. It gives the batches that end on its name, those that are ready, and in these the attempts
/// whose nonce lies beyond the range of a response. Such an attempt gives no signature and no finding.
fn trials(set: &[u8], k: usize, bit: usize, spoiled: usize, batches: usize) -> [usize; 3] {
    let (mut world, on) = keyed(3, 5);
    let task = Task::batch(&on, set, 16, k, 3).unwrap();
    let (length, mut ends) = (Vector::values_q(COORDINATES * candidates(&task)).len(), [0; 3]);
    for _ in 0..batches {
        let mut meter = Meter::new(5);
        meter.tamper(move |hop, mut message| {
            if hop == (Hop { phase: Phase::Offline, step: 2, party: 0, from_party: true }) {
                let start = message.len() - length;
                for at in (0..spoiled).map(|c| 23 * COORDINATES * c + bit) {
                    message[start + at / 8] ^= 1 << (at % 8);
                }
            }
            Some(message)
        });
        let mut desk = match world.prepare(&mut meter, &on, 0, task.clone()) {
            Ok(desk) => desk,
            Err(found) => {
                assert_eq!(found.cheaters, [1]);
                ends[0] += 1;
                break;
            }
        };
        let nonce = |i: u8| {
            let at = |batch: &Batch| batch.attempts[i as usize].as_ref().unwrap().mask[..1].to_vec();
            let [a, b] = [0, 1].map(|p| at(world.nodes[p].batch.as_ref().unwrap()));
            centred(desk.attempts[i as usize].as_ref().unwrap().public[0] + at_zero(&[1, 2], &[&a, &b])[0])
        };
        let wide = Vec::from_iter(desk.left().into_iter().filter(|&i| nonce(i).abs() > 1 << 19));
        if !wide.is_empty() {
            assert_eq!(
                world.nodes[0].prepare.as_ref().unwrap().early().audit.live[0],
                0,
                "the candidate serves"
            );
            let signed = world.sign(&mut meter, &mut desk, 0, &task, &wide, b"\0\0m");
            assert!(signed.ok().expect("no finding").is_empty());
        }
        (ends[1], ends[2]) = (ends[1] + 1, ends[2] + wide.len());
    }
    ends
}

#[test]
#[ignore = "two minutes on twelve cores"]
fn an_error_passes_unless_it_is_large_and_audited() {
    let (packed, plain) = (trials(&[1, 2, 3, 4, 5], 2, 20, 1, 30), trials(&[1, 2, 3], 0, 20, 1, 30));
    let [large, middle, small] = [20, 9, 7].map(|bit| trials(&[1, 2, 3, 4, 5], 2, bit, 20, 2));
    println!("play: one run up to the first catch, 2^20 in one candidate: caught, ready, spoiled {packed:?}");
    println!("play: the same, not packed {plain:?}");
    println!(
        "play: the same with an error in each candidate, of 2^20 {large:?}, 2^9 {middle:?} and 2^7 {small:?}"
    );
    assert!(packed[0] == 1 && packed[1] == packed[2] && plain[0] == 1 && plain[1] == plain[2]);
    assert!(large == [1, 0, 0] && middle == large && small == [0, 2, 0]);
}
