//! A coordinator that lies gains nothing, and each twin shows what a rule prevents.
mod common;

use common::hand::*;
use mldsa::ring;
use seed_engine::hash;
use seed_engine::k::K;
use seed_engine::wire;
use serac::order::{Order, Task};
use serac::view::FIRST;
use serac::{Abort, rule};

type Lie = fn(usize, &mut [u8]);
type Cell = (usize, usize, usize);

/// The second kind on slots and the first kind, with one cheater and with two.
const SLOTS: [Cell; 2] = [(3, 4, 1), (5, 7, 2)];
const ALONE: [Cell; 2] = [(2, 3, 1), (3, 5, 2)];
/// The second kind on one slot, with two cheaters.
const ONE_SLOT: Cell = (5, 5, 2);

fn false_top(step: usize, reply: &mut [u8]) {
    reply[100] ^= (step == 0) as u8;
}

/// A bit of the top in the last block, which lies in the last slot.
fn false_last_top(step: usize, reply: &mut [u8]) {
    reply[reply.len() - 2] ^= (step == 0) as u8;
}

fn false_low(step: usize, reply: &mut [u8]) {
    reply[0] ^= (step == 1) as u8;
}

/// The lowest bit of place 1,535, which lies in the last, short group.
fn false_end(step: usize, reply: &mut [u8]) {
    if step == 2 {
        reply[767 * 23 / 8] ^= 2;
    }
}

fn false_d(step: usize, reply: &mut [u8]) {
    reply[reply.len() - 3] ^= (step == 2) as u8;
}

fn opens_no_lock(cell: Cell, count: u64) {
    let lies: [(Lie, u64); 5] = [
        (false_top, rule::TOP_WIRE),
        (false_last_top, rule::TOP_WIRE),
        (false_low, rule::LOW_WIRE),
        (false_end, rule::LOW_WIRE),
        (false_d, rule::MASK_WIRE),
    ];
    for (lie, wire) in lies {
        let short = [0, wire].map(|without| {
            let mut w = world(cell, "lies", without);
            w.coordinator.lie = Some(lie);
            releases(&mut w, count).unwrap()
        });
        assert!(short[0] == 0 && short[1] > count / 2, "{cell:?} {short:?}");
    }
}

#[test]
fn a_false_value_opens_no_lock() {
    opens_no_lock(SLOTS[0], 12);
    opens_no_lock(ONE_SLOT, 4);
}

#[test]
fn a_false_value_opens_no_lock_on_three_slots() {
    opens_no_lock(SLOTS[1], 4);
}

#[test]
fn a_false_value_opens_no_lock_on_four_slots() {
    opens_no_lock((7, 10, 3), 4);
}

#[test]
fn tags_refuse_a_false_top_or_low_part_and_open_refuses_a_false_d() {
    for cell in ALONE {
        for lie in [false_top as Lie, false_low, false_end] {
            let ends = [0, rule::TAGS].map(|without| {
                let mut w = world(cell, "tags", without);
                w.coordinator.lie = Some(lie);
                (releases(&mut w, 3), w.parties[w.signers[0]].held())
            });
            assert!(ends[0] == (Err(Abort::Test), (0, 0, 0)) && ends[1].0.unwrap() > 0);
        }
        let short = [Some(false_d as Lie), None].map(|lie| {
            let mut w = world(cell, "open", 0);
            w.coordinator.lie = lie;
            releases(&mut w, 4).unwrap()
        });
        assert!(short[0] == 0 && short[1] > 1);
    }
}

/// All keepers but one cheat, and each is the honest one in turn. tests/once.rs shows which keys the wrap reads.
#[test]
fn with_no_wrap_the_last_values_show_the_verdict_on_a_false_d() {
    for (t, n, f) in [SLOTS[0], SLOTS[1], ONE_SLOT] {
        let seen = [0, rule::WRAP].map(|without| {
            let (mut w, mut count) = (world((t, n, f), "wrap", without), 0);
            let (keepers, s) = (w.signers[..f + 1].to_vec(), set(&w.signers));
            w.coordinator.lie = Some(false_d);
            for good in keepers.iter().cycle().take(12 / f) {
                keepers
                    .iter()
                    .for_each(|j| w.parties[*j].leave_out(if j == good { without } else { rule::WRAP }));
                let entries = until(&mut w, b"m", 3).unwrap();
                let (sent, view) =
                    (answers(&mut w, b"m", &entries).unwrap(), w.coordinator.current().unwrap().2);
                for (i, j) in keepers.iter().enumerate().filter(|x| x.1 != good) {
                    let last = |m: &Vec<u8>| K::decode(&m[(f + 1) * FIRST + 32 * i..]);
                    let sum = sent.iter().fold(K::ZERO, |s, m| s.plus(&last(m)));
                    count += (0..w.terms.slots)
                        .any(|slot| w.parties[*j].release_keys(s, &view, slot)[1] == sum)
                        as usize;
                }
            }
            count
        });
        assert!(seen[0] == 0 && seen[1] > 6, "{t} of {n}: {seen:?}");
    }
}

/// The signers that are not keepers get another D.
#[test]
fn views_that_differ_in_d_open_nothing() {
    for (cell, without) in [SLOTS[0], SLOTS[1], ONE_SLOT].into_iter().flat_map(|c| [(c, 0), (c, rule::VIEW)])
    {
        let mut w = world(cell, "split d", without);
        let mut entries = until(&mut w, b"m", 3).unwrap();
        let at = entries[2].len() - 13;
        entries[cell.2 + 1..].iter_mut().for_each(|e| e[at] ^= 1);
        let (sent, view) = (answers(&mut w, b"m", &entries).unwrap(), w.coordinator.current().unwrap().2);
        let sum = sent.iter().fold(K::ZERO, |s, m| s.plus(&K::decode(m)));
        let keys = |slot| w.parties[w.signers[0]].release_keys(set(&w.signers), &view, slot);
        assert_eq!((0..w.terms.slots).any(|slot| keys(slot)[0] == sum), without != 0);
    }
}

#[test]
fn a_block_opens_once() {
    let open = |w: &mut common::World, message: &[u8]| {
        let entries = until(w, message, 1).unwrap();
        let sent = answers(w, message, &entries).unwrap();
        let (parts, mut sums) = (w.parties[0].group().profile.parts(set(&w.signers)), vec![0; 768]);
        for (&j, m) in w.signers.iter().zip(&sent) {
            let own: Vec<_> =
                parts.iter().filter(|x| x.2 >> j & 1 == 1).flat_map(|x| x.0..x.0 + x.1).collect();
            let values = wire::take_residues(m, own.len()).unwrap();
            own.iter().zip(values).for_each(|(&l, x)| sums[l] = ring::add(sums[l], x));
        }
        let (names, c) = w.coordinator.current().map(|x| (x.4.to_vec(), x.3.c)).unwrap();
        (names, c, sums)
    };
    for cell in [SLOTS, ALONE].concat() {
        let mut w = world(cell, "twice", 0);
        let (names, signers) = (open(&mut w, b"first").0, w.signers.clone());
        let joined = join(&mut w, &signers, one([Some(names[0]), Some(names[1]), None]));
        assert!(signers.iter().all(|&j| joined[j] == Err(Abort::Used)));
        // Without the rule two openings show 16 (c' - c) s_2.
        let mut w = world(cell, "twice", rule::SPEND);
        let (first, s2) = (open(&mut w, b"first"), secret(&w));
        let second = (0u8..).map(|i| open(&mut w, &[i])).find(|x| x.0[1] == first.0[1]).unwrap();
        let gap: mldsa::Poly = core::array::from_fn(|i| ring::mul(16, ring::sub(second.1[i], first.1[i])));
        let shift = (0..3).flat_map(|i| ring::multiply(&gap, &s2[i]));
        assert!(first.1 != second.1 && shift.zip(0..).all(|(x, l)| x == ring::sub(first.2[l], second.2[l])));
    }
}

#[test]
fn pads_go_on_from_block_to_block() {
    let run = |without| {
        let mut w = world((5, 7, 2), "pads", without);
        let entries = until(&mut w, b"m", 1).unwrap();
        let (sent, view) = (answers(&mut w, b"m", &entries).unwrap(), w.coordinator.current().unwrap().2);
        (w, sent, view)
    };
    let bare = run(rule::PADS).1;
    for without in [0, rule::PADS_GO_ON] {
        // Signer 2 opens the blocks 0, 1 and 2. Signers 0 and 3 cheat, and only the pads with signer 1 hide the first two.
        let (w, sent, view) = run(without);
        let (parts, me) = (w.parties[0].group().profile.parts(set(&w.signers)), w.signers[2]);
        let count = parts[..3].iter().map(|x| x.1).sum();
        let [mut x, y] = [&sent, &bare].map(|m| wire::take_residues(&m[2], count).unwrap());
        for (cheater, from) in [(w.signers[0], 0), (w.signers[3], parts[0].1)] {
            let (mut key, mut pad, kid) = ([0; 32], vec![0; 150], w.parties[0].group().kid);
            w.parties[cheater].secrets().1.pair(me, "serac/layer", &[&kid], &mut key);
            let ends = [0, me.min(cheater) as u8, me.max(cheater) as u8];
            hash::residues(&mut hash::prf(&key, "serac/stage", &[&kid, &view, &ends]), &mut pad);
            let off = |x, p| if me < cheater { ring::sub(x, p) } else { ring::add(x, p) };
            (0..150).for_each(|l| x[from + l] = off(x[from + l], pad[l]));
        }
        let gap = |v: &[u32], l: usize| ring::sub(v[l], v[parts[0].1 + l]);
        assert_eq!(
            (0..150).filter(|&l| gap(&x, l) == gap(&y, l)).count(),
            if without == 0 { 0 } else { 150 }
        );
    }
}

#[test]
fn an_order_has_one_form() {
    let w = world(SLOTS[0], "form", 0);
    let (p, names) = (w.parties[0].group().profile, w.coordinator.ready().pop().unwrap().1);
    let order = |task| Order { signers: 14, task };
    let good = order(one([Some(names[0]), Some(names[1]), None]));
    assert_eq!(Order::decode(&p, &good.encode()), Ok(good.clone()));
    let twice = Task::Attempts(0, vec![vec![Some(names[0]), None, None]; 2]);
    for bad in [twice, one([None; 3]), Task::Attempts(0, Vec::new()), Task::Kits(0), Task::Nonces(0, None)] {
        assert_eq!(Order::decode(&p, &order(bad).encode()), Err(Abort::Malformed));
    }
    for len in 0..good.encode().len() {
        assert!(Order::decode(&p, &good.encode()[..len]).is_err());
    }
    // Second forms: an index on a new block, a listed batch that nothing names, and a byte after kits or nonces.
    let (mut indexed, mut listed) = (good.encode(), good.encode());
    *indexed.last_mut().unwrap() = 1;
    let end = 9 + 64 * listed[8] as usize;
    listed.splice(end..end, [9; 64]);
    listed[8] += 1;
    let longer = |task| {
        let plain = order(task).encode();
        assert!(Order::decode(&p, &plain).is_ok());
        [plain, vec![0]].concat()
    };
    for bad in [indexed, listed, longer(Task::Kits(1)), longer(Task::Nonces(1, None))] {
        assert_eq!(Order::decode(&p, &bad), Err(Abort::Malformed));
    }
}
