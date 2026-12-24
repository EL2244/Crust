//! Each refusal of a signer beside a twin that passes.
mod common;

use common::World;
use common::hand::*;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::keys::Long;
use serac::answer::OPEN;
use serac::coordinator::{Turn, Want};
use serac::order::{Name, Task};
use serac::party::{CLOSE, NEXT, START};
use serac::profile::{CORE, Profile};
use serac::view::{Limits, View};
use serac::{Abort, Approval, Coordinator, Party, rule};

type Cell = (usize, usize, usize);

/// The second kind on slots and the first kind, with one cheater and with two.
const SLOTS: [Cell; 2] = [(3, 4, 1), (5, 7, 2)];
const ALONE: [Cell; 2] = [(2, 3, 1), (3, 5, 2)];

/// Each cell beside each value.
fn each<T: Copy, const N: usize>(cells: &[Cell], values: [T; N]) -> Vec<(Cell, T)> {
    cells.iter().flat_map(|&cell| values.map(|x| (cell, x))).collect()
}

/// The holders with the lowest numbers. Some of them were helpers, and some of the signers are left out.
fn lowest(w: &World) -> Vec<usize> {
    (0..w.signers.len()).collect()
}

fn entry(kind: u8, of: ([u8; 64], usize)) -> Vec<u8> {
    [&[kind], &of.0[..8], &[of.1 as u8]].concat()
}

/// The coordinator goes on after failed tests until a signer refuses or this many nonces were tested.
fn pressed(cell: Cell, at_signers: u64) -> Result<u64, Abort> {
    let mut w = world(cell, "pressed", at_signers);
    w.coordinator.leave_out(rule::CLOSE);
    releases(&mut w, 12)
}

#[test]
fn a_failed_window_closes_the_attempt() {
    for cell in [SLOTS, ALONE].concat() {
        assert_eq!(pressed(cell, 0), Err(Abort::Order));
        assert!(pressed(cell, rule::CLOSE).is_ok());
    }
}

#[test]
fn a_challenge_that_is_not_admitted_closes_the_attempt() {
    for (cell, without) in each(&SLOTS, [0, rule::ADMITTED]) {
        let (mut w, mut seen) = (world(cell, "admitted", without), 0u32);
        w.coordinator.leave_out(rule::ADMITTED);
        let end = (0u32..).find_map(|i| {
            let entries = until(&mut w, &i.to_le_bytes(), 1).unwrap();
            let wide = serac::key::spread(&w.coordinator.current().unwrap().3.square) > 1700;
            let sent = wide.then(|| answers(&mut w, &i.to_le_bytes(), &entries));
            seen += 1;
            w.parties.iter_mut().for_each(|p| p.withdraw());
            sent
        });
        assert!(end.unwrap().is_ok() == (without != 0) && seen < 600);
    }
}

/// Values of mu that a search has found, whose challenges lie at both sides of the bound.
#[test]
fn the_bound_on_challenges_lies_at_1700() {
    let p = Profile::row(3, 4, 1, 2).unwrap();
    for (mu, spread) in [(42_327u32, 1700), (26_436, 1701)] {
        let admits = |without| {
            let (limits, mu) = (Limits::without(&p, without), [&mu.to_le_bytes()[..], &[0; 60]].concat());
            let mut view = View::new(&limits, &[0; CORE], &mu.try_into().unwrap(), 14);
            let out = view.take(&limits, 0, &vec![0; limits.reply_bytes(&view.parts, 0)]).unwrap();
            let c = view.c;
            let back = core::array::from_fn(|i| if i == 0 { c[0] } else { ring::sub(0, c[256 - i]) });
            let square = ring::centred(&ring::multiply(&c, &back));
            assert_eq!(square[1..128].iter().map(|x| x * x).sum::<i32>(), spread);
            out
        };
        assert_eq!((admits(0), admits(rule::ADMITTED)), (spread == 1700, true));
    }
}

#[test]
fn steps_come_once_and_in_order() {
    for (cell, without) in each(&SLOTS, [0, rule::ONCE]) {
        let (mut w, t) = (world(cell, "order", without), cell.0);
        let of = w.coordinator.ready().pop().unwrap().0;
        assert!(answers(&mut w, b"m", &vec![entry(START, of); t]).is_ok());
        assert_eq!(answers(&mut w, b"m", &vec![entry(START, of); t]).is_ok(), without != 0);
        let of = w.coordinator.ready()[0].0;
        assert_eq!(answers(&mut w, b"m", &vec![entry(NEXT, of); t]), Err(Abort::Order));
        let early = [entry(START, of), entry(NEXT, of)].concat();
        assert_eq!(answers(&mut w, b"m", &vec![early; t]).is_ok(), without != 0);
        let of = w.coordinator.ready()[1].0;
        let closed = [entry(CLOSE, of), entry(START, of)].concat();
        assert_eq!(answers(&mut w, b"m", &vec![closed; t]), Err(Abort::Order));
    }
}

#[test]
fn each_step_needs_the_approval_of_this_message_key_and_set() {
    for cell in [SLOTS[0], SLOTS[1], ALONE[1]] {
        let (mut w, other) = (world(cell, "approval", 0), world(cell, "another key", 0));
        let (entries, j, s) = (until(&mut w, b"m", 1).unwrap(), w.signers[0], set(&w.signers));
        let mut group = other.parties[0].group().clone();
        group.kid = w.parties[0].group().kid;
        assert_eq!(w.parties[j].sign(&Approval::new(&group, s, b"", b"m").unwrap(), &[]), Err(Abort::Order));
        let others = Approval::new(w.parties[0].group(), set(&lowest(&w)), b"", b"m").unwrap();
        assert_eq!(w.parties[j].sign(&others, &entry(START, w.coordinator.ready()[0].0)), Err(Abort::Order));
        let long = |bytes: usize| Approval::new(w.parties[0].group(), s, &vec![0; bytes], b"m").is_some();
        assert!(long(255) && !long(256));
        let (good, bad) = (approval(&w, b"m"), approval(&w, b"n"));
        assert_eq!(w.parties[j + 1].sign(&bad, &entries[1]), Err(Abort::Order));
        assert!(w.parties[j + 2].sign(&good, &entries[2]).is_ok());
    }
}

#[test]
fn a_malformed_reply_to_open_is_refused_at_the_reply() {
    let bad = Err(Abort::Malformed);
    let lies = [(10, 0, Ok(0)), (10, 0xff, bad), (46, 0xc0, bad)];
    for (cell, (at, lie, end)) in each(&ALONE, lies) {
        let mut w = world(cell, "open1", 0);
        let entries = until(&mut w, b"m", 4).unwrap();
        let (j, a, n) = (w.signers[0], approval(&w, b"m"), entries[0].len());
        let mut bytes = entries[0][n - 20 - OPEN..n - 10].to_vec();
        bytes[at..][..7].iter_mut().for_each(|b| *b |= lie);
        assert_eq!(w.parties[j].sign(&a, &bytes).map(|x| x.len()), end);
    }
}

#[test]
fn a_kit_serves_once() {
    for cell in [SLOTS, ALONE].concat() {
        let mut w = world(cell, "kit", 0);
        let first = until(&mut w, b"m", 2).unwrap();
        answers(&mut w, b"m", &first).unwrap();
        w.parties.iter_mut().for_each(|p| p.withdraw());
        let mut second = until(&mut w, b"m", 2).unwrap();
        let at = second[0].len() - 10;
        second[0][at..].copy_from_slice(&first[0][first[0].len() - 10..]);
        let (a, j) = (approval(&w, b"m"), w.signers[0]);
        assert_eq!(w.parties[j].sign(&a, &second[0]), Err(Abort::Used));
        assert!(w.parties[j + 1].sign(&a, &second[1]).is_ok());
    }
}

#[test]
fn a_tested_nonce_is_spent_and_an_untested_one_is_carried() {
    for (cell, step) in each(&[SLOTS, ALONE].concat(), [2, 3]) {
        let mut w = world(cell, "nonce", 0);
        let entries = until(&mut w, b"m", step).unwrap();
        let (nonce, signers) = (w.coordinator.current().unwrap().4[0], w.signers.clone());
        answers(&mut w, b"m", &entries).unwrap();
        let joined = join(&mut w, &signers, one([Some(nonce), None, None]));
        assert!(signers.iter().all(|&j| joined[j].is_ok() == (step == 2)));
    }
}

#[test]
fn items_keep_their_signers_and_places() {
    for ((t, n, f), without) in each(&SLOTS, [0, rule::SETS | rule::STAGE]) {
        let mut w = world((t, n, f), "sets", without);
        let (names, own, others) = (w.coordinator.ready().pop().unwrap().1, w.signers.clone(), lowest(&w));
        let ends = |w: &mut World, signers: &[usize], names| {
            let joined = join(w, signers, one(names));
            w.parties.iter_mut().for_each(|p| p.leave_out(without | rule::DROP_AT_FAIL));
            w.parties.iter_mut().for_each(|p| p.abandon());
            joined.iter().map(|x| x.as_ref().err().copied()).collect::<Vec<_>>()
        };
        let ([y, a, b], other) = ([0, 1, 2].map(|i| Some(names[i])), Some(w.coordinator.ready()[0].1[0]));
        let used = if without == 0 { Some(Abort::Used) } else { None };
        assert_eq!(ends(&mut w, &own, [y, a, b]), vec![None; n]);
        // The first f holders were helpers, and hold no share of the nonce.
        let moved = [vec![Some(Abort::Used); f], vec![used; t - f], vec![None; f]].concat();
        assert_eq!(ends(&mut w, &others, [y, None, None]), moved);
        assert_eq!(ends(&mut w, &own, [y, b, a]), vec![used; n]);
        assert_eq!(ends(&mut w, &own, [a, None, None])[f..], vec![Some(Abort::Used); t]);
        assert_eq!(ends(&mut w, &own, [y, other, None]), vec![Some(Abort::Used); n]);
        assert_eq!(ends(&mut w, &own[..t - 1], [y, None, None]), vec![Some(Abort::Order); n]);
    }
}

/// An item that is not held, or that serves another part, at each place of two attempts.
#[test]
fn a_false_item_at_any_place_is_refused() {
    for (t, n, f) in SLOTS {
        let mut w = world((t, n, f), "places", 0);
        let (ready, signers) = (w.coordinator.ready(), w.signers.clone());
        let names: Vec<Vec<_>> = ready[..2].iter().map(|x| x.1.iter().map(|y| Some(*y)).collect()).collect();
        let spare = ready[2].1.clone();
        let mut ends = |names: Vec<Vec<Option<Name>>>| {
            let joined = join(&mut w, &signers, Task::Attempts(0, names));
            w.parties.iter_mut().for_each(|p| p.leave_out(rule::DROP_AT_FAIL));
            w.parties.iter_mut().for_each(|p| p.abandon());
            joined.iter().map(|x| x.as_ref().err().copied()).collect::<Vec<_>>()
        };
        assert_eq!(ends(names.clone()), vec![None; n]);
        for (k, part) in (0..6).map(|i| (i / 3, i % 3)) {
            for other in [Name { index: 999, ..spare[part] }, spare[(part + 1) % 3], spare[part]] {
                let mut bent = names.clone();
                bent[k][part] = Some(other);
                let used = (other != spare[part]).then_some(Abort::Used);
                // A helper holds no nonce, and tests none.
                assert_eq!(ends(bent), [vec![used.filter(|_| part > 0); f], vec![used; t]].concat());
            }
        }
    }
}

#[test]
fn a_kit_keeps_its_signers() {
    for (cell, without) in each(&SLOTS, [0, rule::SETS]) {
        let mut w = world(cell, "kits of others", without);
        let (group, own) = (w.parties[0].group().clone(), w.signers.clone());
        let others = Coordinator::new(&group, &w.terms, set(&lowest(&w))).unwrap();
        let ours = std::mem::replace(&mut w.coordinator, others);
        w.batch(&mut Meter::new(cell.1), Want::Kits, 2).unwrap();
        let kit = std::mem::replace(&mut w.coordinator, ours).free(0).1[0];
        let mut entries = until(&mut w, b"m", 2).unwrap();
        let at = entries[0].len() - 10;
        entries[0][at..].copy_from_slice(&[&kit.batch[..8], &(kit.index as u16).to_le_bytes()].concat());
        let a = approval(&w, b"m");
        assert_eq!(w.parties[own[0]].sign(&a, &entries[0]).is_ok(), without != 0);
    }
}

#[test]
fn in_the_first_kind_nonces_and_kits_keep_their_pool() {
    for (cell, without) in each(&ALONE, [0, rule::POOL]) {
        let mut w = world(cell, "pool", without);
        let (old, signers, others) = (w.coordinator.free(0).1[0], w.signers.clone(), lowest(&w));
        w.batch(&mut Meter::new(cell.1), Want::Kits, 2).unwrap();
        let new = *w.coordinator.free(0).1.last().unwrap();
        let mut entries = until(&mut w, b"m", 2).unwrap();
        let at = entries[0].len() - 10;
        entries[0][at..].copy_from_slice(&[&new.batch[..8], &(new.index as u16).to_le_bytes()].concat());
        let a = approval(&w, b"m");
        assert_eq!(w.parties[signers[0]].sign(&a, &entries[0]).is_ok(), without != 0);
        for (signers, pool, end) in [
            (&signers[..], Some(old.batch), None),
            (&signers[..], Some([1; 64]), Some(Abort::Used)),
            (&others[..], Some(old.batch), Some(Abort::Used)),
            (&signers[..], None, Some(Abort::Malformed)),
        ] {
            assert!(
                join(&mut w, signers, Task::Nonces(1, pool)).iter().all(|x| x.as_ref().err().copied() == end)
            );
            w.parties.iter_mut().for_each(|p| p.abandon());
        }
    }
}

#[test]
fn a_join_closes_the_attempt_and_a_failed_batch_drops_its_items() {
    for (cell, without) in each(&SLOTS, [0, rule::LOCK, rule::DROP_AT_FAIL]) {
        let mut w = world(cell, "fail", without);
        let ((of, names), signers) = (w.coordinator.ready().pop().unwrap(), w.signers.clone());
        let task = || one([0, 1, 2].map(|i| Some(names[i])));
        assert!(join(&mut w, &signers, task()).iter().all(|x| x.is_ok()));
        assert_eq!(answers(&mut w, b"m", &vec![entry(START, of); cell.0]).is_ok(), without == rule::LOCK);
        w.parties.iter_mut().for_each(|p| p.abandon());
        assert!(join(&mut w, &signers, task()).iter().all(|x| x.is_ok() == (without != 0)));
    }
}

#[test]
fn a_void_attempt_drops_its_blocks_and_frees_its_nonce() {
    for ((t, n, f), without) in each(&SLOTS, [0, rule::VOID]) {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("void"));
        w.parties.iter_mut().for_each(|p| p.leave_out(without | rule::TRUE_VOIDS));
        w.fill(&mut Meter::new(n), Want::Attempts, [1, 1, 1]).unwrap();
        assert_eq!(w.parties[f].held(), (if without == 0 { 1 } else { 3 }, 0, 0));
        let (nonce, signers) = (w.coordinator.ready()[0].1[0], w.signers.clone());
        assert!(join(&mut w, &signers, one([Some(nonce), None, None])).iter().all(|x| x.is_ok()));
    }
}

#[test]
fn a_dropped_item_closes_its_attempt() {
    for cell in SLOTS {
        let mut w = world(cell, "drop", 0);
        let all = w.coordinator.ready();
        let list = |x: Name| [&x.batch[..8], &(x.index as u16).to_le_bytes()].concat();
        let (a, j) = (approval(&w, b"m"), w.signers[0]);
        w.parties[j].salt(&[0; 64], &list(all[0].1[2])).unwrap();
        assert_eq!(w.parties[j].sign(&a, &entry(START, all[0].0)), Err(Abort::Order));
        assert!(w.parties[j].sign(&a, &entry(START, all[1].0)).is_ok());
        assert!(matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Send(_))));
    }
}

/// The request of a batch on fixed bytes, the replies of each round, and the answers to Verdict.
type Record = (Vec<u8>, Vec<Vec<Vec<u8>>>, Vec<Vec<u8>>);

/// The salt on fixed bytes, after one on other bytes, so that the test on the last salt does not see the repeat.
fn repeat(p: &mut Party, dropped: &[u8]) -> Vec<u8> {
    p.salt(&[6; 64], dropped).unwrap();
    p.salt(&[7; 64], &[]).unwrap()
}

fn record(w: &mut World, want: Want, count: usize) -> Record {
    w.coordinator.ask();
    let salts: Vec<_> = w.parties.iter_mut().map(|p| repeat(p, &[])).collect();
    let (request, mut all) = (w.coordinator.request(want, count, &salts).unwrap(), Vec::new());
    let mut sent: Vec<_> = w.parties.iter_mut().map(|p| p.join(&[8; 48], &request).unwrap()).collect();
    loop {
        let (replies, last) = w.coordinator.batch(&sent).unwrap();
        let step = |(p, b): (&mut Party, &Vec<u8>)| if last { p.verdict(b) } else { p.step(b) }.unwrap();
        sent = w.parties.iter_mut().zip(&replies).map(step).collect();
        all.push(replies);
        if last {
            w.coordinator.passed(&sent).unwrap();
            return (request, all, sent);
        }
    }
}

/// The caller of holder j repeats its bytes, and the request and all replies come again. A pass gives the old answer.
fn replay(w: &mut World, j: usize, dropped: &[u8], (request, all, ends): &Record) -> Option<Abort> {
    let (p, (last, rest)) = (&mut w.parties[j], all.split_last().unwrap());
    repeat(p, dropped);
    p.join(&[8; 48], request).unwrap();
    rest.iter().for_each(|b| drop(p.step(&b[j]).unwrap()));
    p.verdict(&last[j]).map(|answer| assert_eq!(answer, ends[j])).err()
}

/// The twin is the first batch. A holder that keeps nothing of a batch has no name to compare.
#[test]
fn a_party_refuses_a_batch_that_comes_again() {
    for (t, n, f) in [ALONE, SLOTS].concat() {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("again"));
        for (want, count) in [(Want::Kits, 8), (Want::Nonces, 2), (Want::Attempts, 2)] {
            let batch = record(&mut w, want, count);
            for j in [0, n - 1] {
                let (items, kits, open) = w.parties[j].held();
                let keeps = j > 0 || want == Want::Attempts || (want == Want::Kits && t == f + 1);
                assert_eq!(replay(&mut w, j, &[], &batch), keeps.then_some(Abort::Used));
                // Join has closed the attempts, and the failure drops their nonces.
                assert_eq!(w.parties[j].held(), (items - open, kits, 0));
            }
        }
    }
}

/// A signer holds the batch between two others and has dropped its first item. The twin has dropped all four.
#[test]
fn a_batch_comes_again_while_a_part_of_it_is_kept() {
    for ((t, n, f), want) in [each(&ALONE, [Want::Nonces]), each(&SLOTS, [Want::Nonces, Want::Kits])].concat()
    {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("part"));
        let free =
            |w: &World| if want == Want::Kits { w.coordinator.free(0).1 } else { w.coordinator.free(0).0 };
        for before in [Want::Kits, want] {
            w.batch(&mut Meter::new(n), before, 2).unwrap();
        }
        let old = free(&w);
        let batch = record(&mut w, want, 4);
        let name = free(&w).into_iter().find(|x| !old.contains(x)).unwrap().batch;
        w.batch(&mut Meter::new(n), want, 2).unwrap();
        let list = |i: u16| [&name[..8], &i.to_le_bytes()].concat();
        assert_eq!(replay(&mut w, n - 1, &list(0), &batch), Some(Abort::Used));
        assert_eq!(replay(&mut w, n - 1, &[1, 2, 3].map(list).concat(), &batch), None);
    }
}

/// One item alone names the batch, at both ends of its list. The twin is the first batch.
#[test]
fn a_batch_of_one_item_comes_again() {
    for ((t, n, f), want) in [each(&ALONE, [Want::Nonces]), each(&SLOTS, [Want::Nonces, Want::Kits])].concat()
    {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("one"));
        if want == Want::Nonces {
            w.batch(&mut Meter::new(n), Want::Kits, 2).unwrap();
        }
        let batch = record(&mut w, want, 1);
        assert_eq!(replay(&mut w, n - 1, &[], &batch), Some(Abort::Used));
    }
}

/// A helper has dropped the first block of a batch of attempts. The twin has dropped both.
#[test]
fn a_batch_comes_again_while_one_block_is_kept() {
    for (t, n, f) in [ALONE, SLOTS].concat() {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("block"));
        for (want, count) in [(Want::Kits, 8), (Want::Nonces, 2)] {
            w.batch(&mut Meter::new(n), want, count).unwrap();
        }
        let batch = record(&mut w, Want::Attempts, 1);
        let name = w.coordinator.ready()[0].0.0;
        let list = |i: u16| [&name[..8], &i.to_le_bytes()].concat();
        assert_eq!([0, 1].map(|i| replay(&mut w, 0, &list(i), &batch)), [Some(Abort::Used), None]);
    }
}

/// An attempt in flight holds the name of its spent kit and of its erased nonce. The twin runs after a close.
#[test]
fn a_batch_comes_again_while_an_attempt_holds_its_name() {
    let (kits, nonces) = (each(&SLOTS, [(Want::Kits, 1, 2)]), each(&ALONE, [(Want::Nonces, SIZES[1], 3)]));
    for (cell, (want, count, step)) in [kits, nonces].concat() {
        let p = Profile::row(cell.0, cell.1, cell.2, 2).unwrap();
        let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("held"));
        w.coordinator.look_ahead = false;
        if want == Want::Nonces {
            w.batch(&mut Meter::new(cell.1), Want::Kits, SIZES[2]).unwrap();
        }
        let batch = record(&mut w, want, count);
        let entries = until(&mut w, b"m", step).unwrap();
        answers(&mut w, b"m", &entries).unwrap();
        let name = w.coordinator.current().unwrap().4[0].batch;
        let list = |i: usize| [&name[..8], &(i as u16).to_le_bytes()].concat();
        let nonces: Vec<u8> = (0..count).filter(|_| want == Want::Nonces).flat_map(list).collect();
        let j = w.signers[1];
        assert_eq!(replay(&mut w, j, &nonces, &batch), Some(Abort::Used));
        w.parties[j].withdraw();
        assert_eq!(replay(&mut w, j, &[], &batch), None);
    }
}

/// A later attempt carries the blocks of the batch beside another nonce, and has spent them. The twin has closed it.
#[test]
fn a_batch_comes_again_while_an_attempt_names_its_blocks() {
    for (t, n, f) in [ALONE, SLOTS].concat() {
        let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("carried"));
        w.parties.iter_mut().for_each(|p| p.leave_out(rule::CLOSE));
        w.coordinator.leave_out(rule::CLOSE);
        w.coordinator.look_ahead = false;
        for (want, count) in [(Want::Kits, 8), (Want::Nonces, 2), (Want::Attempts, 1)] {
            w.batch(&mut Meter::new(n), want, count).unwrap();
        }
        let batch = record(&mut w, Want::Attempts, 1);
        let recorded = w.coordinator.ready()[0].1.clone();
        // The first attempt spends its blocks and keeps its nonce, and the recorded one sends its top alone.
        for step in [2, 0] {
            let entries = until(&mut w, b"m", step).unwrap();
            answers(&mut w, b"m", &entries).unwrap();
        }
        assert!(matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Empty(Want::Attempts))));
        w.batch(&mut Meter::new(n), Want::Attempts, 1).unwrap();
        let entries = until(&mut w, b"m", 2).unwrap();
        answers(&mut w, b"m", &entries).unwrap();
        let names = w.coordinator.current().unwrap().4;
        assert!(names[0] != recorded[0] && names[1..] == recorded[1..]);
        w.parties[f].withdraw();
        assert_eq!([f + 1, f].map(|j| replay(&mut w, j, &[], &batch)), [Some(Abort::Used), None]);
    }
}

/// Each part of attempt 0 comes again in attempt 2.
#[test]
fn an_item_stands_once_among_all_attempts() {
    for cell in SLOTS {
        let mut w = world(cell, "places", 0);
        let (ready, signers) = (w.coordinator.ready(), w.signers.clone());
        let names: Vec<Vec<_>> = ready[..3].iter().map(|x| x.1.iter().map(|y| Some(*y)).collect()).collect();
        let mut ends = |names: Vec<Vec<Option<Name>>>| {
            let joined = join(&mut w, &signers, Task::Attempts(0, names));
            w.parties.iter_mut().for_each(|p| p.leave_out(rule::DROP_AT_FAIL));
            w.parties.iter_mut().for_each(|p| p.abandon());
            joined.iter().map(|x| x.as_ref().err().copied()).collect::<Vec<_>>()
        };
        assert_eq!(ends(names.clone()), vec![None; cell.1]);
        for part in 0..3 {
            let mut twice = names.clone();
            twice[2][part] = twice[0][part];
            assert_eq!(ends(twice), vec![Some(Abort::Malformed); cell.1]);
        }
    }
}
