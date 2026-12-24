//! Rules on what a party holds and on the order of steps, each beside a twin that passes.
mod common;

use common::World;
use common::hand::*;
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::keys::Long;
use seed_engine::name::Request;
use serac::coordinator::{Turn, Want};
use serac::order::{Order, Task};
use serac::party::{CLOSE, MOST_DROPPED, MOST_ENTRIES, MOST_HELD, NEXT, REPLY, START};
use serac::profile::Profile;
use serac::view::Limits;
use serac::{Abort, Approval, answer, kits, nonces};

type Ends = Vec<Result<Vec<u8>, Abort>>;
type Lie<'a> = &'a mut dyn FnMut(&mut World, usize, bool, &mut [Vec<u8>]);

type Cell = (usize, usize, usize);

/// The second kind on slots and the first kind, with one cheater and with two. The first f holders are helpers.
const SLOTS: [Cell; 2] = [(3, 4, 1), (5, 7, 2)];
const ALONE: [Cell; 2] = [(2, 3, 1), (3, 5, 2)];

/// Each cell beside each value.
fn each<T: Copy, const N: usize>(cells: &[Cell], values: [T; N]) -> Vec<(Cell, T)> {
    cells.iter().flat_map(|&cell| values.map(|x| (cell, x))).collect()
}

fn empty((t, n, f): Cell) -> World {
    World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed("rules"))
}

fn entry(kind: u8, of: ([u8; 64], usize)) -> Vec<u8> {
    [&[kind], &of.0[..8], &[of.1 as u8]].concat()
}

/// A batch up to the first refusal or the answers to Verdict, with no call of abandon, passed or fail. lie gets the
/// round (0 for Join) and whether it is the last.
fn run(w: &mut World, want: Want, count: usize, lie: Lie) -> Ends {
    let salts = w.salts(&mut Meter::new(w.terms.n), want).unwrap();
    let request = w.coordinator.request(want, count, &salts).unwrap();
    let mut ends: Ends = w.parties.iter_mut().map(|p| p.join(&[2; 48], &request)).collect();
    for round in 0.. {
        let Ok(sent) = ends.iter().cloned().collect::<Result<Vec<_>, _>>() else { break };
        let (mut replies, last) = w.coordinator.batch(&sent).unwrap();
        lie(w, round, last, &mut replies);
        let step = |(p, r): (&mut serac::Party, &Vec<u8>)| if last { p.verdict(r) } else { p.step(r) };
        ends = w.parties.iter_mut().zip(&replies).map(step).collect();
        if last {
            break;
        }
    }
    ends
}

#[test]
fn after_a_malformed_deposit_all_drop_what_the_batch_made() {
    let cases = [(Want::Kits, 0), (Want::Kits, 1), (Want::Nonces, 0), (Want::Nonces, 1)];
    for ((t, n, f), (want, cut)) in each(&ALONE, cases) {
        let mut w = empty((t, n, f));
        w.batch(&mut Meter::new(n), Want::Kits, 8).unwrap();
        let held = |w: &World| w.parties.iter().map(|x| x.held()).collect::<Vec<_>>();
        let before = held(&w);
        let mut answers: Vec<_> = run(&mut w, want, 4, &mut |_, _, _, _| {}).into_iter().flatten().collect();
        let len = answers[f - 1].len() - cut;
        answers[f - 1].truncate(len);
        assert_eq!(w.coordinator.passed(&answers).err(), (cut == 1).then_some(Abort::Malformed));
        assert!(held(&w) != before);
        w.salts(&mut Meter::new(n), want).unwrap();
        assert_eq!(held(&w) == before, cut == 1);
    }
}

/// The first signer fails Verdict, and the others pass with the nonces, or the nonces and blocks, that the batch names.
#[test]
fn after_a_failed_verdict_all_drop_what_the_batch_names_and_makes() {
    for ((t, n, f), (carried, lie)) in each(&SLOTS, [(false, 0), (false, 1), (true, 0), (true, 1)]) {
        let mut w = empty((t, n, f));
        w.coordinator.look_ahead = false;
        w.batch(&mut Meter::new(n), Want::Nonces, 2).unwrap();
        if carried {
            w.batch(&mut Meter::new(n), Want::Attempts, 2).unwrap();
            while matches!(w.coordinator.begin(b"", b"m"), Ok(Turn::Send(_))) {}
        }
        let ends =
            run(&mut w, Want::Attempts, 2, &mut |_, _, last, replies| replies[f][0] ^= lie * last as u8);
        let held = |w: &World| w.parties.iter().map(|p| p.held()).collect::<Vec<_>>();
        assert!(ends[f].is_ok() == (lie == 0) && held(&w)[0] == (4, 0, 0) && held(&w)[f + 1] == (6, 0, 2));
        assert_eq!(w.coordinator.free(1).0.len() + w.coordinator.free(2).0.len(), 0);
        match ends.into_iter().collect::<Result<Vec<_>, _>>() {
            Ok(answers) => w.coordinator.passed(&answers).unwrap(),
            Err(_) => w.coordinator.fail(),
        }
        w.salts(&mut Meter::new(n), Want::Attempts).unwrap();
        let kept = [vec![(4, 0, 0); f], vec![(6, 0, 2); t]].concat();
        assert_eq!(held(&w), if lie == 0 { kept } else { vec![(0, 0, 0); n] });
    }
}

#[test]
fn the_coordinator_counts_salts_and_answers_and_waits_for_the_end() {
    for cell in SLOTS {
        let (mut w, n) = (empty(cell), cell.1);
        let salts = w.salts(&mut Meter::new(n), Want::Nonces).unwrap();
        let short = [&salts[..n - 1], &[salts[n - 1][..63].to_vec()]].concat();
        for bad in [salts[..n - 1].to_vec(), [&salts[..], &salts[..1]].concat(), short] {
            assert_eq!(w.coordinator.request(Want::Nonces, 1, &bad), Err(Abort::Malformed));
        }
        assert!(w.coordinator.request(Want::Nonces, 1, &salts).is_ok());
        // A batch that has not ended has made nothing, so no name is listed.
        assert_eq!(w.coordinator.passed(&vec![Vec::new(); n]), Err(Abort::Order));
        assert_eq!(w.coordinator.ask(), vec![Vec::<u8>::new(); n]);
        for count in [n - 1, n + 1, n] {
            assert!(run(&mut w, Want::Nonces, 1, &mut |_, _, _, _| {}).iter().all(Result::is_ok));
            assert_eq!(
                w.coordinator.passed(&vec![Vec::new(); count]).err(),
                (count != n).then_some(Abort::Order)
            );
            assert_eq!(w.coordinator.free(0).0.len(), (count == n) as usize);
        }
    }
}

#[test]
fn pools_count_among_the_held_items() {
    for (cell, pools) in [each(&ALONE, [1]), each(&SLOTS, [0])].concat() {
        let mut w = empty(cell);
        for batches in 1..3 {
            w.batch(&mut Meter::new(cell.1), Want::Kits, 3).unwrap();
            let held = [cell.2 - 1, cell.2].map(|j| w.parties[j].held().1);
            assert_eq!(held, [pools * batches, (3 + pools) * batches]);
        }
    }
}

#[test]
fn a_party_holds_a_bounded_number_of_items() {
    let mut w = empty(SLOTS[0]);
    (0..7).for_each(|_| w.batch(&mut Meter::new(4), Want::Kits, 1024).unwrap());
    // A coordinator that has forgotten these kits asks for more.
    w.coordinator.discard();
    w.batch(&mut Meter::new(4), Want::Kits, MOST_HELD - 7 * 1024 - 8).unwrap();
    w.fill(&mut Meter::new(4), Want::Attempts, [1, 1, 1]).unwrap();
    assert_eq!(w.parties[1].held(), (3, MOST_HELD - 8, 1));
    for (task, fits) in [
        (Task::Kits(4), false),
        (Task::Kits(3), true),
        (Task::Nonces(5, None), false),
        (Task::Nonces(4, None), true),
    ] {
        let ends = join(&mut w, &[1, 2, 3], task);
        assert!(ends[0].is_ok() && ends[1].as_ref().err() == (!fits).then_some(&Abort::Order));
        w.parties.iter_mut().for_each(|p| p.abandon());
    }
    w.batch(&mut Meter::new(4), Want::Nonces, 2).unwrap();
    let nonce = Some(w.coordinator.free(0).0[0]);
    assert_eq!(join(&mut w, &[1, 2, 3], one([nonce, None, None]))[1], Err(Abort::Order));
    w.parties.iter_mut().for_each(|p| p.abandon());
    let kit = w.coordinator.free(0).1[0];
    w.parties[1].salt(&[0; 64], &[&kit.batch[..8], &(kit.index as u16).to_le_bytes()].concat()).unwrap();
    assert!(join(&mut w, &[1, 2, 3], one([nonce, None, None]))[1].is_ok());
}

#[test]
fn a_refused_request_leaves_the_salt() {
    for (t, n, f) in SLOTS {
        let mut w = empty((t, n, f));
        let salts = w.salts(&mut Meter::new(n), Want::Kits).unwrap();
        let request = |task, outsiders: u32| {
            let (kid, body) = (w.parties[0].group().kid, Order { signers: (1 << t) - 1, task }.encode());
            let (salts, all) = (salts.iter().map(|s| s[..].try_into().unwrap()).collect(), set(&w.all));
            Request { kid, setup: w.setup, preparers: all & !outsiders, outsiders, body, salts }.encode()
        };
        let bad = [Task::Nonces(129, None), Task::Kits(1025), Task::Nonces(1, Some([1; 64]))]
            .map(|t| request(t, 0));
        let outside = request(Task::Kits(1), 1 << (n - 1));
        let good = [Task::Nonces(128, None), Task::Kits(1024)].map(|t| request(t, 0));
        for j in 0..2 {
            assert!(bad.iter().all(|b| w.parties[j].join(&[0; 48], b) == Err(Abort::Malformed)));
            assert_eq!(w.parties[j].join(&[0; 48], &outside), Err(Abort::Order));
            assert!(w.parties[j].join(&[0; 48], &good[j]).is_ok());
            assert_eq!(w.parties[j].join(&[0; 48], &good[j]), Err(Abort::Order));
            assert_eq!(w.parties[j].salt(&[0; 64], &[]), Err(Abort::Order));
        }
        let list = |count: usize| w.parties[2].salt(&[0; 64], &vec![0; count]).err();
        assert_eq!(
            [10 * MOST_DROPPED, 10 * MOST_DROPPED + 10, 9].map(list),
            [None, Some(Abort::Malformed), Some(Abort::Malformed)]
        );
    }
}

#[test]
fn a_false_turn_key_set_up_or_salt_leaves_the_salt() {
    for (t, n, f) in SLOTS {
        let mut w = empty((t, n, f));
        w.batch(&mut Meter::new(n), Want::Nonces, 1).unwrap();
        let (salts, nonce) =
            (w.salts(&mut Meter::new(n), Want::Attempts).unwrap(), w.coordinator.free(0).0[0]);
        let request = |turn, change: fn(&mut Request)| {
            let task = Task::Attempts(turn, vec![vec![Some(nonce), None, None]]);
            let (body, all) = (Order { signers: set(&w.signers), task }.encode(), set(&w.all));
            let (kid, salts) =
                (w.parties[0].group().kid, salts.iter().map(|s| s[..].try_into().unwrap()).collect());
            let mut out = Request { kid, setup: w.setup, preparers: all, outsiders: 0, body, salts };
            change(&mut out);
            out.encode()
        };
        let bad = [
            request(t, |_| {}),
            request(0, |r| r.kid[0] ^= 1),
            request(0, |r| r.setup[63] ^= 1),
            request(0, |r| r.salts.rotate_left(1)),
        ];
        let good = request(t - 1, |_| {});
        for (p, b) in w.parties.iter_mut().zip(bad.iter().cycle()) {
            assert_eq!((p.join(&[0; 48], b), p.used().0), (Err(Abort::Order), 0));
            assert!(p.join(&[0; 48], &good).is_ok());
        }
    }
}

#[test]
fn a_failed_step_or_verdict_drops_the_named_items_at_once() {
    for ((t, n, f), at) in each(&SLOTS, [None, Some(false), Some(true)]) {
        let mut w = empty((t, n, f));
        w.batch(&mut Meter::new(n), Want::Nonces, 2).unwrap();
        let ends = run(&mut w, Want::Attempts, 1, &mut |_, round, last, replies| match at {
            Some(true) if last => replies[f][0] ^= 1,
            Some(false) if round == 2 => drop(replies[f].pop()),
            _ => {}
        });
        assert_eq!(ends[f].is_ok(), at.is_none());
        assert_eq!(w.parties[f].held(), if at.is_none() { (4, 0, 1) } else { (1, 0, 0) });
        assert_eq!(w.parties[f].used(), (1, 0));
    }
}

#[test]
fn an_odd_square_stops_a_batch_in_its_first_round() {
    let cases = [(Want::Nonces, 1, (1, 2)), (Want::Nonces, 2, (65, 80)), (Want::Kits, 1, (1, 2))];
    for (cell, (want, bit, (from, to))) in each(&[SLOTS, ALONE].concat(), cases) {
        let (mut w, mut reached, rounds) = (empty(cell), 0, from..to);
        if want == Want::Nonces && ALONE.contains(&cell) {
            w.batch(&mut Meter::new(cell.1), Want::Kits, 4).unwrap();
        }
        let ends = run(&mut w, want, 2, &mut |_, round, _, replies| {
            reached = round;
            replies.iter_mut().for_each(|r| r[0] ^= bit * (round == 1) as u8)
        });
        assert!(ends.iter().all(|e| *e == Err(Abort::Test)) && rounds.contains(&reached), "{reached}");
    }
}

/// Where the squares of a slot begin in a reply, with one item in each slot.
fn first_square(w: &World, want: Want, slot: usize) -> usize {
    let (p, s, all, count) = (w.parties[0].group().profile, set(&w.signers), set(&w.all), w.terms.slots);
    let (square, plan) = if want == Want::Kits {
        let (layout, plan) = kits::Layout::new(&p, &w.terms, s, all, count).unwrap();
        (layout.slots[slot].lifted[0].1, plan)
    } else {
        let (layout, plan) = nonces::Layout::new(&Limits::new(&p), &w.terms, s, all, count).unwrap();
        (layout.slots[slot].lifted[0].1, plan)
    };
    plan.reply_at(plan.place_of_public(square), 0).start
}

/// The odd reply lies under the second square, a middle one or the sign, in the slot before the last.
#[test]
fn an_odd_square_at_any_place_stops_a_batch() {
    let places = [
        (Want::Nonces, 2720),
        (Want::Nonces, 7680),
        (Want::Nonces, 12000),
        (Want::Kits, 6),
        (Want::Kits, 16),
    ];
    for ((cell, (want, at)), bit) in each(&SLOTS, places).into_iter().flat_map(|x| [(x, 1), (x, 0)]) {
        let (mut w, mut reached) = (empty(cell), 0);
        let (slots, at) = (w.terms.slots, at + first_square(&w, want, w.terms.slots - 2));
        let ends = run(&mut w, want, slots, &mut |_, round, _, replies| {
            reached = round;
            replies.iter_mut().filter(|_| round == 1).for_each(|r| r[at] ^= bit)
        });
        assert!(ends.iter().all(|e| e.as_ref().err() == (bit == 1).then_some(&Abort::Test)));
        assert_eq!(reached == 1, bit == 1);
    }
}

/// The low bit, or the bit above it, of the first or the last value of one square.
#[test]
fn each_square_of_each_slot_is_tested_in_the_first_round() {
    for cell in SLOTS {
        let w = empty(cell);
        let (limits, slots) = (Limits::new(&w.parties[0].group().profile), cell.2 + 1);
        let (layout, plan) =
            nonces::Layout::new(&limits, &w.terms, set(&w.signers), set(&w.all), slots + 1).unwrap();
        assert_eq!(layout.slots.len(), slots);
        for (s, i, last) in (0..12 * slots).map(|x| (x / 12, x / 2 % 6, x % 2)) {
            let ((rho, square), n) = (layout.slots[s].lifted[i], 17 - i % 5);
            let start = plan.reply_at(plan.place_of_public(square), 0).start;
            let at = 8 * start + n * last * (plan.count(rho) - 1);
            for bit in 0..1 + (i == 5 && last == 1) as usize {
                let (mut w, mut reached) = (empty(cell), 0);
                let ends = run(&mut w, Want::Nonces, slots + 1, &mut |_, round, _, replies| {
                    reached = round;
                    replies
                        .iter_mut()
                        .filter(|_| round == 1)
                        .for_each(|r| r[(at + bit) / 8] ^= 1 << ((at + bit) % 8))
                });
                let refused = ends.iter().all(|e| *e == Err(Abort::Test));
                assert!(refused && (reached == 1) == (bit == 0), "{s} {i}");
            }
        }
    }
}

#[test]
fn a_false_check_fails_the_batch_in_work() {
    for (cell, lie) in each(&ALONE, [0, 1]) {
        let (mut w, j) = (world(cell, "check", 0), cell.2);
        let (mut entries, a) = (until(&mut w, b"m", 3).unwrap(), approval(&w, b"m"));
        let at = entries[0].len() - 11;
        entries[0][at] ^= lie;
        let ends = run(&mut w, Want::Kits, 4, &mut |w, round, _, _| {
            if round == 2 {
                assert_eq!(w.parties[j].sign(&a, &entries[0]).err(), (lie == 1).then_some(Abort::Test));
            }
        });
        assert_eq!(ends[j].as_ref().err(), (lie == 1).then_some(&Abort::Order));
        assert_eq!(w.parties[j].held() == (0, 0, 0), lie == 1);
    }
}

#[test]
fn the_last_step_closes_the_attempt() {
    for (cell, (last, reply)) in [each(&SLOTS, [(3, 0)]), each(&ALONE, [(4, answer::OPEN)])].concat() {
        let mut w = world(cell, "last", 0);
        let mut entries = until(&mut w, b"m", 3).unwrap();
        let (of, j, a) = (w.coordinator.current().unwrap().0, w.signers[0], approval(&w, b"m"));
        if last == 4 {
            let sent = answers(&mut w, b"m", &entries).unwrap();
            let Ok(Turn::Send(next)) = w.coordinator.round(&sent) else { panic!() };
            entries = next;
        }
        let open = w.parties[j].held().2;
        assert!(w.parties[j].sign(&a, &entries[0]).is_ok());
        assert!(w.parties[j].held().2 == open - 1 && w.parties[j].used().1 == 1);
        let again = [entry(REPLY, of), vec![0; reply], entry(NEXT, of)].concat();
        for bytes in [again, entries[0].clone(), entry(NEXT, of), entry(START, of)] {
            assert_eq!(w.parties[j].sign(&a, &bytes), Err(Abort::Order));
        }
    }
}

#[test]
fn withdraw_and_each_refusal_close_the_attempts_in_flight() {
    for cell in [SLOTS, ALONE].concat() {
        for end in 0..4 {
            let mut w = world(cell, "close", 0);
            let (entries, j, a) = (until(&mut w, b"m", 1).unwrap(), w.signers[0], approval(&w, b"m"));
            let mut group = w.parties[0].group().clone();
            group.kid[0] ^= 1;
            match end {
                1 => w.parties[j].withdraw(),
                2 => assert_eq!(w.parties[j].sign(&a, &[CLOSE + 1; 10]), Err(Abort::Malformed)),
                3 => {
                    let other = Approval::new(&group, set(&w.signers), b"", b"m").unwrap();
                    assert_eq!(w.parties[j].sign(&other, &[]), Err(Abort::Order))
                }
                _ => assert_eq!(w.parties[j].sign(&a, &[]), Ok(Vec::new())),
            }
            assert_eq!(w.parties[j].sign(&a, &entries[0]).err(), (end > 0).then_some(Abort::Order));
            let ready = w.coordinator.ready()[0].0;
            assert!(w.parties[j].sign(&a, &entry(START, ready)).is_ok());
        }
    }
}

#[test]
fn a_message_has_at_most_256_entries() {
    let mut w = empty(SLOTS[0]);
    let a = approval(&w, b"m");
    let mut end = |count| w.parties[1].sign(&a, &entry(CLOSE, ([0; 64], 0)).repeat(count)).err();
    assert_eq!([end(MOST_ENTRIES), end(MOST_ENTRIES + 1)], [None, Some(Abort::Malformed)]);
    // An entry past the limit is not carried out, so its attempt stays ready.
    let mut w = world(SLOTS[0], "entries", 0);
    let (a, start) = (approval(&w, b"m"), entry(START, w.coordinator.ready()[0].0));
    let many = [entry(CLOSE, ([0; 64], 0)).repeat(MOST_ENTRIES), start.clone()].concat();
    assert!(w.parties[1].sign(&a, &many) == Err(Abort::Malformed) && w.parties[1].sign(&a, &start).is_ok());
}

#[test]
fn a_malformed_sum_of_tags_skips_no_check() {
    for cell in ALONE {
        let (mut w, j) = (world(cell, "tags", 0), cell.2);
        let (entries, a) = (until(&mut w, b"m", 3).unwrap(), approval(&w, b"m"));
        let (p, of, mut bent) =
            (w.parties[0].group().profile, w.coordinator.current().unwrap().0, entries[0].clone());
        bent[10 + Limits::new(&p).reply_bytes(&p.parts(set(&w.signers)), 2) + 31] |= 0x80;
        assert_eq!(w.parties[j].sign(&a, &bent), Err(Abort::Malformed));
        assert_eq!(w.parties[j].sign(&a, &entry(NEXT, of)), Err(Abort::Order));
        assert!(w.parties[j + 1].sign(&a, &entries[1]).is_ok());
    }
}

#[test]
fn two_equal_changes_fail_the_check() {
    for cell in ALONE {
        let (mut w, j) = (world(cell, "tags", 0), cell.2);
        let (mut entries, a) = (until(&mut w, b"m", 3).unwrap(), approval(&w, b"m"));
        let (p, mut bent) = (w.parties[0].group().profile, Vec::new());
        let at = 10 + Limits::new(&p).reply_bytes(&p.parts(set(&w.signers)), 2);
        let mut sum = seed_engine::wire::take_f(&entries[0][at..at + 32]).unwrap();
        (0..2).for_each(|i| sum.0[i] = mldsa::ring::add(sum.0[i], 1));
        seed_engine::wire::put_f(&mut bent, &sum);
        entries[0][at..at + 32].copy_from_slice(&bent);
        assert_eq!(w.parties[j].sign(&a, &entries[0]), Err(Abort::Test));
    }
}

#[test]
fn the_fill_bits_of_a_top_are_zero() {
    let p = Profile::row(5, 5, 2, 1).unwrap();
    let mut w = World::dealt(&p, Long::Aes, Seeds::Fixed("fill"));
    w.fill(&mut Meter::new(5), Want::Attempts, [1, 1, 1]).unwrap();
    let start = entry(START, w.coordinator.ready()[0].0);
    for (j, top) in answers(&mut w, b"m", &vec![start; 5]).unwrap().iter().enumerate() {
        let mut at = 0;
        for (_, len, _) in p.parts(31).into_iter().filter(|b| b.2 >> j & 1 == 1) {
            assert!(seed_engine::wire::take_bits(&top[at..at + (4 * len).div_ceil(8)], 4 * len).is_ok());
            at += (4 * len).div_ceil(8);
        }
    }
}

#[test]
fn each_joined_batch_counts_whatever_its_kind_and_end() {
    let mut w = empty(ALONE[0]);
    let counts = |w: &World| w.parties.iter().map(|p| p.batches()).collect::<Vec<_>>();
    assert_eq!(counts(&w), [0; 3]);
    for (i, want) in [Want::Kits, Want::Nonces, Want::Attempts].into_iter().enumerate() {
        for at_verdict in [false, true] {
            let ends = run(&mut w, want, 1, &mut |_, round, last, replies| {
                if if at_verdict { last } else { round == 1 } {
                    replies.iter_mut().for_each(|r| r.push(0));
                }
            });
            assert!(ends.iter().all(|e| e.is_err()));
            assert_eq!(counts(&w), [3 * i as u64 + 1 + at_verdict as u64; 3]);
            w.coordinator.fail();
        }
        w.batch(&mut Meter::new(3), want, [3, 3, 1][i]).unwrap();
        assert_eq!(counts(&w), [3 * i as u64 + 3; 3]);
    }
    // A refused request does not count, and discard keeps the count.
    w.parties[0].salt(&[1; 64], &[]).unwrap();
    assert!(w.parties[0].join(&[2; 48], &[]).is_err());
    w.parties[0].discard();
    assert_eq!(counts(&w), [9; 3]);
}
