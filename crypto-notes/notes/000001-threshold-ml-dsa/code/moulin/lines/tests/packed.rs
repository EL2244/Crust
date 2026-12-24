//! Packed batches of lines: honest runs against the definition in the clear, and false values with honest twins.
#[path = "../support/run.rs"]
mod run;

use std::sync::Mutex;

use harness::seed::Seeds;
use harness::{Meter, Phase};
use moulin_core::dist::{COORDINATES, THRESHOLDS};
use moulin_core::field::{Fp, P};
use moulin_core::ntt::inverse_each;
use moulin_core::secret::Secret;
use moulin_core::shamir::Fit;
use moulin_lines::clear::{Signs, nonces};
use moulin_lines::packed::{Packed, admit, ask, left, read_task, start_unsealed, task};
use moulin_lines::paley::Paley;
use moulin_lines::sealed::{Preparing, start_packed as start};
use moulin_lines::signs::expand;
use moulin_lines::suite::{Accepted, Of35, SUITE_18, SUITE_35, Suite};
use moulin_majority::channel::Message;
use moulin_majority::coins::COIN_BITS;
use moulin_majority::committee::{Committee, KEY, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Online, Turn};
use moulin_majority::prepare::{Early, Outputs, Prepare, Program};
use moulin_majority::sealed::{Source, Stop, sealed_task};
use moulin_majority::wire::Landed;
use moulin_majority::{Abort, key_file};
use run::{SMALL, Small, Starts};

/// Tests that share the notes below run in turn.
static TURN: Mutex<()> = Mutex::new(());
/// The points of the sources by place, the roots, the session and the pieces.
type Seen = (Vec<(usize, Vec<Fp>)>, Vec<Fp>, Vec<u8>, Vec<u8>);
static SEEN: Mutex<Seen> = Mutex::new((Vec::new(), Vec::new(), Vec::new(), Vec::new()));
/// A lie that is yet to be told: the place, the round, the field, and the byte from the start or the end.
static LIE: Mutex<Option<(usize, usize, usize, isize)>> = Mutex::new(None);
/// The entry that held the last lie.
static TOLD: Mutex<Vec<u8>> = Mutex::new(Vec::new());

/// The program, with notes, and with one lie. The lie is told once, so the replay runs the honest program.
struct Spy<A>(Packed<A>);

impl<A: Accepted> Program for Spy<A> {
    fn new(task: &Task) -> Self {
        Self(Packed::new(task))
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (mut out, mut seen, mut lie) =
            (self.0.step(e, landed)?, SEEN.lock().unwrap(), LIE.lock().unwrap());
        if e.ch.round == 4 && e.ch.is_party() {
            seen.0.push((e.ch.me, self.0.sources().0.to_vec()));
            seen.1 = landed.values(3, 0);
        } else if e.ch.round == 5 {
            let pieces = e.ch.group.rounders().into_iter().flat_map(|d| landed.entry(4, d).to_vec());
            (seen.2, seen.3) = (e.ch.session.to_vec(), pieces.collect());
        } else if e.ch.round == 11 && e.ch.is_party() {
            assert_eq!(
                self.0.sources().1,
                24,
                "each mask has served once, and the check's own values are left"
            );
        }
        if let Some((_, _, field, byte)) = lie.take_if(|lie| lie.0 == e.ch.me && lie.1 == e.ch.round) {
            let entry = &mut out.as_mut().expect("a message").1[field];
            let at = byte.rem_euclid(entry.len() as isize) as usize;
            entry[at] ^= 16;
            *TOLD.lock().unwrap() = entry.to_vec();
        }
        Ok(out)
    }

    fn outputs(self) -> Outputs {
        self.0.outputs()
    }
}

impl<A: Accepted + Send> Starts for Spy<A> {}

fn keyed(t: usize, n: usize) -> (run::majority::World, Shared) {
    let mut world = run::majority::World::new(n, Seeds::Run(12));
    let committee = world.committee(t, 0, n);
    let shared = world.keygen(&mut Meter::new(n), &committee, 0).ok().unwrap();
    (world, shared)
}

fn all(n: usize) -> Vec<u8> {
    Vec::from_iter(1..=n as u8)
}

/// E + r from the signs of one hidden coin, or none if both candidates miss the range.
fn noise_and_mask(signs: &[i8], thresholds: &[u64; 13]) -> Option<u64> {
    let number =
        |from: usize, count: usize| (0..count).map(|j| ((1 + signs[from + j]) as u64 / 2) << j).sum::<u64>();
    let high =
        (0..13).filter(|&u| number(46 * THRESHOLDS[u].0, 46) < thresholds[u]).map(|u| 1 << THRESHOLDS[u].2);
    let noise = high.sum::<u64>() + (0..4).map(|j| number(552 + 31 * j, 31)).sum::<u64>();
    [number(676, 44), number(720, 44)].into_iter().find(|&r| r < P).map(|r| (noise + r) % P)
}

/// The weights that give the value at x from the points of parties 1 to n.
fn lagrange(n: usize, x: i64) -> Vec<Fp> {
    let weight = |a: i64| {
        let others = (1..=n as i64).filter(|&b| b != a);
        others.fold(Fp::from_i64(1), |w, b| w * Fp::from_i64(x - b) * Fp::from_i64(a - b).inv())
    };
    (1..=n as i64).map(weight).collect()
}

/// Each block holds the nonces and coins of the definition, on its own secret and public signs.
fn honest<A: Accepted + Send>(n: usize, k: usize, most: usize) -> (usize, usize) {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter, suite) = (keyed(3, n), Meter::new(n), &A::SUITE);
    let (profile, task) = (&suite.profile, task(&shared, &all(n), suite, k, 3).unwrap());
    *SEEN.lock().unwrap() = Default::default();
    let made = run::prepare_on::<Spy<A>>(&mut world, &mut meter, &shared, suite, task, 0);
    let (task, mut batch) = made.ok().unwrap();
    assert_eq!(meter.of(Phase::Offline).rounds, 20);
    let (mut points, roots, session, pieces) = std::mem::take(&mut *SEEN.lock().unwrap());
    points.sort_by_key(|row| row.0);
    let (paley, open) =
        (Paley::new(profile.lines()), |rows: Vec<Fp>| Fit::at_zero(&[1, 2, 3], 1).open(&rows).unwrap());
    for s in 0..k {
        let weights = lagrange(n, if s == 0 { 0 } else { 128 + s as i64 });
        let sign = |j: usize| {
            let source = (0..n).fold(Fp::from_i64(0), |sum, i| sum + weights[i] * points[i].1[j]);
            if source == roots[k * j + s] { 1 } else { -((source == -roots[k * j + s]) as i8) }
        };
        let signs = Vec::from_iter((0..points[0].1.len()).map(sign));
        assert!(signs.iter().all(|s| s * s == 1));
        let public = |slot: usize| expand(profile, &session, &[&pieces[..], &[slot as u8]].concat());
        let mut clear = Signs { secret: signs[..profile.signs()].to_vec(), public: public(s) };
        let due = nonces(profile, &paley, &clear);
        clear.public = public((s + 1) % k);
        let other = nonces(profile, &paley, &clear);
        for g in 0..profile.attempts {
            let coin = &signs[profile.signs() + COIN_BITS * g..][..COIN_BITS];
            let held = Vec::from_iter(
                world.nodes[..3]
                    .iter()
                    .map(|node| &node.batch.as_ref().unwrap().attempts[profile.attempts * s + g]),
            );
            let Some(sum) = noise_and_mask(coin, &suite.thresholds) else {
                assert!(held.iter().all(|attempt| attempt.is_none()));
                continue;
            };
            let held = Vec::from_iter(held.into_iter().flatten());
            let mut nonce = open(held.iter().flat_map(|a| a.statistic[..COORDINATES].to_vec()).collect());
            inverse_each(&mut nonce);
            let nonce = Vec::from_iter(nonce.iter().map(|x| x.centred()));
            assert_eq!(nonce, due[COORDINATES * g..COORDINATES * (g + 1)]);
            assert_eq!(open(held.iter().map(|a| a.coin[0]).collect())[0].value(), sum);
            // Control: the public signs of another slot give another nonce.
            assert_ne!(nonce, other[COORDINATES * g..COORDINATES * (g + 1)]);
        }
    }
    assert!(world.nodes[3..].iter().all(|node| node.batch.is_none()), "helpers keep nothing");
    if task.attempts > 256 {
        // The calls of moulin-majority name no block. The phases below, on one block each, are the twin.
        let node = &mut world.nodes[0];
        let (party, share) = (node.batch.as_mut().unwrap(), node.share.as_ref().unwrap());
        let (first, file) = ([left(party, suite, 0)[0]], key_file::report(&shared, &[]));
        let plain = batch.request(&first, b"\0\0m", &[]);
        assert_eq!(party.sign(&plain, b"\0\0m").err(), Some(Abort::Task));
        let filed = batch.request(&first, &key_file::message(&file), &[]);
        assert_eq!(key_file::sign(party, share, &[], &filed).err(), Some(Abort::Task));
        assert_eq!(Online::start(&mut batch, &all(n), &first, b"\0\0m").err(), Some(Abort::Task));
        assert_eq!(key_file::ask(&mut batch, &all(n), &first, &file).err(), Some(Abort::Task));
    }
    run::spend_packed(&mut world, &mut meter, &shared, suite, &task, &mut batch, most)
        .ok()
        .expect("honest parties")
}

#[test]
fn small_batches_follow_the_definition() {
    for (n, k) in [(5, 2), (7, 3), (9, 4)] {
        let (spent, signed) = honest::<Small>(n, k, 4);
        assert!(spent == 4 * k && signed > 0);
    }
}

#[test]
fn two_blocks_of_35_directions_follow_the_definition() {
    assert_eq!(honest::<Of35>(5, 2, 3).1, 6);
}

/// The batch's rounds less one (a disclosure is a round), or None if it passed. Findings must name the liar.
fn lie(lie: Option<(usize, usize, usize, isize)>) -> Option<u64> {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(3, 7), Meter::new(7));
    *LIE.lock().unwrap() = lie;
    let task = task(&shared, &all(7), &SMALL, 3, 3).unwrap();
    let ran = run::prepare_on::<Spy<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
    assert!(LIE.lock().unwrap().is_none(), "the lie was told");
    let found = ran.err()?;
    let liar = lie.expect("an honest batch passes").0 as u8 + 1;
    assert_eq!((found.cheaters, found.disputes, found.silent), (vec![liar], vec![], vec![]));
    Some(meter.of(Phase::Offline).rounds - 1)
}

#[test]
fn false_values_end_the_batch_and_name_their_sender() {
    assert_eq!(lie(None), None);
    let long = 11 * SMALL.profile.lines() as isize / 2;
    // A signer and a helper: an outer sign, the cover of a nonce, both factors, an entry, a nonce and a kept value.
    for place in [1, 5] {
        for (round, field, byte) in
            [(4, 0, 0), (4, 3, 0), (5, 0, 0), (5, 0, long + 11), (6, 0, 0), (7, 0, 0), (8, 1, 0), (11, 0, -6)]
        {
            assert_eq!(lie(Some((place, round, field, byte))), Some(17), "round {round}, field {field}");
        }
        // A correction of the deal or a square shows at once if a slot holds no square, and else in the check.
        for (round, byte) in [(2, 0), (3, 0), (3, 11), (3, 22)] {
            assert!(matches!(lie(Some((place, round, 0, byte))), Some(3 | 17)), "round {round}");
        }
    }
    // The five lists of the last step, each of which must fit its degree.
    for byte in [0, 88, 132, 264, 308] {
        assert_eq!(lie(Some((1, 17, 0, byte))), Some(17), "the last list at byte {byte}");
    }
    assert_eq!(
        lie(Some((5, 17, 0, 0))),
        Some(17),
        "the last list at a party whose point the last test does not read"
    );
    assert_eq!(lie(Some((1, 8, 0, 0))), Some(17), "a correlation");
    assert_eq!(lie(Some((1, 4, 4, 0))), Some(3), "a piece, named with no disclosure");
    assert_eq!(lie(Some((1, 2, 1, 0))), Some(3), "a binding hash");
    assert_eq!(lie(Some((1, 2, 1, -1))), Some(3), "the last byte of a binding hash");
}

/// Whether any party keeps a batch, when the replies to this round reach these machines with one bit changed. The
/// sealed layer is off, since it would end the batch on any such change.
fn false_reply(round: usize, only: Option<usize>, byte: isize) -> bool {
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    world.sealed = false;
    meter.tamper(move |hop, mut message| {
        if !hop.from_party && hop.step == round && only.is_none_or(|j| j == hop.party) {
            let at = byte.rem_euclid(message.len() as isize) as usize;
            message[at] ^= 16;
        }
        Some(message)
    });
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let _ = run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
    world.nodes.iter().any(|node| node.batch.is_some())
}

/// Contents start at byte 4. Replies 3 and 7 start with the roots and the nonces, and reply 5 holds returned points.
#[test]
fn a_false_word_of_the_coordinator_leaves_no_batch() {
    assert!(false_reply(99, None, 0));
    for (round, only, byte) in
        [(3, None, 4), (3, Some(4), 4), (7, None, 4), (5, Some(1), 4), (5, Some(4), -6)]
    {
        assert!(!false_reply(round, only, byte), "reply {round}");
    }
}

#[test]
fn a_task_names_its_suite_and_its_shape() {
    let (world, shared) = keyed(3, 5);
    let (bytes, share) =
        (task(&shared, &all(5), &SUITE_35, 2, 3).unwrap().write(), world.nodes[0].share.as_ref().unwrap());
    assert!(
        read_task(&bytes, &shared, &SUITE_35).is_some() && read_task(&bytes, &shared, &SUITE_18).is_none()
    );
    assert!(
        start_unsealed::<Of35>(share, &bytes, &[1; 64], [5, 2]).is_ok()
            && start_unsealed::<Small>(share, &bytes, &[1; 64], [5, 2]).is_err()
    );
    assert!(
        task(&shared, &all(5), &SUITE_35, 3, 3).is_none()
            && task(&shared, &all(5), &SUITE_35, 0, 0).is_none()
    );
    assert!(moulin_lines::batch::read_task(&bytes, &shared, &SUITE_35).is_none());
}

/// A set of 35 at f = 1 has room for 17 slots, so the cap alone refuses them, also on a task formed by hand.
#[test]
fn no_call_takes_17_slots() {
    let (mut world, mut shared) = keyed(3, 5);
    shared.committee = run::majority::World::new(35, Seeds::Run(12)).committee(3, 0, 35);
    let mut share = world.nodes[0].share.take().unwrap();
    (share.public, share.pair_keys) = (shared.clone(), Secret::new(vec![1; KEY * 35]));
    let by_hand = |k| {
        let (mut made, like) = (
            Task::sized(&shared, &all(35), 4, k, 3).unwrap(),
            task(&shared, &all(35), &SMALL, 2, 3).unwrap(),
        );
        (made.attempts, made.audits, made.params) = (4 * k, k, like.params);
        made.parts[0] = like.parts[0].clone();
        made.parts.push(like.parts[8].clone());
        made
    };
    assert_eq!(task(&shared, &all(35), &SMALL, 16, 3).unwrap().write(), by_hand(16).write(), "the twin");
    assert!(task(&shared, &all(35), &SMALL, 17, 3).is_none());
    for (k, taken) in [(16, true), (17, false)] {
        assert_eq!(admit(&share, &by_hand(k).write(), &SMALL, [35, 17]).is_ok(), taken);
        let mut desk = Preparing::<Packed<Small>>::start(&shared, by_hand(k), &SMALL, [[1; 64]; 2], false).0;
        let ended =
            matches!(desk.round(&vec![None; 35]), Err(Stop::Failed(Failure::Abort(Abort::OutOfTurn))));
        assert_eq!(ended, !taken);
    }
}

/// Equal numbers in two blocks are two attempts under two requests, and each serves once.
#[test]
fn a_request_names_its_block() {
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let made = run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
    let (batch, party) = (&mut made.ok().unwrap().1, world.nodes[0].batch.as_mut().unwrap());
    let request = ask(batch, &SMALL, &all(5), 1, &[2], b"\0\0m").ok().unwrap().1;
    assert_eq!((left(batch, &SMALL, 0), left(batch, &SMALL, 1)), (vec![0, 1, 2, 3], vec![0, 1, 3]));
    assert!(moulin_lines::packed::sign(party, &SMALL, 0, &request, b"\0\0m").is_err());
    assert!(moulin_lines::packed::sign(party, &SMALL, 1, &request, b"\0\0n").is_err());
    assert!(moulin_lines::packed::sign(party, &SMALL, 1, &request, b"\0\0m").is_ok());
    assert!(moulin_lines::packed::sign(party, &SMALL, 1, &request, b"\0\0m").is_err());
    assert!(ask(batch, &SMALL, &all(5), 2, &[0], b"\0\0m").is_err());
    let other = Suite { params: SUITE_35.params, ..SMALL };
    assert!(left(batch, &other, 0).is_empty(), "the suite must be that of the batch");
}

/// Under a set that lacks a holder, an honest complaint on that holder would name its maker.
#[test]
fn a_request_needs_the_own_batch_and_each_holder_in_the_set() {
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let made = run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
    let (batch, party) = (&mut made.ok().unwrap().1, world.nodes[0].batch.as_mut().unwrap());
    let holders = batch.ch.group.old.clone();
    for &gone in &holders {
        let stale: Vec<u8> = all(5).into_iter().filter(|&i| i != gone).collect();
        assert_eq!(ask(batch, &SMALL, &stale, 0, &[0], b"\0\0m").err(), Some(Abort::Task), "without {gone}");
    }
    assert_eq!(ask(party, &SMALL, &all(5), 0, &[0], b"\0\0m").err(), Some(Abort::Task));
    assert_eq!(
        (left(batch, &SMALL, 0).len(), left(party, &SMALL, 0).len()),
        (4, 4),
        "a refusal spends nothing"
    );
    let mut online = ask(batch, &SMALL, &all(5), 0, &[0], b"\0\0m").ok().unwrap().0;
    let mut messages = vec![None; holders.len()];
    messages[0] = Some(vec![holders[1]]);
    let Err(Failure::Found(found)) = online.round(batch, &messages) else {
        panic!("a complaint ends the phase")
    };
    assert!(found.cheaters.is_empty() && found.disputes.len() == 1, "the twin: a dispute, and no name");
}

/// The layout of a packed batch comes from the suite, so a coordinator takes no round under another one.
#[test]
fn a_coordinator_takes_no_round_under_another_suite() {
    let (_, shared) = keyed(3, 5);
    for sealed in [false, true] {
        let first = |suite: &Suite| {
            let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
            let mut desk = Preparing::<Packed<Small>>::start(&shared, task, suite, [[1; 64]; 2], sealed).0;
            matches!(desk.round(&vec![None; 5]), Err(Stop::Failed(Failure::Abort(Abort::OutOfTurn))))
        };
        assert!(first(&SUITE_18) && first(&SUITE_35) && !first(&SMALL), "sealed {sealed}");
    }
}

/// A root of 0 would make a sign of 0, so all parties stop at once.
#[test]
fn a_root_of_zero_ends_the_batch_in_round_4() {
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    meter.tamper(|hop, mut message| {
        if !hop.from_party && hop.step == 3 {
            message[4..15].fill(0);
        }
        Some(message)
    });
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let found =
        run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0).err().unwrap();
    assert_eq!((found.silent, meter.of(Phase::Offline).rounds), (all(5), 4));
}

/// The answer of party 1 to reply 1, where it runs the suite A on a task under the small suite.
fn second_message<A: Accepted>() -> Result<(), Abort> {
    let (world, shared) = keyed(3, 5);
    let (share, task) = (
        |j: u8| world.nodes[j as usize - 1].share.as_ref().unwrap(),
        task(&shared, &all(5), &SMALL, 2, 3).unwrap(),
    );
    let one = |j| Some(Prepare::<Packed<Small>>::start_on(share(j), task.clone(), &[j; 64]).unwrap().1);
    let first = Vec::from_iter(all(5).into_iter().map(one));
    let (mut party, _) = Prepare::<Packed<A>>::start_on(share(1), task.clone(), &[1; 64]).unwrap();
    let mut coordinator = Preparing::<Packed<Small>>::start(&shared, task, &SMALL, [[0; 64]; 2], false).0;
    let Ok(Turn::Reply(reply)) = coordinator.round(&first) else { panic!("the coordinator replies") };
    party.round(&reply.to(0)).map(|_| ())
}

#[test]
fn a_program_refuses_a_task_of_another_suite() {
    assert!(second_message::<Small>().is_ok());
    assert!(matches!(second_message::<Of35>(), Err(Abort::Task)));
}

/// Honest runs with a holder that does not round, with spare parties, and at f = 3.
#[test]
fn other_shapes_sign() {
    for (t, n, k) in [(4, 7, 2), (4, 6, 2), (7, 9, 2)] {
        let ((mut world, shared), mut meter) = (keyed(t, n), Meter::new(n));
        let task = task(&shared, &all(n), &SMALL, k, t).unwrap();
        let made = run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
        let (task, mut batch) = made.ok().unwrap();
        let spent = run::spend_packed(&mut world, &mut meter, &shared, &SMALL, &task, &mut batch, 4);
        assert!(spent.ok().unwrap().1 > 0);
    }
}

/// The caller bounds the set and the slots, and a share must be majority Moulin's own, with its pair keys.
#[test]
fn start_refuses_large_tasks_and_foreign_shares() {
    let (mut world, shared) = keyed(3, 5);
    let (inner, mut share) =
        (task(&shared, &all(5), &SMALL, 2, 3).unwrap(), world.nodes[0].share.take().unwrap());
    let (bytes, source) = (sealed_task(inner.clone()).write(), Source::new(&[1; 64], &[2; 64], 0));
    let starts = |share: &Share, most| start::<Small>(share, &bytes, &source, most).is_ok();
    assert!(starts(&share, [5, 2]) && !starts(&share, [4, 2]) && !starts(&share, [5, 1]));
    // Neither form takes the task of the other.
    assert!(start::<Small>(&share, &inner.write(), &source, [5, 2]).is_err());
    assert!(start_unsealed::<Small>(&share, &bytes, &[1; 64], [5, 2]).is_err());
    let (mut foreign, mut form) = (shared.clone(), shared.committee.form().clone());
    foreign.committee = Committee::with(shared.committee.bytes(), form.clone()).unwrap();
    assert!(task(&foreign, &all(5), &SMALL, 2, 3).is_some());
    form.version = b"another".to_vec();
    foreign.committee = Committee::with(shared.committee.bytes(), form).unwrap();
    assert!(task(&foreign, &all(5), &SMALL, 2, 3).is_none());
    share.pair_keys.clear();
    assert!(!starts(&share, [5, 2]));
}

/// A coordinator that shows another piece, as one that colludes with a dealer would, stops each party in round 5.
#[test]
fn each_party_tests_the_pieces() {
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    meter.tamper(|hop, mut message| {
        if !hop.from_party && hop.step == 4 && hop.party != 1 {
            message[4 + 64] ^= 1;
        }
        Some(message)
    });
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let found =
        run::prepare_on::<Packed<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0).err().unwrap();
    assert_eq!((found.silent, meter.of(Phase::Offline).rounds), (vec![1, 3, 4, 5], 5));
    assert!([0, 2, 3, 4].iter().all(|&i| world.nodes[i].aborted == Some(Abort::Inconsistent)));
}

/// All parties hold a hash of party 2 that is false in its last byte alone, while the coordinator holds the true one.
#[test]
fn each_party_reads_the_whole_hash() {
    let _turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    let ((mut world, shared), mut meter) = (keyed(3, 5), Meter::new(5));
    world.sealed = false;
    *LIE.lock().unwrap() = Some((1, 2, 1, -1));
    meter.tamper(|hop, mut message| {
        if (hop.from_party, hop.party, hop.step) == (true, 1, 1) || (hop.from_party, hop.step) == (false, 2) {
            run::flip_after(&mut message, &TOLD.lock().unwrap()[..191], 16);
        }
        Some(message)
    });
    let task = task(&shared, &all(5), &SMALL, 2, 3).unwrap();
    let ran = run::prepare_on::<Spy<Small>>(&mut world, &mut meter, &shared, &SMALL, task, 0);
    assert!(ran.is_err() && world.nodes.iter().all(|node| node.aborted == Some(Abort::Inconsistent)));
    assert_eq!(meter.of(Phase::Offline).rounds, 5);
}
