//! Helped Moulin as built, with the sealed layer on: how cheaters, or helpers that leave, stop signing unidentified.
//! The coordinator is honest. Each play has a control in which one premise of the stall is missing.
#![allow(clippy::result_large_err)]
#[path = "../../../moulin/helped/support/run.rs"]
mod run;

use attacks_moulin_helped::{forges, true_s1};
use harness::seed::Seeds;
use harness::{Hop, Meter, Phase, stock};
use moulin_core::pack::Vector;
use moulin_helped::committee::{batch, pick_signers};
use moulin_helped::coordinator::Fallback;
use moulin_helped::deposit::{SHORT, term_counts};
use moulin_majority::committee::Shared;
use moulin_majority::key_file::{read_on, write};
use moulin_majority::sealed::{HASH, MARK, ZEROS};
use moulin_majority::select::{Findings, Selector};
use moulin_majority::wire::TAG;
use run::{World, framed, selector};
use std::cell::Cell;
use std::rc::Rc;

/// The steps of a batch in which the key enters and the helpers deposit.
const ENTRY: usize = 17;
const DEPOSIT: usize = 19;

fn keyed(t: usize, f: usize, n: usize, machines: usize) -> (World, Shared) {
    let mut world = World::new(machines, Seeds::Fixed("stalls"));
    let on = world.keygen(&mut Meter::new(machines), &world.committee(t, f, 0, n), 0).ok().unwrap();
    (world, on)
}

fn meter(n: usize, mut with: impl FnMut(Hop, &mut Vec<u8>) -> bool + 'static) -> Meter {
    let mut meter = Meter::new(n);
    meter.tamper(move |hop, mut message| with(hop, &mut message).then_some(message));
    meter
}

/// The cheaters, at the first machines from first on, send a false share of one value at each entry of the key. The
/// length of the message tells the count of its view tags.
fn false_entries(n: usize, first: usize, cheaters: usize) -> Meter {
    meter(n, move |hop, message| {
        if hop.phase == Phase::Offline && hop.step == ENTRY && hop.from_party && hop.party < first + cheaters
        {
            let others = (message.len() - ZEROS - Vector::values(2_816).len()) / (MARK + TAG);
            message[MARK * others + ZEROS] ^= 1 << (hop.party - first);
        }
        true
    })
}

/// The coordinator picks sets until it has spent two batches, has no set left or has failed 1,000 times.
fn served(world: &mut World, on: &Shared, first: usize, meter: &mut Meter) -> String {
    let mut choice = selector(&on.committee, 4);
    let signed =
        world.serve(meter, on, first, &mut choice, false, 3, 2).is_some_and(|(signed, _)| signed > 0);
    let found = format!("named {:?}, pairs {:?}", choice.named(), choice.pairs());
    let set = choice.pick(&Vec::from_iter(1..=on.committee.n() as u8)).is_some();
    match (signed, meter.of(Phase::Online).begun, set) {
        (true, ..) => format!("signs, {found}"),
        (_, 0, false) => format!("no batch and no set left, {found}"),
        (_, 0, true) => format!("no batch, {found}"),
        _ => format!("no signature, {found}"),
    }
}

const STOPPED: &str = "no batch and no set left, named [], pairs []";

#[test]
fn n_less_2f_cheaters_stop_all_batches() {
    for (t, f, n) in [(3, 2, 5), (3, 2, 6), (4, 3, 8), (4, 3, 9)] {
        let (mut world, on) = keyed(t, f, n, n);
        let stalled = served(&mut world, &on, 0, &mut false_entries(n, 0, n - 2 * f));
        let fewer = served(&mut world, &on, 0, &mut false_entries(n, 0, n - 2 * f - 1));
        println!(
            "play: {t} of {n}, f = {f}, {} lie at the key's entry: {stalled}; one fewer: {fewer}",
            n - 2 * f
        );
        let named = Vec::from_iter(1..n - 2 * f);
        assert!(stalled == STOPPED && fewer == format!("signs, named {named:?}, pairs []"));
    }
}

#[test]
fn one_absent_party_stops_new_batches_at_2f_plus_1() {
    let absent = |n: usize| {
        let (mut world, on) = keyed(3, 2, n, n);
        served(&mut world, &on, 0, &mut meter(n, |hop, _| hop.party != 0))
    };
    let (five, six) = (absent(5), absent(6));
    println!("play: f = 2 and one party absent, 3 of 5: {five}; 3 of 6: {six}");
    assert!(five == "no batch, named [], pairs []" && six.starts_with("signs"));
}

/// The selector alone, on one dispute for each cheater.
#[test]
fn four_disputes_end_packing_at_9_of_25() {
    let slots = |pairs: u8| {
        let mut choice = Selector::with(25, 17, 8, 32);
        choice.note(&Findings {
            disputes: (0..pairs).map(|k| (1 + k, 25 - k)).collect(),
            ..Findings::default()
        });
        let pick = choice.pick(&Vec::from_iter(1..=25)).unwrap();
        choice.widen(&pick).1
    };
    println!("play: 9 of 25, f = 8: slots after 0 to 4 disputes {:?}", [0, 1, 2, 3, 4].map(slots));
    assert!(slots(3) == 2 && slots(4) == 0);
}

/// The outcomes of Verdict at the three signers and the count of signatures, after helper 5 has moved its term of one
/// signer's verdict in each of eight attempts, or signer 1 has sent zeros in round 4. No phase ends with a finding.
fn aimed(at: Option<usize>, zeros: bool) -> ([bool; 3], usize) {
    let (mut world, on) = keyed(3, 2, 5, 5);
    let task = batch(&on, &[1, 2, 3, 4, 5], &[1, 2, 3], 8, 0, 0).unwrap();
    let start = 4 * (MARK + HASH) + ZEROS + Vector::values(term_counts(8, 3)[0]).len();
    let mut meter = meter(5, move |hop, message| {
        if hop == (Hop { phase: Phase::Offline, step: DEPOSIT, party: 4, from_party: true }) {
            for bit in at.iter().flat_map(|j| (0..8).map(move |i| 23 * (32 * i + 8 + j))) {
                message[start + bit / 8] ^= 1 << (bit % 8);
            }
        }
        if zeros && hop == (Hop { phase: Phase::Online, step: 3, party: 0, from_party: true }) {
            message.fill(0);
        }
        true
    });
    let mut ready = world.prepare(&mut meter, &on, 0, &task).ok().expect("the batch is ready");
    let left = ready.batch().left();
    let all = world.sign_short(&mut meter, &mut ready, 0, &task, &left, &framed(b"", b"m"));
    let all = all.ok().expect("no finding");
    all.iter().for_each(|sig| stock::assert_verifies(on.key.bytes(), b"", b"m", sig));
    ([0, 1, 2].map(|i| world.nodes[i].passed.unwrap()), all.len())
}

#[test]
fn a_false_term_aims_a_failed_verdict() {
    let (all, zeros) = ([None, Some(0), Some(1), Some(2)].map(|at| aimed(at, false)), aimed(None, true));
    println!("play: verdicts and signatures with a true term, then aimed at signer 1, 2 and 3: {all:?}");
    println!("play: the same with a true term and zeros from signer 1 in round 4: {zeros:?}");
    assert_eq!(zeros, ([true; 3], 0));
    assert!(all[0].0 == [true; 3] && all[0].1 > 0);
    assert_eq!(all[1..], [([false, true, true], 0), ([true, false, true], 0), ([true, true, false], 0)]);
}

/// What goes on over six batches.
#[derive(Clone, Copy)]
struct Scene {
    /// T, f and N, and the limit on four-round attempts.
    size: [usize; 3],
    limit: usize,
    /// The parties that drop a batch after their deposit as helpers, and whether the coordinator sees them leave.
    leave: &'static [u8],
    seen: bool,
    /// Whether party 1 spoils four-round attempts on request 0, and six-round ones too.
    spoils: [bool; 2],
    /// Whether another request, on new bytes, signs between two tries of request 0, and whether request 0 has new bytes
    /// at each try.
    other: bool,
    renewed: bool,
    /// Whether the first party that leaves deposits a false term.
    term: bool,
}

/// It gives the signatures on request 0 and on the other, those on request 0 in the last three batches, the failed sets
/// and the named parties.
fn scene(s: Scene) -> ([usize; 4], Vec<u8>) {
    let [t, f, n] = s.size;
    let ((mut world, on), lies) = (keyed(t, f, n, n), Rc::new(Cell::new(false)));
    let lie = lies.clone();
    let aims = Rc::new(Cell::new((usize::MAX, 0usize)));
    let aim = aims.clone();
    let mut meter = meter(n, move |hop, message| {
        if lie.get() && hop == (Hop { phase: Phase::Online, step: 1, party: 0, from_party: true }) {
            message[0] ^= 1;
        }
        if hop == (Hop { phase: Phase::Offline, step: DEPOSIT, party: aim.get().0, from_party: true }) {
            message[aim.get().1] ^= 1;
        }
        true
    });
    let (mut choice, mut rule) = (selector(&on.committee, 8), Fallback::new(s.limit));
    let (mut counts, mut request, mut tries) = ([0; 4], 0, 0u8);
    for round in 0..6 {
        let pick = choice.pick(&Vec::from_iter(1..=n as u8)).expect("a set");
        let signers = pick_signers(&choice, &pick.parties, t);
        let task = batch(&on, &pick.parties, &signers, pick.attempts, 0, 0).unwrap();
        let gone =
            Vec::from_iter(pick.parties.iter().filter(|i| s.leave.contains(i) && !signers.contains(i)));
        let place =
            gone.first().filter(|_| s.term).map(|g| pick.parties.iter().position(|i| i == *g).unwrap());
        aims.set((place.unwrap_or(usize::MAX), (pick.parties.len() - 1) * (MARK + HASH) + ZEROS));
        let spent = world.prepare(&mut meter, &on, 0, &task).and_then(|mut ready| {
            gone.iter().for_each(|&&i| world.nodes[i as usize - 1].ready = None);
            for number in ready.batch().left() {
                let message = [request, if request == 1 || s.renewed { tries } else { counts[0] as u8 }];
                let name = on.key.mu(&message);
                let short = rule.next(&name, 1, gone.is_empty() || !s.seen).1 == SHORT;
                lies.set(request == 0 && s.spoils[usize::from(!short)]);
                tries += 1;
                let sign = if short { World::sign_short } else { World::sign_long };
                let got =
                    sign(&mut world, &mut meter, &mut ready, 0, &task, &[number], &framed(b"", &message))?;
                if let Some(sig) = got.first() {
                    stock::assert_verifies(on.key.bytes(), b"", &message, sig);
                    rule.signed(&name);
                    choice.signed();
                    counts[request as usize] += 1;
                    counts[2] += usize::from(request == 0 && round >= 3);
                }
                request = u8::from(s.other && (request == 0 || got.is_empty()));
            }
            Ok(())
        });
        if let Err(found) = spent {
            choice.note(&found);
            counts[3] += 1;
        }
    }
    (counts, choice.named().to_vec())
}

const CALM: Scene = Scene {
    size: [2, 1, 4],
    limit: 3,
    leave: &[],
    seen: false,
    spoils: [false; 2],
    other: false,
    renewed: false,
    term: false,
};

/// At 2 of 4 the one helper leaves. At 3 of 6 with f = 2 helper 5 leaves, which may be a cheater, and helper 4 stays.
#[test]
fn one_signer_stops_its_set_once_a_helper_is_seen_to_leave() {
    for (size, leave) in [([2, 1, 4], &[3]), ([3, 2, 6], &[5])] {
        let cheat = Scene { size, spoils: [true; 2], ..CALM };
        let (gone, present) = (scene(Scene { leave, seen: true, ..cheat }), scene(cheat));
        println!("play: {size:?}, a spoiling signer, with a helper gone {gone:?} and present {present:?}");
        assert!(gone == ([0; 4], vec![]) && present.0[2] > 0 && present.1 == [1]);
    }
}

/// At 2 of 4 helpers drop their batches and still look reachable. The stall needs this, a limit, and more than
/// N - max(T, 2f + 1) such helpers.
#[test]
fn helpers_that_leave_unseen_stall_a_coordinator_that_falls_back() {
    let left = Scene { leave: &[3, 4], limit: 2, ..CALM };
    let (stalled, seen) = (scene(left), scene(Scene { seen: true, ..left }));
    let (free, one) = (scene(Scene { limit: usize::MAX, ..left }), scene(Scene { leave: &[3], ..left }));
    println!(
        "play: 2 of 4, no cheater, helpers gone {stalled:?}, seen {seen:?}, no limit {free:?}, party 3 alone {one:?}"
    );
    assert!(stalled.0[2] == 0 && stalled.0[3] >= 3 && stalled.1.is_empty());
    assert!(seen.0[2] > 0 && seen.0[3] == 0 && free == seen && one.0[2] > 0 && one.0[3] <= 1);
}

#[test]
fn a_request_with_new_bytes_at_each_try_is_spoiled_without_end() {
    let cheat = Scene { spoils: [true, false], other: true, ..CALM };
    let (renewed, fixed) = (scene(Scene { renewed: true, ..cheat }), scene(cheat));
    println!(
        "play: 2 of 4, a spoiled request with new bytes at each try {renewed:?}, and with fixed bytes {fixed:?}"
    );
    assert!(renewed.0[0] == 0 && renewed.0[1] > 0 && renewed.0[3] == 0 && renewed.1.is_empty());
    assert!(fixed.0[0] > 0);
}

/// A key at 2 of 3 moves to t of n, where new party 1 may send false tags in the last echo. A party sets its mark if
/// this echo passes, and signs a key file only with the mark. It gives the new parties that stored, the others among
/// them with a mark, whether the shares of each committee give the key, and whether a valid key file comes.
fn moved(t: usize, f: usize, n: usize, lies: bool) -> (World, Shared, [usize; 2], [bool; 3]) {
    let (mut world, on) = keyed(2, 1, 3, 3 + n);
    let mut false_tags = meter(3 + n, move |hop, message| {
        if lies && hop == (Hop { phase: Phase::Reshare, step: 8, party: 3, from_party: true }) {
            (0..n - 1).for_each(|r| message[MARK * (n - 1) + ZEROS + TAG * r] ^= 1);
        }
        true
    });
    _ = world.reshare(&mut false_tags, &on, 0, &[1, 2], &world.committee(t, f, 3, n), 3);
    let stored = world.nodes[3..].iter().filter(|node| node.share.is_some()).count();
    let marks = Vec::from_iter(world.nodes.iter().map(|node| node.aborted.is_none()));
    let holds =
        |nodes: &[run::Node]| forges(&on, &true_s1(&Vec::from_iter(nodes.iter().flat_map(|x| &x.share))));
    let (old, new) = (holds(&world.nodes[..3]), holds(&world.nodes[4..]));
    let (next, marked) = (world.nodes[3].share.as_ref().unwrap().public.clone(), marks[4..].to_vec());
    // Each set of signers holds an honest party. The first t sign here, with the cheater among them.
    let task =
        batch(&next, &Vec::from_iter(1..=2 * f as u8 + 1), &Vec::from_iter(1..=t as u8), 8, 0, 0).unwrap();
    let mut hosts =
        meter(3 + n, move |hop, _| hop.phase != Phase::Online || hop.party >= 3 + t || marks[hop.party]);
    let mut ready = world.prepare(&mut hosts, &next, 3, &task).ok().unwrap();
    let left = ready.batch().left();
    let signed = world.sign_file_long(&mut hosts, &mut ready, 3, &task, &left, &next, &on.name);
    let signed = signed.unwrap_or_else(|found| {
        assert!(found.cheaters.is_empty() && found.disputes.is_empty(), "nobody is named");
        Vec::new()
    });
    let valid = |sig: &Vec<u8>| read_on(&write(&next, &on.name, sig), next.committee.clone()).is_some();
    let file = signed.iter().any(valid);
    (world, next, [stored, marked.iter().filter(|&&mark| mark).count()], [old, new, file])
}

#[test]
fn one_new_party_blocks_the_key_file() {
    for (t, f, n) in [(2, 1, 3), (3, 2, 7)] {
        let (blocked, calm) = (moved(t, f, n, true), moved(t, f, n, false));
        let [a, b] = [&blocked, &calm].map(|run| (run.2, run.3));
        println!(
            "play: {t} of {n}: stored, marked, old and new shares give the key, a file: {a:?}; true tags: {b:?}"
        );
        assert!(a == ([n, 0], [true, true, false]) && b == ([n, n - 1], [true; 3]));
    }
    // With 2f + 1 new parties it can also wait, and spoil each batch on which the file would be signed.
    let (mut world, next, ..) = moved(2, 1, 3, false);
    let [spoiled, calm] = [1, 0].map(|liars| served(&mut world, &next, 3, &mut false_entries(6, 3, liars)));
    println!("play: 2 of 3 after the move, one party lies at the key's entry: {spoiled}; none: {calm}");
    assert!(spoiled == STOPPED && calm.starts_with("signs"));
}

#[test]
fn one_cheater_ends_each_key_run() {
    for lies in [true, false] {
        let false_share = |n: usize, phase, step, parties: usize| {
            meter(n, move |hop, message| {
                if lies && hop == (Hop { phase, step, party: 0, from_party: true }) {
                    message[MARK * (parties - 1) + ZEROS] ^= 1;
                }
                true
            })
        };
        let made = |run: usize| {
            let mut world = World::new(5, Seeds::Run(run as u64));
            let committee = world.committee(3, 2, 0, 5);
            world.keygen(&mut false_share(5, Phase::Keygen, 23, 5), &committee, 0).is_ok()
        };
        let (mut world, on) = keyed(2, 1, 3, 15);
        let mut moved = |run: usize| {
            let (first, meter) = (3 + 3 * run, &mut false_share(15, Phase::Reshare, 3, 5));
            world.reshare(meter, &on, 0, &[1, 2], &world.committee(2, 1, first, 3), first).is_ok()
        };
        let ended = [(0..4).filter(|&run| made(run)).count(), (0..4).filter(|&run| moved(run)).count()];
        println!(
            "play: of 4 key generations and 4 resharings {ended:?} end well, with one false share: {lies}"
        );
        assert_eq!(ended, if lies { [0, 0] } else { [4, 4] });
    }
}

/// A coordinator that runs six rounds from the limit on, whoever is in reach, notes the helper that left as silent.
#[test]
fn a_firm_limit_ends_the_stall_by_a_helper_that_left() {
    for (size, leave) in [([2, 1, 4], &[3u8]), ([3, 2, 6], &[5])] {
        let cheat = Scene { size, leave, term: true, ..CALM };
        let (seen, firm) = (scene(Scene { seen: true, ..cheat }), scene(cheat));
        println!(
            "play: {size:?}, one helper deposits a false term and leaves, by reach {seen:?}, firm {firm:?}"
        );
        assert!(seen == ([0; 4], vec![]) && firm.0[2] > 0 && firm.0[3] == 1);
    }
    for (size, leave) in [([2, 1, 5], &[3u8]), ([3, 2, 7], &[5])] {
        let cheat = Scene { size, leave, spoils: [true; 2], ..CALM };
        let (seen, firm) = (scene(Scene { seen: true, ..cheat }), scene(cheat));
        println!(
            "play: {size:?}, a spoiling signer and a helper that leaves, by reach {seen:?}, firm {firm:?}"
        );
        assert!(seen == ([0; 4], vec![]) && firm.0[2] > 0 && firm.1 == [1]);
    }
}
