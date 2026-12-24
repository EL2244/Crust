//! Where the keys of streams come from, and what the run identifier and the sealed layer read. No key stands in a
//! message, each key moves with the stream that gives it, and a second run of a task repeats no input.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::hash::watch::{Call, calls};
use moulin_core::secret::Secret;
use moulin_majority::channel::Channel;
use moulin_majority::committee::Task;
use moulin_majority::group::Group;
use moulin_majority::sealed::{Layer, MARK};
use moulin_majority::suite::{FOR_BATCH, FOR_KEM, FOR_WIDE, OPEN_PAD};
use run::World;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

/// The labels of G on a key. All calls of Prf have one.
const KEYED: [&str; 9] =
    ["source", "draw", "point", "deal", "show pad", "round pad", "field pad", "seed", "dither"];
/// A label, with the purpose of a source, and the labels whose keys it gives.
const GIVES: [(&str, u64, &[&str]); 10] = [
    ("sealed draw", 0, &["sealed nonce", "sealed secret"]),
    ("sealed secret", 0, &["sealed coins", "sealed seed"]),
    ("sealed coins", 0, &["pair"]),
    ("sealed seed", 0, &["seed", "dither", "source"]),
    ("source", FOR_KEM, &["pair"]),
    ("source", FOR_BATCH, &["seed", "dither"]),
    ("source", FOR_WIDE, &["draw"]),
    ("pair", 0, &["run", "pad", "echo", "view tag"]),
    ("run", 0, &["point", "deal", "show pad", "round pad", "field pad"]),
    ("view tag", 0, &["view stream"]),
];

/// The labels that may share a key.
const SHARE: [&[&str]; 5] = [
    &["seed", "dither"],
    &["point", "deal", "show pad", "round pad", "field pad"],
    &["run", "pad", "echo", "view tag"],
    &["sealed nonce", "sealed secret"],
    &["sealed coins", "sealed seed"],
];
/// The labels whose inputs come back when the source of one party of a sealed session repeats.
const REPEATS: [&str; 4] = ["sealed draw", "sealed nonce", "sealed secret", "sealed coins"];

fn named(call: &Call) -> &str {
    &call.label["m/1/".len()..]
}

fn has_key(call: &Call) -> bool {
    call.prf || KEYED.contains(&named(call))
}

/// The calls and the messages of a session in which so many tasks, messages and replies arrive in turn, while the chosen
/// streams give other values.
fn watched(
    last: usize,
    turned: impl Fn(&Call) -> bool + 'static,
    run: impl FnOnce(&mut Meter),
) -> (Vec<Call>, Vec<(usize, Vec<u8>)>) {
    let (mut meter, wire) = (Meter::new(10).with_threaded_parties(), Rc::new(RefCell::new(Vec::new())));
    let keep = wire.clone();
    meter.tamper(move |hop, message| {
        keep.borrow_mut().push((hop.step, message.clone()));
        (2 * hop.step + (hop.from_party as usize) < last).then_some(message)
    });
    (calls(turned, || run(&mut meter)).1, wire.take())
}

/// The tests on one session, which may run again. Only stored pair keys may stay.
fn holds(world: &mut World, last: usize, session: impl Fn(&mut World, &mut Meter)) {
    let (count, shares) = (world.count, world.nodes.iter().filter_map(|node| node.share.as_ref()));
    let mut stored =
        BTreeSet::from_iter(shares.flat_map(|s| s.pair_keys.chunks(64).map(|key| key[..16].to_vec())));
    stored.remove(&vec![0; 16]);
    let (log, wire) = watched(last, |_| false, |meter| session(world, meter));
    // The coordinator opens the streams of audited seeds again, which leave from round 4 on.
    let mut times = BTreeMap::<_, usize>::new();
    log.iter().for_each(|call| *times.entry(call.input).or_default() += 1);
    let audited = log.iter().filter(|call| named(call) == "dither" && times[&call.input] > 1);
    let audited = HashSet::<&[u8]>::from_iter(audited.map(|call| &call.parts[0][..]));
    let keys =
        HashSet::<&[u8]>::from_iter(log.iter().filter(|call| has_key(call)).map(|call| &call.parts[0][..]));
    for (step, bytes) in &wire {
        let shown = |key: &[u8]| keys.contains(key) && (*step < 3 || !audited.contains(key));
        assert!(!bytes.windows(16).any(shown), "a key stands in a message of step {step}");
    }
    let kind = |call: &Call| {
        SHARE.iter().find(|all| all.contains(&named(call))).map_or(named(call), |all| all[0]).to_owned()
    };
    let mut kinds = BTreeMap::new();
    for call in log.iter().filter(|call| has_key(call)) {
        let first = kinds.entry(&call.parts[0]).or_insert_with(|| kind(call));
        assert_eq!(*first, kind(call), "a key serves streams of two kinds");
    }
    let later = |call: &Call| call.parts.iter().skip(1).any(|part| keys.contains(&part[..]));
    assert!(!log.iter().any(later), "a key is also read as an input");
    let inputs = |log: &[Call]| BTreeSet::from_iter(log.iter().filter(|c| has_key(c)).map(|c| c.input));
    let again = watched(last, |_| false, |meter| session(world, meter)).0;
    assert!(inputs(&log).is_disjoint(&inputs(&again)), "a second run repeats an input");
    // Under the layer, the draw of one party repeats and all others are new.
    if let Some(draw) = log.iter().find(|call| named(call) == "sealed draw") {
        world.count = count;
        let hedge = draw.parts[0].clone();
        let others = move |c: &Call| named(c) == "sealed draw" && c.parts[0] != hedge;
        let again = watched(last, others, |meter| session(world, meter)).0;
        assert!(!inputs(&log).is_disjoint(&inputs(&again)), "the draw repeats");
        let own = |log: &[Call]| {
            let rest = log.iter().filter(|c| has_key(c) && !REPEATS.contains(&named(c)));
            let seeds = rest.clone().filter(|c| ["seed", "dither", "source", "draw"].contains(&named(c)));
            (
                BTreeSet::from_iter(rest.map(|c| c.input)),
                BTreeSet::from_iter(seeds.map(|c| c.parts[0].clone())),
            )
        };
        let (a, b) = (own(&log), own(&again));
        assert!(a.0.is_disjoint(&b.0) && a.1.is_disjoint(&b.1), "a repeated draw repeats a seed or a stream");
    }
    for (label, purpose, given) in GIVES {
        let gives =
            move |c: &Call| named(c) == label && (label != "source" || c.parts[2][0] as u64 == purpose);
        let takes = |c: &&Call| given.contains(&named(c));
        let taken = |log: &[Call]| BTreeSet::from_iter(log.iter().filter(takes).map(|c| c.parts[0].clone()));
        // A session that ends with its deal is a large one, which tests its seeds alone.
        if log.iter().any(gives) && (last > 3 || given.contains(&"seed")) {
            world.count = count;
            let other = taken(&watched(last, gives, |meter| session(world, meter)).0);
            let stays = taken(&log).intersection(&other).any(|key| !stored.contains(key));
            assert!(!other.is_empty() && !stays, "a key does not move with {label}");
        }
    }
}

fn keying(sealed: bool) {
    let mut world = World::new(8, Seeds::Fixed("premises"));
    world.sealed = sealed;
    let (old, new) = (world.committee(3, 0, 5), world.committee(3, 5, 3));
    let forget = |world: &mut World| world.nodes[5..].iter_mut().for_each(|node| node.share = None);
    holds(&mut world, 99, |world, meter| {
        let _ = world.keygen_once(meter, &new, 5);
        forget(world);
    });
    let on = world.keygen(&mut Meter::new(8), &old, 0).ok().unwrap();
    holds(&mut world, 99, |world, meter| {
        let _ = world.reshare(meter, &on, 0, &[1, 2, 3, 5], &new, 5);
        forget(world);
    });
}

/// Batches end with the audit, and the largest with the deal.
fn batches(sealed: bool) {
    let (mut world, on) = keyed("premises", 3, 5);
    world.sealed = sealed;
    for (size, attempts, k, last) in [(4, 4, 0, 8), (5, 4, 2, 8), (3, 32, 0, 3), (5, 32, 2, 3)] {
        let task = Task::batch(&on, &Vec::from_iter(1..=size), attempts, k, k + 1).unwrap();
        holds(&mut world, last, |world, meter| drop(world.prepare(meter, &on, 0, task.clone())));
    }
}

#[test]
fn keys_are_hidden_and_follow_their_streams_in_key_runs() {
    keying(false);
    keying(true);
}

#[test]
fn keys_are_hidden_and_follow_their_streams_in_batches() {
    batches(false);
}

#[test]
fn keys_are_hidden_and_follow_their_streams_in_sealed_batches() {
    batches(true);
}

#[test]
fn the_run_identifier_reads_each_nonce() {
    let (world, on) = keyed("premises", 3, 5);
    let batch = |k, w| Task::batch(&on, &[1, 2, 3, 4, 5], 4, k, w).unwrap();
    let reshare = Task::reshare(&on, &[1, 2, 3, 4], &world.committee(3, 5, 5)).unwrap();
    for task in [Task::keygen(&on.committee), batch(0, 0), batch(2, 3), reshare] {
        let size = task.group.size();
        let with = |j: usize| task.session(&Vec::from_iter((0..64 * size).map(|n| (n == 64 * j + 63) as u8)));
        assert_eq!(BTreeSet::from_iter((0..size + 1).map(with)).len(), size + 1, "{:?}", task.group.kind);
    }
}

#[test]
fn each_sealed_byte_moves_with_each_tag() {
    let group = Task::keygen(&World::new(5, Seeds::Fixed("premises")).committee(3, 0, 5)).group;
    for (me, length) in (0..5).flat_map(|me| [0, 1, 1_040, 1_041, 3_000].map(|length| (me, length))) {
        let body = |turned: usize| {
            let keys = (0..64 * 5).map(|n| (n / 64) as u8 + 9 * (n == 64 * turned) as u8);
            let mut ch = Channel::new(group.clone(), me, Secret::new(keys.collect()));
            ch.round = 3;
            Layer::new(true).send(&ch, false, vec![0; length])[4 * MARK..].to_vec()
        };
        let base = body(5);
        assert_eq!(BTreeSet::from_iter(base.windows(8)).len(), base.len() - 7, "the stream repeats");
        for other in (0..5).filter(|&j| j != me) {
            let still = base.windows(6).zip(body(other).windows(6)).any(|(a, b)| a == b);
            assert!(!still, "{length} bytes of place {me} against the tag of place {other}");
        }
    }
}

#[test]
fn the_longest_sealed_message_moves_to_its_end() {
    // Round 3 of a plain batch of 32 has 11.6 million bytes.
    let group = Task::keygen(&World::new(3, Seeds::Fixed("premises")).committee(3, 0, 3)).group;
    let body = |key: u8| {
        let mut ch = Channel::new(group.clone(), 0, Secret::new(vec![key; 64 * 3]));
        (ch.round, ch.view) = (3, [key; 64]);
        Layer::new(true).send(&ch, false, vec![0; 12 << 20])[2 * MARK..].to_vec()
    };
    let (a, b) = (body(1), body(2));
    assert!(a.chunks(16).zip(b.chunks(16)).all(|(a, b)| a != b), "a part does not move");
    assert_eq!(HashSet::<&[u8]>::from_iter(a.chunks(16)).len(), a.len() / 16, "the stream repeats");
}

/// The proofs on the layer take messages of 2^25 bytes at most. The entries of a sealed round do not grow with the
/// set, but for two tags on entries, a view tag and its hash for each further party.
#[test]
fn each_sealed_message_is_shorter_than_the_proofs_ask() {
    let longest = |t: usize, n: usize, [attempts, k, w]: [usize; 3]| {
        let (mut world, on) = keyed("premises", t, n);
        let (mut meter, most) = (Meter::new(2 * n), Rc::new(RefCell::new(0)));
        let seen = most.clone();
        meter.tamper(move |hop, message| {
            if hop.from_party && hop.step >= 2 {
                seen.replace_with(|most| message.len().max(*most));
            }
            Some(message)
        });
        world.sealed = true;
        let task = Task::batch(&on, &Vec::from_iter(1..=n as u8), attempts, k, w).unwrap();
        world.prepare(&mut meter, &on, 0, task).ok().unwrap();
        most.take()
    };
    let each = 2 * 32 + MARK + 64;
    assert!(longest(9, 11, [4, 0, 0]) <= longest(3, 3, [4, 0, 0]) + 8 * each);
    assert!(longest(9, 11, [4, 2, 11]) <= longest(3, 5, [4, 2, 5]) + 6 * each);
    let most = longest(3, 3, [32, 0, 0]).max(longest(3, 5, [32, 2, 5])) + 128 * each;
    assert!((11 << 20..12 << 20).contains(&most));
}

/// The pad of place me, where the key of one pair may differ.
fn pad<F: Scalar>(
    group: &Group,
    label: &str,
    over: &[usize],
    me: usize,
    turned: usize,
    count: usize,
) -> Vec<F> {
    let keys = (0..64 * group.size()).map(|n| (n / 64 + me) as u8 + 99 * (n == 64 * turned + 1) as u8);
    let (mut ch, mut values) =
        (Channel::new(group.clone(), me, Secret::new(keys.collect())), vec![F::ZERO; count]);
    ch.derive_session_keys();
    ch.pad(label, 3, over, &mut values);
    values
}

#[test]
fn each_pad_moves_with_each_pair_and_reaches_its_end() {
    for t in [3, 5, 6, 9, 17, 35] {
        let mut group =
            Task::keygen(&World::new(t + 4, Seeds::Fixed("premises")).committee(t, 0, t + 4)).group;
        for (k, label, over) in
            [(0, OPEN_PAD, group.dealers()), (0, "", group.olds()), (2, OPEN_PAD, group.olds())]
        {
            group.k = k;
            for &me in &over {
                let base = pad::<Fp>(&group, label, &over, me, me, 9);
                let moves =
                    |&j: &usize| base.iter().zip(pad(&group, label, &over, me, j, 9)).all(|(&a, b)| a != b);
                assert!(over.iter().filter(|&&j| j != me).all(moves), "place {me} at T = {t}");
            }
        }
        // The squares of a batch of 32, and both sides of the count at which the bound on reads starts to grow.
        for count in if t == 3 { &[62_716 * 32, 1 << 21, (1 << 21) + 1, 5 << 20][..] } else { &[] } {
            let p =
                pad::<Fp>(&group, OPEN_PAD, &[0, 1], 0, 0, *count).iter().filter(|&&x| x == Fp::ZERO).count();
            let q =
                pad::<Fq>(&group, OPEN_PAD, &[0, 1], 0, 0, *count).iter().filter(|&&x| x == Fq::ZERO).count();
            assert!(p == 0 && q < 9, "{p} and {q} of {count} values have no pad");
        }
    }
}
