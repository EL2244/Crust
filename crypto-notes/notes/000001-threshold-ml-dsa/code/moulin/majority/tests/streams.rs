//! The calls of G and Prf on secret inputs, over the life of a key. Each stream of a party's own opens once, each stream
//! of a pair opens once at each end, the counts are those of the specification, and no input comes back in a later session.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::hash::watch::{Call, calls};
use moulin_majority::committee::Task;
use std::collections::{BTreeMap, BTreeSet};

/// The labels on secret inputs, with the count of parts.
const SECRET: [(&str, usize); 22] = [
    ("source", 3),
    ("draw", 3),
    ("pair", 6),
    ("run", 4),
    ("key", 4),
    ("point", 5),
    ("deal", 5),
    ("show pad", 4),
    ("round pad", 4),
    ("field pad", 4),
    ("pad", 5),
    ("seed", 4),
    ("dither", 6),
    ("echo", 6),
    ("sealed draw", 4),
    ("sealed nonce", 3),
    ("sealed secret", 3),
    ("sealed coins", 5),
    ("sealed seed", 3),
    ("view tag", 4),
    ("view stream", 3),
    ("sealed tag hash", 4),
];
/// The labels on public inputs, and those whose count follows the rounds.
const PUBLIC: [&str; 11] =
    ["cohort", "rid", "view", "tie", "audit", "image", "key", "message", "sign", "task", "private"];
const TAGS: [&str; 3] = ["echo", "view tag", "view stream"];

/// For each label, the inputs that open once and those that open twice.
type Due = Vec<(&'static str, [usize; 2])>;

/// The inputs and the keys of streams in all sessions so far.
#[derive(Default)]
struct Seen(BTreeSet<[u64; 25]>, BTreeSet<Vec<u8>>);

impl Seen {
    fn test(&mut self, session: &str, log: Vec<Call>, due: Due) {
        let (mut opened, mut keys) = (BTreeMap::<_, BTreeMap<_, usize>>::new(), BTreeSet::new());
        for call in &log {
            let label = &call.label["m/1/".len()..];
            if SECRET.contains(&(label, call.parts.len())) {
                *opened.entry(label).or_default().entry(call.input).or_default() += 1;
                assert!(call.parts[0] != [0; 16], "{session}: {label} under no key");
                keys.extend(["point", "dither", "draw"].contains(&label).then(|| call.parts[0].clone()));
            } else {
                assert!(
                    !call.prf && PUBLIC.contains(&label),
                    "{session}: {label} on {} parts",
                    call.parts.len()
                );
            }
        }
        opened.remove("sealed tag hash");
        let count =
            |label, times| opened.get(label).map_or(0, |all| all.values().filter(|&&n| n == times).count());
        for (label, all) in &opened {
            let twice = if TAGS.contains(label) { [0, all.len()] } else { [0; 2] };
            let due = due.iter().find(|due| due.0 == *label).map_or(twice, |due| due.1);
            assert_eq!(
                ([count(label, 1), count(label, 2)], all.len()),
                (due, due[0] + due[1]),
                "{session}: {label}"
            );
            assert!(all.keys().all(|&input| self.0.insert(input)), "{session}: {label} comes back");
        }
        assert!(
            due.iter().all(|due| due.1 == [0; 2] || opened.contains_key(due.0)),
            "{session}: a label is missing"
        );
        let seeds = due.iter().filter(|due| due.0 == "seed").map(|due| due.1[0] + due.1[1]).sum::<usize>();
        let dithers = log.iter().filter(|call| call.label.ends_with("dither")).map(|call| &call.parts[0]);
        assert_eq!(BTreeSet::from_iter(dithers).len(), seeds, "{session}: a seed serves twice");
        assert!(keys.into_iter().all(|key| self.1.insert(key)), "{session}: a key comes back");
    }
}

fn pairs(n: usize) -> usize {
    n * (n - 1) / 2
}

/// The draws of n parties from their seeds: so many streams each, or under the layer one draw with its nonce and secret.
fn own(sealed: bool, n: usize, streams: usize, [coins, seeds, more]: [usize; 3]) -> Due {
    let layer = ["sealed draw", "sealed nonce", "sealed secret"].map(|label| (label, [n, 0]));
    let rest = [("sealed coins", [coins, 0]), ("sealed seed", [seeds, 0]), ("source", [more, 0])];
    if sealed { [layer, rest].concat() } else { vec![("source", [streams * n, 0])] }
}

/// The streams of two deals in two fields among d dealers, of which the second goes to so many further parties.
fn deals(f: usize, d: usize, n: usize, rounds: usize) -> Due {
    let (points, pads, keys) = (4 * d * (f + 1), 2 * d * (d + n - 2 * f - 4), pairs(d) + d * (n - d));
    vec![
        ("point", [0, points]),
        ("deal", [0, pads]),
        ("show pad", [0, rounds * pairs(d)]),
        ("run", [0, keys]),
    ]
}

fn batch(task: &Task, sealed: bool) -> Due {
    let (f, m, w) = (task.group.f, task.group.size(), task.group.holders.len());
    let (d, [live, audited]) = (2 * f + 1, [task.attempts, task.audits]);
    let engine = if task.group.k == 0 {
        deals(f, d, m, 10)
    } else {
        let (points, pads) = ((m + 2 * w) * (m - 1), pairs(d) + 2 * pairs(m));
        vec![
            ("point", [0, points]),
            ("deal", [0, 2 * pairs(m)]),
            ("show pad", [0, pads]),
            ("run", [0, pairs(m)]),
        ]
    };
    let rounding = [("round pad", [0, pairs(d)]), ("field pad", [0, pairs(d)]), ("key", engine[3].1)];
    // The coordinator opens the streams of audited candidates again.
    let dithers = [("seed", [d * live, d * audited]), ("dither", [8 * d * live, 8 * d * audited])];
    [engine, rounding.to_vec(), dithers.to_vec(), own(sealed, m, 1, [0, m, 0])].concat()
}

/// Key generation, these batches with an online phase each, resharing, and a batch of the new committee.
fn life(sealed: bool, [t, n]: [usize; 2], shapes: &[[usize; 3]], [u, m]: [usize; 2]) {
    let (mut world, mut seen) = (run::World::new(n + m, Seeds::Fixed("streams")), Seen::default());
    let (meter, f) = (|| Meter::new(n + m).with_threaded_parties(), (t - 1) / 2);
    world.sealed = sealed;
    let (old, new) = (world.committee(t, 0, n), world.committee(u, n, m));
    let mut runs = (0..8).map(|_| calls(|_| false, || world.keygen_once(&mut meter(), &old, 0).ok()));
    let (on, log) = runs.find_map(|(on, log)| Some((on?, log))).unwrap();
    let more = vec![("pair", [0, 2 * pairs(n)]), ("pad", [0, 2 * pairs(n)]), ("draw", [4 * n, 0])];
    seen.test(
        "keygen",
        log,
        [deals(f, 2 * f + 1, n, 16), more, own(sealed, n, 3, [2 * pairs(n), n, n])].concat(),
    );
    let spend = |world: &mut run::World, seen: &mut Seen, on, first, [size, k, w]: [usize; 3]| {
        let task = Task::batch(on, &Vec::from_iter(1..=size as u8), 4, k, w).unwrap();
        let (ready, log) = calls(|_| false, || world.prepare(&mut meter(), on, first, task.clone()).ok());
        seen.test("batch", log, batch(&task, sealed));
        let (mut ready, message) = (ready.unwrap(), run::framed(b"", b"m"));
        for numbers in ready.left().chunks(2) {
            let sign = || world.sign(&mut meter(), &mut ready, first, &task, numbers, &message).is_ok();
            let (done, log) = calls(|_| false, sign);
            assert!(done);
            seen.test("online phase", log, Vec::new());
        }
    };
    shapes.iter().for_each(|&shape| spend(&mut world, &mut seen, &on, 0, shape));
    let (set, g) = (Vec::from_iter(1..=t as u8 + 1), (u - 1) / 2);
    let (next, log) = calls(|_| false, || world.reshare(&mut meter(), &on, 0, &set, &new, n).ok().unwrap());
    let (s, keys) = (set.len(), 2 * set.len() * m + 2 * pairs(m));
    let streams =
        [("point", 2 * s * (f + g + 2)), ("deal", 2 * s * (s + m - f - g - 3)), ("pad", 2 * pairs(s))];
    let streams =
        streams.into_iter().chain([("pair", keys), ("run", pairs(s) + s * m)]).map(|(a, b)| (a, [0, b]));
    seen.test("resharing", log, streams.chain(own(sealed, s + m, 2, [keys, 0, 0])).collect());
    spend(&mut world, &mut seen, &next, n, [u, 0, 0]);
}

#[test]
fn each_stream_opens_as_often_as_due() {
    life(false, [3, 7], &[[4, 0, 0], [4, 0, 0], [7, 3, 4], [7, 3, 4]], [5, 5]);
}

#[test]
fn each_stream_opens_as_often_as_due_under_the_sealed_layer() {
    life(true, [3, 7], &[[4, 0, 0], [4, 0, 0], [7, 3, 4]], [3, 4]);
}

#[test]
fn each_stream_opens_as_often_as_due_among_many_parties() {
    life(false, [3, 18], &[[18, 8, 17]], [3, 18]);
    if std::env::var_os("FULL").is_some() {
        life(true, [17, 25], &[[25, 0, 0], [25, 5, 17]], [17, 25]);
        life(false, [67, 100], &[[100, 17, 67]], [3, 3]);
    }
}
