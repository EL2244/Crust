//! Premises of the Lean ties, played against this crate (lean/LAWS.md).
#![allow(clippy::result_large_err, clippy::large_enum_variant)]
mod common;
use common::run::{World, framed};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::hash::g;
use moulin_core::hash::watch::sponges;
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::Turn;
use moulin_majority::host::{Kept, Keyed, Keying, Keys, StoreKey, ToGive, ToMake, order};
use moulin_majority::sealed::{self, KeyGen, MARK, Prepare, Reshare, Source};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::{Abort, Step, key_file};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

/// The bytes to and from some machines in one session, by step, machine and direction.
type Log = BTreeMap<(usize, usize, bool), Vec<u8>>;

fn recorded<T>(machines: usize, kept: &[usize], run: impl FnOnce(&mut Meter) -> T) -> (T, Log) {
    let (mut meter, log, kept) = (Meter::new(machines), Rc::new(RefCell::new(Log::new())), kept.to_vec());
    let keep = log.clone();
    meter.tamper(move |hop, message| {
        if kept.contains(&hop.party) {
            keep.borrow_mut().insert((hop.step, hop.party, hop.from_party), message.clone());
        }
        Some(message)
    });
    (run(&mut meter), log.take())
}

/// A process of a machine, with what it has put out.
enum Process {
    Key(KeyGen, Option<Share>),
    Move(Reshare, Option<Share>),
    Batch(Prepare),
    Ready(Option<Batch>),
    Phase(Signing, Batch),
    Ended(Option<Share>),
}

impl Process {
    /// One call on a reply, with the write and the read of a new share.
    fn fed(self, bytes: &[u8], last: bool) -> Result<(Self, Vec<u8>), Abort> {
        Ok(match self {
            Self::Key(party, share) if last => (party.confirm(bytes).map(|_| Self::Ended(share))?, vec![]),
            Self::Move(party, share) if last => (party.confirm(bytes).map(|_| Self::Ended(share))?, vec![]),
            Self::Key(mut party, share) => match party.round(bytes)? {
                Step::Send(message) => (Self::Key(party, share), message),
                Step::Done(share, message) => (Self::Key(party, Share::read(&share.write())), message),
            },
            Self::Move(mut party, share) => match party.round(bytes)? {
                Step::Send(message) => (Self::Move(party, share), message),
                Step::Done(share, message) => {
                    (Self::Move(party, share.and_then(|share| Share::read(&share.write()))), message)
                }
            },
            Self::Batch(mut party) => match party.round(bytes)? {
                Step::Send(message) => (Self::Batch(party), message),
                Step::Done(batch, message) => (Self::Ready(batch), message),
            },
            Self::Phase(mut party, batch) => match party.round(&batch, bytes)? {
                Step::Send(message) | Step::Done((), message) => (Self::Phase(party, batch), message),
            },
            Self::Ready(_) | Self::Ended(_) => return Err(Abort::OutOfTurn),
        })
    }
}

/// The most hashes of one call, for each kind of process.
#[derive(Default)]
struct Most(BTreeMap<&'static str, u64>);

impl Most {
    fn counts<T>(&mut self, kind: &'static str, call: impl FnOnce() -> T) -> T {
        let before = sponges();
        let out = call();
        let most = self.0.entry(kind).or_default();
        *most = (sponges() - before).max(*most);
        out
    }

    /// Machine h again from its store, on the recorded calls before step upto. Each call repeats its message.
    fn again(&mut self, kind: &'static str, log: &Log, h: usize, upto: usize, start: Start) -> Process {
        let (ready, task) = ((start.0)(), &log[&(0, h, false)]);
        let (mut process, first) = self.counts(kind, || (start.1)(ready, task)).expect("the start repeats");
        assert_eq!(first, log[&(0, h, true)], "{kind}: the first message of {h}");
        for (&(step, ..), reply) in
            log.iter().filter(|(k, _)| (k.1, k.2) == (h, false) && 0 < k.0 && k.0 < upto)
        {
            let (sent, keyed) =
                (log.get(&(step, h, true)), matches!(process, Process::Key(..) | Process::Move(..)));
            let (next, message) = self
                .counts(kind, || process.fed(reply, keyed && sent.is_none()))
                .unwrap_or_else(|abort| panic!("{kind}: step {step} of {h} ends in {abort:?}"));
            assert!(sent.is_none_or(|sent| *sent == message), "{kind}: the message of {h} at step {step}");
            process = next;
        }
        process
    }

    /// The same, and at each step one call on each of some changed forms of the recorded bytes.
    fn changed(&mut self, kind: &'static str, log: &Log, h: usize, start: Start) {
        for (&(step, ..), reply) in log.iter().filter(|(k, _)| (k.1, k.2) == (h, false)) {
            // Unless the variable FULL is set, a step takes one form, in turn.
            let taken = |&(i, _): &(usize, _)| std::env::var_os("FULL").is_some() || i == (step + h) % 8;
            for (_, bytes) in forms(reply).into_iter().enumerate().filter(taken) {
                if step == 0 {
                    let ready = (start.0)();
                    let _ = self.counts(kind, || (start.1)(ready, &bytes));
                    continue;
                }
                let process = self.again(kind, log, h, step, start);
                let last = !log.contains_key(&(step, h, true));
                let _ = self.counts(kind, || process.fed(&bytes, last));
            }
        }
    }
}

impl Most {
    /// At each step of a batch, the two calls that end it in place of a reply.
    fn stopped(&mut self, log: &Log, h: usize, start: Start) {
        for step in log.keys().filter(|k| (k.1, k.2) == (h, true)).map(|k| k.0 + 1) {
            // Unless the variable FULL is set, a step takes one of the two, in turn.
            let taken =
                |&discloses: &bool| std::env::var_os("FULL").is_some() || discloses == (step % 2 == 0);
            for discloses in [false, true].into_iter().filter(taken) {
                let Process::Batch(party) = Most::default().again("", log, h, step, start) else { continue };
                let tags = vec![0; MARK * (party.early().ch.group.size() - 1)];
                self.counts("stop", || {
                    if discloses {
                        party.disclose().is_some()
                    } else {
                        party.handed(&tags) == Abort::OutOfTurn
                    }
                });
            }
        }
    }
}

/// What a start finds (a batch, for an online phase), and the start on a task or a request.
type Start<'a> =
    (&'a dyn Fn() -> Option<Batch>, &'a dyn Fn(Option<Batch>, &[u8]) -> Result<(Process, Vec<u8>), Abort>);

/// Empty, cut, longer, random, and with one bit changed at the start, in the middle and at the end.
fn forms(bytes: &[u8]) -> Vec<Vec<u8>> {
    let flip = |at: usize| {
        let mut out = bytes.to_vec();
        out.get_mut(at).into_iter().for_each(|byte| *byte ^= 1);
        out
    };
    let mut random = vec![0; bytes.len()];
    g("laws", &[bytes]).fill(&mut random);
    let (half, twice) = (bytes[..bytes.len() / 2].to_vec(), bytes.repeat(2));
    vec![vec![], half, twice, random, flip(0), flip(4), flip(bytes.len() / 2), flip(bytes.len().max(1) - 1)]
}

fn source(world: &World, h: usize, purpose: &str, number: u64) -> Source {
    Source::new(&world.seeds.get(purpose, h, number), world.nodes[h].hedge[..].try_into().unwrap(), 0)
}

fn kem(world: &World, h: usize) -> &[u8; 64] {
    world.nodes[h].kem[..].try_into().unwrap()
}

fn same_share(process: Process, world: &World, h: usize) {
    let Process::Ended(Some(share)) = process else { panic!("machine {h} ends with a share") };
    assert!(share.write()[..] == world.nodes[h].share.as_ref().unwrap().write()[..], "the share of {h}");
}

/// A sealed key generation among n machines, a move of the key by all of them to n others, and for each form of batch
/// a batch on all n with an online phase on all its attempts. The first and the last machine of each committee run
/// again, alone. A batch packs k values, with the least count of holders, or is plain.
fn replayed(t: usize, n: usize, attempts: usize, packs: &[usize], changes: bool) -> Most {
    let (mut world, mut most) = (World::new(2 * n, Seeds::Fixed("laws")), Most::default());
    let (committee, next): (Committee, Committee) = (world.committee(t, 0, n), world.committee(t, n, n));
    let (ends, all) = ([0, n - 1, n, 2 * n - 1], Vec::from_iter(1..=n as u8));
    let (on, log): (Shared, Log) = loop {
        common::forget(&mut world, 0..n);
        if let (Ok(on), log) = recorded(2 * n, &ends, |meter| world.keygen_once(meter, &committee, 0)) {
            break (on, log);
        }
    };
    for h in [0, n - 1] {
        let start = |_, task: &[u8]| {
            let source = source(&world, h, "keygen", 3 * world.count);
            KeyGen::start(&committee, kem(&world, h), task, &source).map(|(p, m)| (Process::Key(p, None), m))
        };
        same_share(most.again("key generation", &log, h, usize::MAX, (&|| None, &start)), &world, h);
        if changes {
            most.changed("key generation", &log, h, (&|| None, &start));
        }
    }
    let log = recorded(2 * n, &ends, |meter| world.reshare(meter, &on, 0, &all, &next, n).ok().unwrap()).1;
    for h in ends {
        let start = |_, task: &[u8]| {
            let (source, seed) = (source(&world, h, "reshare", 2 * world.count), kem(&world, h));
            let share = world.nodes[h].share.as_ref().unwrap();
            let started = if h < n {
                Reshare::give(share, &next, seed, task, &source)
            } else {
                Reshare::take(&on, &next, seed, task, &source)
            };
            started.map(|(p, m)| (Process::Move(p, None), m))
        };
        let end = most.again("move", &log, h, usize::MAX, (&|| None, &start));
        if h >= n {
            same_share(end, &world, h);
        }
        if changes {
            most.changed("move", &log, h, (&|| None, &start));
        }
    }
    for (&k, file) in
        packs.iter().map(|k| (k, false)).chain([(&packs[0], true)].into_iter().filter(|_| n < 128))
    {
        let task = Task::batch(&on, &all, attempts, k, if k == 0 { 0 } else { committee.least() }).unwrap();
        let (mut batch, log) =
            recorded(2 * n, &ends, |m| world.prepare(m, &on, 0, task.clone()).ok().unwrap());
        let (count, numbers, message) = (world.count, batch.left(), framed(b"", b"laws"));
        let online = recorded(2 * n, &ends, |meter| match file {
            false => world.sign(meter, &mut batch, 0, &task, &numbers, &message).ok().unwrap(),
            true => world.sign_key_file(meter, &mut batch, 0, &task, (&on, &[])).ok().unwrap(),
        });
        for h in [0, n - 1] {
            let changes = changes && (h == 0 && !file || std::env::var_os("FULL").is_some());
            let (share, kind) =
                (world.nodes[h].share.as_ref().unwrap(), if k == 0 { "plain" } else { "packed" });
            let start = |_, task: &[u8]| {
                Prepare::start(share, task, &source(&world, h, "prepare", count))
                    .map(|(p, m)| (Process::Batch(p), m))
            };
            let made = |most: &mut Most| match most.again(kind, &log, h, usize::MAX, (&|| None, &start)) {
                Process::Ready(batch) => batch,
                _ => panic!("machine {h} ends its batch"),
            };
            let holds = made(&mut most).is_some();
            if h == 0 && !file && (changes || attempts == 32) {
                most.stopped(&log, h, (&|| None, &start));
            }
            if changes && !file {
                most.changed(kind, &log, h, (&|| None, &start));
            }
            let sign = |batch: Option<Batch>, request: &[u8]| {
                let mut batch = batch.unwrap();
                let started = match file {
                    false => batch.sign(request, &message),
                    true => key_file::sign(&mut batch, share, &[], request),
                };
                started.map(|(p, m)| (Process::Phase(p, batch), m))
            };
            let again = || made(&mut Most::default());
            if holds {
                most.again("online", &online.1, h, usize::MAX, (&again, &sign));
            }
            if holds && changes {
                most.changed("online", &online.1, h, (&again, &sign));
            }
        }
    }
    most
}

/// The counts lie under a cap that grows with the parties and the attempts. A call of Hash, G, Prf or SHAKE reads at
/// most two points of the tables (MoulinMajority/Statement/Tables.lean), and the picks of 32 attempts add at most 2^10
/// calls at their worst. So the largest cap gives 2 (1,956 + 1,024) reads, fewer than 2^13.
fn capped(t: usize, n: usize, attempts: usize, packs: &[usize], changes: bool) {
    for (kind, count) in replayed(t, n, attempts, packs, changes).0 {
        println!("threshold {t}, {n} parties, {attempts} attempts, {kind}: at most {count} hashes in a call");
        assert!(count as usize <= 10 * n + 18 * attempts + 100, "{kind}: {count}");
    }
}

/// MoulinSealedBound.AdaptiveMoves.Whole.Replays: the code run again on the store of a machine and the calls that it
/// took gives the same messages, shares and batches, with few reads of the tables in each call.
#[test]
fn law_replays() {
    capped(3, 5, 4, &[0, 2], false);
}

/// The count of the same premise, on empty, cut, longer, random and changed tasks, replies and requests.
#[test]
fn law_replays_changed() {
    capped(3, 3, 4, &[0], true);
}

/// The same premise at the largest committees. runs/replays.txt holds the counts.
#[test]
#[ignore = "slow"]
fn law_replays_largest() {
    capped(3, 5, 4, &[0, 2], true);
    capped(3, 5, 32, &[0, 2], false);
    capped(7, 10, 32, &[0, 2], false);
    capped(17, 25, 32, &[0, 4], false);
    capped(3, 128, 32, &[0, 2, 63], false);
    capped(65, 128, 32, &[0, 2, 32], false);
    capped(128, 128, 32, &[0], false);
}

/// The caller in MoulinSealedBound/Moves/Statement.lean drops an old party with its last message. The module host does
/// so: after Leave each call on the process refuses, on each later reply and its changed forms, and makes no hash.
#[test]
fn law_old_party_dropped() {
    let (world, key) = (World::new(6, Seeds::Fixed("laws")), StoreKey::new(&[1; 64]).unwrap());
    let (old, new) = (world.committee(3, 0, 3), world.committee(3, 3, 3));
    let record = |i: usize| {
        let drawn =
            Keys::given(&key, kem(&world, i), world.nodes[i].hedge[..].try_into().unwrap(), order(&old));
        Keys::bind((&key, &drawn), &old, i as u8 + 1, None).unwrap()
    };
    let keys = |i| Keys::read(&key, &record(i)).unwrap();
    let (mut desk, task) = sealed::Keying::keygen(&old, true);
    let make = |i| {
        let approved = &mut Some(ToMake { to: old.hash() });
        Keying::make(approved, &old, (&keys(i), None), &task, source(&world, i, "make", 0)).unwrap()
    };
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..3).map(make).map(|(p, m)| (p, Some(m))).unzip();
    let mut stored = Vec::new();
    let on = loop {
        let reply = match desk.round(&sent).unwrap() {
            Turn::Reply(reply) => reply,
            Turn::Done(on, _) => break on,
        };
        for (i, party) in parties.iter_mut().enumerate() {
            sent[i] = Some(match party.round(&reply.to(i)).unwrap() {
                Keyed::Send(message) | Keyed::Leave(message) => message,
                Keyed::Store => {
                    stored.push(party.record(&key, (&record(i), None)).unwrap());
                    party.stored(&key, &stored[i]).unwrap()
                }
            });
        }
    };
    let (mut desk, task) = sealed::Keying::reshare(&on, &[1, 2, 3], &new, true).unwrap();
    let give = |i: usize| {
        let (kept, approved) =
            (Kept::read(&key, &stored[i]).unwrap(), &mut Some(ToGive { name: on.name, to: new.hash() }));
        Keying::give((&kept, approved), &new, &keys(i), &task, source(&world, i, "move", 0)).unwrap()
    };
    let take = |i| Reshare::take(&on, &new, kem(&world, i), &task, &source(&world, i, "move", 0)).unwrap();
    let (mut givers, mut sent): (Vec<_>, Vec<_>) = (0..3).map(give).map(|(p, m)| (p, Some(m))).unzip();
    let (mut takers, first): (Vec<_>, Vec<_>) = (3..6).map(take).map(|(p, m)| (p, Some(m))).unzip();
    sent.extend(first);
    let (mut left, mut tried) = ([false; 3], 0);
    loop {
        let (reply, last) = match desk.round(&sent).unwrap() {
            Turn::Reply(reply) => (reply, false),
            Turn::Done(_, reply) => (reply, true),
        };
        for (i, party) in givers.iter_mut().enumerate() {
            sent[i] = None;
            if !left[i] {
                match party.round(&reply.to(i)).unwrap() {
                    Keyed::Send(message) => sent[i] = Some(message),
                    Keyed::Leave(message) => (sent[i], left[i]) = (Some(message), true),
                    Keyed::Store => panic!("an old party stores nothing"),
                }
            }
            let later =
                (0..6).map(|p| reply.to(p)).flat_map(|bytes| forms(&bytes).into_iter().chain([bytes]));
            for bytes in Vec::from_iter(later.filter(|_| left[i])) {
                let before = sponges();
                let ends = [
                    party.round(&bytes).err(),
                    party.record(&key, (&bytes, None)).err(),
                    party.stored(&key, &bytes).err(),
                    party.confirm(&bytes).err(),
                ];
                assert!(ends == [Some(Abort::OutOfTurn); 4] && sponges() == before, "{ends:?}");
                tried += 1;
            }
        }
        if last {
            break;
        }
        for (p, party) in takers.iter_mut().enumerate() {
            let (Step::Send(message) | Step::Done(_, message)) = party.round(&reply.to(3 + p)).unwrap();
            sent[3 + p] = Some(message);
        }
    }
    assert!(left == [true; 3] && tried >= 3 * 2 * 54);
}
