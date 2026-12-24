//! The module host on plain and packed batches and on the batch of four: each refusal beside a twin that signs.
#![allow(clippy::result_large_err)]
#[path = "../../majority/tests/painted/mod.rs"]
mod painted;
#[path = "../support/run.rs"]
mod run;

use harness::seed::Seeds;
use harness::{Meter, stock};
use moulin_core::hash::{encode, prf};
use moulin_lines::host::{Held, Prepare, start, start_four, start_packed};
use moulin_lines::sealed::Preparing;
use moulin_lines::{batch, four, packed};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Messages, Online, Turn};
use moulin_majority::host::{Kept, Keys, StoreKey};
use moulin_majority::prepare::Program;
use moulin_majority::sealed::{self, Source, sealed_task};
use moulin_majority::sign::Batch;
use moulin_majority::{Abort, Step, key_file};
use run::majority::{World, framed};
use run::{SMALL, Small};

const ALL: [u8; 5] = [1, 2, 3, 4, 5];

type Started<P> = Result<(Prepare<P>, Vec<u8>), Abort>;

fn tag(kind: &[u8], bytes: &[u8]) -> [u8; 64] {
    prf(&[7; 64], "m/1/store tag", &[&[1], kind, bytes]).bytes()
}

/// The record of a store, formed by hand, since this key generation gives no Kept.
fn stored(share: &Share, old: &[u8]) -> Kept {
    let bytes = encode(&[&share.write(), old]);
    let (tag, mut record) = (tag(b"share", &bytes), vec![0; bytes.len()]);
    prf(&[7; 64], "m/1/store stream", &[&tag]).fill(&mut record);
    record.iter_mut().zip(&bytes[..]).for_each(|(x, y)| *x ^= y);
    Kept::read(&StoreKey::new(&[7; 64]).unwrap(), &[&record[..], &tag].concat()).unwrap()
}

/// New keys in place of lost ones, with the hedge of the sources.
fn keys(own: &Kept, p: usize) -> Keys {
    let key = StoreKey::new(&[7; 64]).unwrap();
    let stored = Keys::given(&key, &[99; 64], &[9 + p as u8; 64], 0);
    Keys::read(&key, &Keys::replace((&key, &stored), &own.public().committee).unwrap()).unwrap()
}

fn keyed() -> (Shared, Vec<Kept>) {
    let mut world = World::new(5, Seeds::Run(12));
    let committee = world.committee(3, 0, 5);
    let shared = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let kept = world.nodes.iter().map(|node| stored(node.share.as_ref().unwrap(), b"")).collect();
    (shared, kept)
}

/// A sealed batch on all five parties. It gives the coordinator's batch and those of the holders.
fn ready<P: Program>(
    on: &Shared,
    task: Task,
    start: impl Fn(usize, &[u8], Source) -> Started<P>,
) -> (Batch, Vec<Held>) {
    let (mut desk, bytes) = Preparing::<P>::start(on, task, &SMALL, [[1; 64], [2; 64]], true);
    carried(|messages| (desk.round(messages).ok().unwrap(), desk.group().old.clone()), &bytes, start)
}

/// The same with the batch of four, which the coordinator of moulin-majority leads.
fn of_four(on: &Shared, kept: &[Kept]) -> (Batch, Vec<Held>) {
    let task = Task::batch(on, &ALL, 4, 0, 0).unwrap();
    let (mut desk, bytes): (sealed::Preparing, _) =
        sealed::Preparing::start(on, task, [[1; 64], [2; 64]], true);
    let turn = |messages: &Messages| (desk.round(messages).ok().unwrap(), desk.group().old.clone());
    carried(turn, &bytes, |p, task, source| start_four(&kept[p], &keys(&kept[p], p), task, source))
}

fn source(p: usize) -> Source {
    Source::new(&[p as u8; 64], &[9 + p as u8; 64], 0)
}

/// The rounds of a batch. The desk gives its turn and the indices of the parties that take the reply.
fn carried<P: Program>(
    mut desk: impl FnMut(&Messages) -> (Turn<Batch>, Vec<u8>),
    bytes: &[u8],
    start: impl Fn(usize, &[u8], Source) -> Started<P>,
) -> (Batch, Vec<Held>) {
    let first = |p: usize| start(p, bytes, source(p)).unwrap();
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).map(first).map(|(x, m)| (x, Some(m))).unzip();
    let mut held = Vec::new();
    loop {
        let (turn, readers) = desk(&messages);
        let (reply, done) = match turn {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(batch, reply) => (reply, Some(batch)),
        };
        messages.clear();
        for (p, &i) in readers.iter().enumerate() {
            messages.push(Some(match parties[i as usize - 1].round(&reply.to(p)).unwrap() {
                Step::Send(message) => message,
                Step::Done(own, message) => {
                    held.extend(own);
                    message
                }
            }));
        }
        if let Some(batch) = done {
            return (batch, held);
        }
    }
}

/// One phase, in which holder 0 gets a reply with one bit changed if spoiled is set. It gives the signatures.
fn phase(
    on: &Shared,
    batch: &Batch,
    asked: (Online, Vec<u8>),
    held: &mut [Held],
    spoiled: bool,
) -> Vec<Vec<u8>> {
    let (mut desk, mut other) = (asked.0, on.name);
    other[0] ^= 1;
    let (mut phases, mut messages) = (Vec::new(), Vec::new());
    for own in held.iter_mut() {
        assert_eq!(*own.sharing(), on.name);
        assert_eq!(own.sign(&other, &asked.1, b"c", b"m").err(), Some(Abort::Task), "another sharing");
        assert_eq!(own.sign(&on.name, &asked.1, b"", b"cm").err(), Some(Abort::Task), "another context");
        let (phase, first) = own.sign(&on.name, &asked.1, b"c", b"m").expect("the twin");
        phases.push(phase);
        messages.push(Some(first));
    }
    let mut ended = vec![false; held.len()];
    let signatures = loop {
        let reply = match desk.round(batch, &messages) {
            Ok(Turn::Reply(reply)) => reply,
            Ok(Turn::Done(signatures, _)) => break signatures,
            Err(_) => break Vec::new(),
        };
        for p in 0..held.len() {
            let mut got = reply.to(p);
            got[8] ^= (spoiled && p == 0) as u8;
            let step = held[p].round(&mut phases[p], &got);
            ended[p] = !matches!(step, Ok(Step::Send(_)));
            messages[p] = match step {
                Ok(Step::Send(message) | Step::Done((), message)) => Some(message),
                Err(_) => None,
            };
        }
    };
    // An erased phase holds the lists of its parties alone.
    assert_eq!(Vec::from_iter(phases.into_iter().map(|phase| painted::heap(phase) < 64)), ended);
    signatures
}

#[test]
fn a_plain_batch_signs_for_its_sharing_alone() {
    let (on, kept) = keyed();
    let task = batch::task(&on, &ALL, &SMALL).unwrap();
    let (mut batch, mut held) =
        ready(&on, task, |p, task, source| start::<Small>(&kept[p], &keys(&kept[p], p), task, source, 5));
    let left = batch.left();
    let asked = Online::start(&mut batch, &ALL, &left, &framed(b"c", b"m")).unwrap();
    // A context of 257 bytes would read as one of a single byte.
    let long = [&b"c"[..], &[0; 256]].concat();
    let request = batch.request(&left, &framed(b"c", &[0; 256]), &[]);
    assert_eq!(held[0].sign(&on.name, &request, &long, b"").err(), Some(Abort::Task));
    let empty = batch.request(&left, &framed(b"", &[0; 256]), &[]);
    assert_eq!(
        held[0].sign(&on.name, &empty, &[0; 256], b"").err(),
        Some(Abort::Task),
        "256 bytes read as none"
    );
    let signatures = phase(&on, &batch, asked, &mut held, false);
    stock::assert_verifies(
        on.key.bytes(),
        b"c",
        b"m",
        signatures.first().expect("a signature on these seeds"),
    );
}

#[test]
fn a_failed_phase_drops_each_block_of_a_packed_batch() {
    let (on, kept) = keyed();
    let task = packed::task(&on, &ALL, &SMALL, 2, 3).unwrap();
    let (mut batch, mut held) = ready(&on, task, |p, task, source| {
        start_packed::<Small>(&kept[p], &keys(&kept[p], p), task, source, [5, 2])
    });
    let (message, mut signed) = (framed(b"c", b"m"), 0);
    for (s, numbers) in [(0, &[0, 1, 2][..]), (1, &[0, 1])] {
        let asked = packed::ask(&mut batch, &SMALL, &ALL, s, numbers, &message).unwrap();
        for signature in phase(&on, &batch, asked, &mut held, false) {
            stock::assert_verifies(on.key.bytes(), b"c", b"m", &signature);
            signed += 1;
        }
    }
    assert!(signed > 0, "five attempts sign on these seeds");
    let request = packed::ask(&mut batch, &SMALL, &ALL, 1, &[2], &message).unwrap().1;
    let mut beside = held[0].sign(&on.name, &request, b"c", b"m").unwrap().0;
    let asked = packed::ask(&mut batch, &SMALL, &ALL, 0, &[3], &message).unwrap();
    assert!(phase(&on, &batch, asked, &mut held, true).is_empty());
    let request = packed::ask(&mut batch, &SMALL, &ALL, 1, &[3], &message).unwrap().1;
    assert_eq!(held[0].sign(&on.name, &request, b"c", b"m").err(), Some(Abort::OutOfTurn));
    assert!(held[1].sign(&on.name, &request, b"c", b"m").is_ok(), "the control: a holder whose tests passed");
    assert!(held[1].round(&mut beside, &[0; 4]).err() == Some(Abort::Task) && beside.live() == 1);
    assert!(held[0].round(&mut beside, &[0; 4]).err() == Some(Abort::OutOfTurn) && beside.live() == 0);
    // The dropped batch leaves the phase of another place as it is.
    let mut foreign = held[2].sign(&on.name, &request, b"c", b"m").unwrap().0;
    assert!(held[0].round(&mut foreign, &[0; 4]).err() == Some(Abort::Task) && foreign.live() == 1);
}

#[test]
fn a_batch_that_fails_or_ends_is_dropped_and_strings_are_wiped() {
    let (on, kept) = keyed();
    let task = packed::task(&on, &ALL, &SMALL, 2, 3).unwrap();
    // The strings are the paint of the search.
    let strings = [[0xa5; 64]; 2];
    let mut desk =
        Box::new(Preparing::<packed::Packed<Small>>::start(&on, task.clone(), &SMALL, strings, true).0);
    painted::step(&mut *desk, |_| ());
    painted::painted(|| drop(desk));
    painted::within(16, "the strings");
    let (mut desk, bytes) =
        Preparing::<packed::Packed<Small>>::start(&on, task, &SMALL, [[1; 64], [2; 64]], true);
    let first =
        |p: usize| start_packed::<Small>(&kept[p], &keys(&kept[p], p), &bytes, source(p), [5, 2]).unwrap();
    let mut failing = first(0).0;
    assert_eq!(failing.round(&[1]).err(), Some(Abort::Malformed));
    assert!(painted::heap(failing) == 0 && painted::heap(first(0).0) > 10_000);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        (0..5).map(first).map(|(x, m)| (Some(x), Some(m))).unzip();
    while parties.iter().any(Option::is_some) {
        let (Turn::Reply(reply) | Turn::Done(_, reply)) = desk.round(&messages).ok().unwrap();
        messages.clear();
        for (p, &i) in desk.group().old.iter().enumerate() {
            let place = &mut parties[i as usize - 1];
            messages.push(Some(match place.as_mut().unwrap().round(&reply.to(p)).unwrap() {
                Step::Send(message) => message,
                Step::Done(_, message) => {
                    assert_eq!(painted::heap(place.take()), 0, "party {i}");
                    message
                }
            }));
        }
    }
}

#[test]
fn a_plain_batch_signs_the_key_file_under_its_mark() {
    let ((on, kept), old, key) = (keyed(), [5; 64], StoreKey::new(&[7; 64]).unwrap());
    let kept = Vec::from_iter(kept.iter().map(|own| stored(own.share(), &old)));
    let task = batch::task(&on, &ALL, &SMALL).unwrap();
    let (mut batch, mut held) =
        ready(&on, task, |p, task, source| start::<Small>(&kept[p], &keys(&kept[p], p), task, source, 5));
    let (left, report, mark) = (batch.left(), key_file::report(&on, &old), tag(b"mark", &on.name));
    let ask = |report: &[u8]| batch.request(&left, &key_file::message(report), &[]);
    // The same points and pair keys under another name, with the mark of that name.
    let mut other = Share::read(&kept[0].share().write()).unwrap();
    other.public.name[0] ^= 1;
    let (request, named) = (ask(&key_file::report(&other.public, &old)), tag(b"mark", &other.public.name));
    let refused = Some(Abort::Task);
    assert_eq!(held[0].sign_key_file(&stored(&other, &old), &key, &named, &request).err(), refused);
    assert_eq!(held[0].sign_key_file(&kept[0], &key, &named, &ask(&report)).err(), refused, "another mark");
    let none = ask(&key_file::report(&on, b""));
    assert_eq!(held[0].sign_key_file(&kept[0], &key, &mark, &none).err(), refused, "another old name");
    files(&on, &kept, &old, &mut batch, &mut held);
}

/// All holders sign the key file on the attempts that are left, and the file reads.
fn files(on: &Shared, kept: &[Kept], old: &[u8], batch: &mut Batch, held: &mut [Held]) {
    let (key, mark, left) = (StoreKey::new(&[7; 64]).unwrap(), tag(b"mark", &on.name), batch.left());
    let (mut desk, request) = key_file::ask(batch, &ALL, &left, &key_file::report(on, old)).unwrap();
    let (mut phases, mut messages): (Vec<_>, Vec<_>) = (0..5)
        .map(|p| held[p].sign_key_file(&kept[p], &key, &mark, &request).expect("the twin"))
        .map(|(phase, first)| (phase, Some(first)))
        .unzip();
    let signatures = loop {
        match desk.round(batch, &messages).ok().unwrap() {
            Turn::Done(signatures, _) => break signatures,
            Turn::Reply(reply) => (0..5).for_each(|p| {
                let (Step::Send(message) | Step::Done((), message)) =
                    held[p].round(&mut phases[p], &reply.to(p)).unwrap();
                messages[p] = Some(message);
            }),
        }
    };
    let file = key_file::write(on, old, signatures.first().expect("a signature on these seeds"));
    assert!(key_file::read(&file).is_some_and(|(read, before)| read.name == on.name && before == old));
}

#[test]
fn a_packed_batch_signs_no_key_file() {
    let ((on, kept), key) = (keyed(), StoreKey::new(&[7; 64]).unwrap());
    let task = packed::task(&on, &ALL, &SMALL, 2, 3).unwrap();
    let (mut batch, mut held) = ready(&on, task, |p, task, source| {
        start_packed::<Small>(&kept[p], &keys(&kept[p], p), task, source, [5, 2])
    });
    let request = key_file::ask(&mut batch, &ALL, &[0], &key_file::report(&on, b"")).unwrap().1;
    let (p, mark) = (batch.ch.group.old[0] as usize - 1, tag(b"mark", &on.name));
    assert_eq!(held[0].sign_key_file(&kept[p], &key, &mark, &request).err(), Some(Abort::Task));
}

#[test]
fn the_batch_of_four_signs_messages_and_the_key_file() {
    let (on, kept) = keyed();
    let (mut batch, mut held) = of_four(&on, &kept);
    let left = batch.left();
    let asked = Online::start(&mut batch, &ALL, &left, &framed(b"c", b"m")).unwrap();
    let signatures = phase(&on, &batch, asked, &mut held, false);
    let signature = signatures.first().expect("a signature on these seeds");
    stock::assert_verifies(on.key.bytes(), b"c", b"m", signature);
    let (mut batch, mut held) = of_four(&on, &kept);
    files(&on, &kept, b"", &mut batch, &mut held);
}

#[test]
fn the_batch_of_four_takes_no_other_form() {
    let ((on, kept), no) = (keyed(), Some(Abort::Task));
    let inner = |attempts, k, w| Task::batch(&on, &ALL, attempts, k, w).unwrap();
    // The host's call, which runs the sealed layer, and the call with no layer, each on the task in its form.
    let ours = |task: Task| {
        let plain = four::start_unsealed(kept[0].share(), &task.write(), &[1; 64]).err();
        [start_four(&kept[0], &keys(&kept[0], 0), &sealed_task(task).write(), source(0)).err(), plain]
    };
    let theirs = |task| {
        moulin_majority::host::Prepare::start(
            &kept[0],
            &keys(&kept[0], 0),
            &sealed_task(task).write(),
            source(0),
        )
        .err()
    };
    assert_eq!(ours(inner(4, 0, 0)), [None; 2], "the twin");
    for (attempts, k, w) in [(8, 0, 0), (32, 0, 0), (4, 2, 3), (4, 2, 5)] {
        assert_eq!(theirs(inner(attempts, k, w)), None, "the call of moulin-majority takes it");
        assert_eq!(ours(inner(attempts, k, w)), [no; 2]);
    }
    let block = batch::task(&on, &ALL, &SMALL).unwrap();
    assert_eq!((block.attempts, ours(block)), (4, [no; 2]), "a block of four attempts");
    let (plain, sealed) = (inner(4, 0, 0).write(), sealed_task(inner(4, 0, 0)).write());
    assert_eq!(start_four(&kept[0], &keys(&kept[0], 0), &plain, source(0)).err(), no, "a task with no layer");
    assert_eq!(four::start_unsealed(kept[0].share(), &sealed, &[1; 64]).err(), no, "a task with the layer");
}

#[test]
fn each_start_refuses_the_own_key_at_another_index() {
    let (on, kept) = keyed();
    let world = World::new(6, Seeds::Run(12));
    let plain = sealed_task(batch::task(&on, &ALL, &SMALL).unwrap()).write();
    let blocks = sealed_task(packed::task(&on, &ALL, &SMALL, 2, 3).unwrap()).write();
    let four = sealed_task(Task::batch(&on, &ALL, 4, 0, 0).unwrap()).write();
    for (i, due) in [(0, None), (1, Some(Abort::Task)), (4, Some(Abort::Task)), (5, None)] {
        let (key, kem) = (StoreKey::new(&[7; 64]).unwrap(), world.nodes[i].kem[..].try_into().unwrap());
        let stored = (&key, &Keys::given(&key, kem, &[9; 64], 0)[..]);
        let bound =
            Keys::bind(stored, &on.committee, i as u8 + 1, None).or(Keys::replace(stored, &on.committee));
        let own = &Keys::read(&key, &bound.unwrap()).unwrap();
        assert_eq!(start::<Small>(&kept[0], own, &plain, source(0), 5).err(), due);
        assert_eq!(start_packed::<Small>(&kept[0], own, &blocks, source(0), [5, 2]).err(), due);
        assert_eq!(start_four(&kept[0], own, &four, source(0)).err(), due);
        assert_eq!(start_four(&kept[0], own, &four, source(1)).err(), Some(Abort::Task), "another hedge");
    }
}

#[test]
fn the_batch_of_four_needs_a_whole_share_of_moulin_majority() {
    let (on, kept) = keyed();
    let admits =
        |share: &Share| four::admit(share, &Task::batch(&share.public, &ALL, 4, 0, 0).unwrap().write());
    let copy = || Share::read(&kept[0].share().write()).unwrap();
    let (mut short, mut other, mut form) = (copy(), copy(), on.committee.form().clone());
    assert!(admits(&short).is_ok(), "the twin");
    short.pair_keys.clear();
    assert_eq!(admits(&short).err(), Some(Abort::Task), "no pair keys");
    form.version = b"another".to_vec();
    other.public.committee = Committee::with(on.committee.bytes(), form).unwrap();
    assert_eq!(admits(&other).err(), Some(Abort::Task), "a key of another protocol on this engine");
}
