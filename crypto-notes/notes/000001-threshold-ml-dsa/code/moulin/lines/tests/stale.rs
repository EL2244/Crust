//! The old bytes of the stack that states take along in empty places.
#![allow(clippy::result_large_err)]
#[path = "../../majority/tests/painted/mod.rs"]
mod painted;
#[path = "../support/run.rs"]
mod run;

use harness::Meter;
use harness::seed::Seeds;
use moulin_core::hash::{encode, prf};
use moulin_lines::batch::{self, Lines};
use moulin_lines::host::{Held, Prepare, start, start_four, start_packed};
use moulin_lines::packed::{self, Packed};
use moulin_lines::sealed::Preparing;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Messages, Online, Turn};
use moulin_majority::host::{Kept, Keys, StoreKey};
use moulin_majority::prepare::Program;
use moulin_majority::sealed::{self, Source, Stop};
use moulin_majority::sign::Batch;
use moulin_majority::{Abort, Step};
use painted::{few, painted, started, step, within};
use run::majority::{World, framed};
use run::{SMALL, Small};

const ALL: [u8; 5] = [1, 2, 3, 4, 5];
const STRINGS: [[u8; 64]; 2] = [[1; 64], [2; 64]];

/// The record of a store, formed by hand, since this key generation gives no Kept.
fn stored(share: &Share) -> Kept {
    let bytes = encode(&[&share.write(), b""]);
    let tag: [u8; 64] = prf(&[7; 64], "m/1/store tag", &[&[1], b"share", &bytes]).bytes();
    let mut record = vec![0; bytes.len()];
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

/// The coordinator of a block, or that of moulin-majority for the batch of four.
trait Desk {
    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop>;
    fn readers(&self) -> &[u8];
}

impl<P: Program> Desk for Preparing<P> {
    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        self.round(messages)
    }

    fn readers(&self) -> &[u8] {
        &self.group().old
    }
}

impl Desk for sealed::Preparing {
    fn turn(&mut self, messages: &Messages) -> Result<Turn<Batch>, Stop> {
        self.round(messages)
    }

    fn readers(&self) -> &[u8] {
        &self.group().old
    }
}

fn blocks<P: Program>(on: &Shared, task: Task) -> (Preparing<P>, Vec<u8>) {
    Preparing::start(on, task, &SMALL, STRINGS, true)
}

/// A sealed batch on all five parties, and a phase on one attempt that fails at the first holder.
fn life<P: Program, D: Desk>(
    on: &Shared,
    lead: impl FnOnce() -> (D, Vec<u8>),
    start: impl Fn(usize, &[u8], Source) -> Result<(Prepare<P>, Vec<u8>), Abort>,
) {
    let (mut desk, bytes) = started(lead);
    let source = |p: usize| Source::new(&[p as u8; 64], &[9 + p as u8; 64], 0);
    let first = |p: usize| started(|| start(p, &bytes, source(p)).unwrap());
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).map(first).map(|(x, m)| (x, Some(m))).unzip();
    few("the start of a batch");
    let mut held: Vec<Held> = Vec::new();
    let mut batch = loop {
        let (reply, done) = match step(&mut *desk, |desk| desk.turn(&messages)).ok().unwrap() {
            Turn::Reply(reply) => (reply, None),
            Turn::Done(batch, reply) => (reply, Some(batch)),
        };
        messages.clear();
        for (p, &i) in desk.readers().iter().enumerate() {
            let next = |party: &mut Prepare<P>| Box::new(party.round(&reply.to(p)).unwrap());
            let mut out = step(&mut *parties[i as usize - 1], next);
            step(&mut *out, |_| ());
            let (message, own) = match *out {
                Step::Send(message) => (message, None),
                Step::Done(own, message) => (message, own),
            };
            messages.push(Some(message));
            held.extend(own);
        }
        if let Some(batch) = done {
            break batch;
        }
    };
    painted(|| drop((parties, desk)));
    few("a batch");
    let (number, message) = ([batch.left()[0]], framed(b"c", b"m"));
    let request = match held.len() {
        5 => Online::start(&mut batch, &ALL, &number, &message),
        _ => packed::ask(&mut batch, &SMALL, &ALL, 0, &number, &message),
    };
    let request = request.unwrap().1;
    let own = &mut *held[0];
    let mut phase = step(own, |own| Box::new(own.sign(&on.name, &request, b"c", b"m").unwrap())).0;
    assert!(step(own, |own| own.round(&mut phase, &[1]).is_err()));
    painted(|| drop((phase, held)));
    few("a failed phase");
}

/// A sealed plain batch in which one bit of the sixth message of party 2 turns. It gives the number of those who answer
/// handed tags and of those who disclose.
fn failed(on: &Shared, kept: &[Kept], at: usize) -> (usize, usize) {
    let task = batch::task(on, &ALL, &SMALL).unwrap();
    let (mut desk, bytes) = started(|| blocks::<Lines<Small>>(on, task));
    let source = |p: usize| Source::new(&[p as u8; 64], &[9 + p as u8; 64], 0);
    let first =
        |p: usize| started(|| start::<Small>(&kept[p], &keys(&kept[p], p), &bytes, source(p), 5).unwrap());
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).map(first).map(|(x, m)| (x, Some(m))).unzip();
    for round in 0.. {
        if round == 5 {
            messages[1].as_mut().unwrap()[at] ^= 1;
        }
        let reply = match step(&mut *desk, |desk| desk.round(&messages)) {
            Ok(Turn::Reply(reply)) => reply,
            Err(Stop::Hand(hand)) => {
                // The last place in the coordinator's list of messages can keep 16 such bytes.
                within(if at == 150 { 16 } else { 8 }, "a round whose message does not open");
                let mut answers = 0;
                for (party, tags) in parties.into_iter().zip(hand) {
                    answers +=
                        painted(|| !tags.is_empty() && party.handed(&tags) == Abort::Complaint(2)) as usize;
                }
                painted(|| drop(desk));
                few("handed tags");
                return (answers, 0);
            }
            Err(Stop::Failed(Failure::Disclose)) => {
                let shown = Vec::from_iter(parties.into_iter().map(|party| painted(|| party.disclose())));
                assert_eq!(painted(|| desk.identify(&shown)).cheaters, [2]);
                few("disclosures and the replay");
                return (0, shown.iter().flatten().count());
            }
            _ => panic!("the batch fails in one of these ways"),
        };
        for p in 0..5 {
            messages[p] = step(&mut *parties[p], |party| match party.round(&reply.to(p)) {
                Ok(Step::Send(message) | Step::Done(_, message)) => Some(message),
                Err(_) => None,
            });
        }
    }
    unreachable!()
}

#[test]
fn a_state_takes_few_old_bytes_of_the_stack_along() {
    let mut world = World::new(5, Seeds::Run(12));
    let committee = world.committee(3, 0, 5);
    let on = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let kept = Vec::from_iter(world.nodes.iter().map(|node| stored(node.share.as_ref().unwrap())));
    let (plain, packed) =
        (batch::task(&on, &ALL, &SMALL).unwrap(), packed::task(&on, &ALL, &SMALL, 2, 3).unwrap());
    life(
        &on,
        || blocks::<Lines<Small>>(&on, plain),
        |p, task, source| start::<Small>(&kept[p], &keys(&kept[p], p), task, source, 5),
    );
    life(
        &on,
        || blocks::<Packed<Small>>(&on, packed),
        |p, task, source| start_packed::<Small>(&kept[p], &keys(&kept[p], p), task, source, [5, 2]),
    );
    let four = Task::batch(&on, &ALL, 4, 0, 0).unwrap();
    life(
        &on,
        || sealed::Preparing::start(&on, four, STRINGS, true),
        |p, task, source| start_four(&kept[p], &keys(&kept[p], p), task, source),
    );
    assert_eq!(failed(&on, &kept, 250), (0, 5), "a false product");
    for at in [0, 150] {
        assert_eq!(failed(&on, &kept, at), (1, 0), "a false view tag for the first or the last party");
    }
}
