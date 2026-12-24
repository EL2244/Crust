//! Packed batches and online phases under a coordinator that keeps what it sees and may lie.
use crate::majority_run;
use attacks_moulin_helped::at_zero;
use harness::{Meter, seed::Seeds};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_K;
use moulin_core::hash::Digest;
use moulin_core::lift::phase;
use moulin_core::pack::{Vector, read_values};
use moulin_core::pick::{Pick, pick};
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Online, Preparing, Turn, take};
use moulin_majority::sealed::{Chain, Opened, Prepare, Source, sealed_task};
use moulin_majority::sign::Batch;
use moulin_majority::wire::{Reply, reply};
use moulin_majority::{Abort, Step, prepare};
use resets::source;

/// A key from key generation, with the shares of the parties 1 to N.
pub struct Key {
    pub on: Shared,
    pub shares: Vec<Share>,
}

pub fn key(t: usize, n: usize) -> Key {
    let mut run = majority_run::World::new(n, Seeds::Fixed("signs"));
    let on = run.keygen(&mut Meter::new(n), &run.committee(t, 0, n), 0).ok().unwrap();
    Key { on, shares: run.nodes.into_iter().map(|node| node.share.unwrap()).collect() }
}

/// What the coordinator keeps of rounds 1 to 4: the opened messages and its replies, at the number of the round less 1.
pub struct Seen {
    pub task: Task,
    pub session: Digest,
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Reply>,
}

/// A ready batch at the coordinator and at each holder.
pub struct Ready {
    pub desk: Batch,
    pub held: Vec<Batch>,
}

/// The coordinator's lies: on the messages of a round before it computes on them, and on its reply.
pub struct Lies<'a> {
    pub hears: &'a dyn Fn(usize, &mut [Vec<u8>]),
    pub tells: &'a dyn Fn(usize, &mut Reply),
}

pub const NO_LIE: Lies = Lies { hears: &|_, _| {}, tells: &|_, _| {} };

/// A call on each item, side by side.
fn each<A: Send, B: Send>(items: &mut [A], call: impl Fn(usize, &mut A) -> B + Sync) -> Vec<B> {
    let call = &call;
    std::thread::scope(|s| {
        let running = Vec::from_iter(items.iter_mut().enumerate().map(|(i, x)| s.spawn(move || call(i, x))));
        running.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

fn message<T>(step: &Step<T>) -> Vec<u8> {
    let (Step::Send(message) | Step::Done(_, message)) = step;
    message.clone()
}

/// One batch on fresh draws. A test that fails at the coordinator does not stop it, so a refusal comes from a party.
pub fn batch(key: &Key, task: &Task, sealed: bool, draw: u64, lies: &Lies) -> (Seen, Result<Ready, Abort>) {
    let task = if sealed { sealed_task(task.clone()) } else { task.clone() };
    let strings = [0, 1].map(|k| source("signs-strings", k, draw));
    let (mut desk, bytes): (Preparing, _) = Preparing::start_on(&key.on, task.clone(), strings);
    let start = |i: usize| {
        let (share, seed) = (&key.shares[i], source("signs", i, draw));
        if sealed {
            Prepare::start(share, &bytes, &Source::new(&seed, &source("signs-hedge", i, 0), 0)).unwrap()
        } else {
            prepare::Prepare::start(share, &bytes, &seed).map(|(p, m)| (Prepare::unsealed(p), m)).unwrap()
        }
    };
    let (mut all, mut wire): (Vec<Prepare>, Vec<_>) = (0..task.group.size()).map(start).unzip();
    let mut seen = Seen { task, session: [0; 64], sent: Vec::new(), replies: Vec::new() };
    let mut chain = Chain::new(sealed);
    for round in 1.. {
        let (fields, group, set) =
            (desk.channel().fields().to_vec(), desk.group().clone(), &seen.task.group.old);
        let leaving = if desk.committing() { group.holders.len()..group.size() } else { 0..0 };
        let (heard, mut opened) = (Vec::from_iter(wire.into_iter().map(Some)), Opened::default());
        if chain.encrypts() {
            opened = chain.open(&group, set, &Vec::from_iter(leaving), &heard).ok().expect("true tags");
        } else {
            opened.messages = heard;
        }
        let mut sent = Vec::from_iter(opened.messages.iter().flatten().cloned());
        (lies.hears)(round, &mut sent);
        let read = Vec::from_iter(sent.iter().cloned().map(Some));
        let (mut out, done) = match desk.round(&read) {
            Ok(Turn::Reply(out)) => (out, None),
            Ok(Turn::Done(batch, out)) => (out, Some(batch)),
            Err(_) => {
                (reply(&fields, &group, &take(&fields, &group, set, &read).ok().unwrap(), &[], &[]), None)
            }
        };
        (lies.tells)(round, &mut out);
        seen.session = desk.channel().session;
        if round <= 4 {
            seen.sent.push(sent);
            seen.replies.push(out.clone());
        }
        let out = chain.wrap(&seen.session, &opened, out);
        all.truncate(desk.group().size());
        let steps = each(&mut all, |i, party| party.round(&out.to(i)));
        let steps = match steps.into_iter().collect::<Result<Vec<_>, _>>() {
            Ok(steps) => steps,
            Err(abort) => return (seen, Err(abort)),
        };
        wire = steps.iter().map(message).collect();
        if let Some(mut desk) = done {
            desk.ch.view = if sealed { chain.view } else { desk.ch.view };
            let held = steps.into_iter().filter_map(|s| if let Step::Done(b, _) = s { b } else { None });
            return (seen, Ok(Ready { desk, held: held.collect() }));
        }
    }
    unreachable!()
}

/// The values at 0 of the vector of count values that starts each message, from the first f + 1 senders.
fn opened<F: Scalar>(desk: &Batch, sent: &[Vec<u8>], count: usize) -> Vec<F> {
    let first = desk.ch.group.f + 1;
    let rows =
        Vec::from_iter(sent[..first].iter().map(|m| read_values::<F>(&m[..Vector::of::<F>(count).len()])));
    at_zero(&desk.ch.group.old[..first], &Vec::from_iter(rows.iter().map(|row| &row[..count])))
}

/// An attempt that got a challenge, with the value v that it opened.
pub struct Tested {
    pub number: usize,
    pub pick: Pick,
    pub v: Fp,
}

/// The six rounds on these attempts, with no lie. It gives what opened, and the signatures.
pub fn six(ready: &mut Ready, numbers: &[u8], m: &[u8]) -> (Vec<Tested>, Vec<Vec<u8>>) {
    let Ready { desk, held } = ready;
    let images =
        Vec::from_iter(numbers.iter().map(|&i| desk.attempts[i as usize].as_ref().unwrap().image.clone()));
    let (mut lead, request) = Online::start(desk, &desk.ch.group.old.clone(), numbers, m).unwrap();
    let (mut all, mut sent): (Vec<_>, Vec<_>) = held.iter_mut().map(|b| b.sign(&request, m).unwrap()).unzip();
    let (mut picks, mut tested) = (Vec::new(), Vec::new());
    for round in 1.. {
        if round == 2 {
            let w = opened::<Fq>(desk, &sent, LEN_K * numbers.len());
            for ((&i, w), image) in numbers.iter().zip(w.chunks(LEN_K)).zip(&images) {
                let phases = Vec::from_iter(w.iter().zip(image).map(|(&x, &y)| phase(x + y)));
                let picked = pick(&desk.table, desk.params.margin, &desk.key.mu(m), &phases);
                picks.extend(picked.map(|p| (i as usize, p)));
            }
        } else if round == 4 {
            let v = opened::<Fp>(desk, &sent, picks.len());
            tested.extend(picks.drain(..).zip(v).map(|((number, pick), v)| Tested { number, pick, v }));
        }
        match lead.round(desk, &Vec::from_iter(sent.into_iter().map(Some))).ok().unwrap() {
            Turn::Done(signatures, _) => return (tested, signatures),
            Turn::Reply(out) => {
                sent = each(&mut all, |i, p| message(&p.round(&held[i], &out.to(i)).unwrap()))
            }
        }
    }
    unreachable!()
}
