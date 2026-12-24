//! The run that ct.sh checks for branches and addresses on secrets: the maps of both profiles at full size on secret
//! shares, and then the module host on small blocks, plain and packed, and on the batch of four, with signatures and
//! key files.
#![allow(clippy::result_large_err)]
#[path = "../support/run.rs"]
mod run;

use harness::meter::Replies;
use harness::seed::Seeds;
use harness::{Hop, Meter, Phase, To};
use moulin_core::field::Fp;
use moulin_core::hash::{Digest, g};
use moulin_lines::host::{Held, Prepare, Ready, start, start_four, start_packed};
use moulin_lines::paley::Paley;
use moulin_lines::profile::{D18, D35, Profile};
use moulin_lines::sealed::Preparing;
use moulin_lines::{batch, packed, signs, sums};
use moulin_majority::committee::{Committee, Shared, Task};
use moulin_majority::coordinator::{Failure, Messages, Online, Turn};
use moulin_majority::host::{Kept, Keyed, Keying, Keys, StoreKey, ToMake, order};
use moulin_majority::prepare::Program;
use moulin_majority::sealed::{self, Source, Stop};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step, key_file};
use run::{SMALL, Small};

const SEEDS: Seeds = Seeds::Fixed("ct");
const ALL: [u8; 5] = [1, 2, 3, 4, 5];

type Started<T> = Result<(T, Vec<u8>), Abort>;
/// The batches of coordinator and holders, or how a failed batch ended and at how many parties.
type Made = Result<(Batch, Vec<Option<Held>>), (&'static str, usize)>;

fn maps(p: &Profile) {
    let mut stream = g("lines/test/shares", &[&SEEDS.get::<32>("shares", 0, p.directions as u64)]);
    let shares = Vec::from_iter((0..p.outer()).map(|_| Fp::reduce(u64::from_le_bytes(stream.bytes()))));
    let (short, long) = sums::factors(p, &signs::expand(p, &[1; 64], &[2; 192]), &shares);
    let paley = Paley::new(p.lines());
    std::hint::black_box((paley.apply(&short), paley.apply_transposed(&long)));
}

/// A host with its keys, its store key, its share as key generation gave it, and the mark.
struct Host {
    keys: Keys,
    key: StoreKey,
    kept: Box<Kept>,
    mark: Digest,
}

fn source(purpose: &str, i: usize, number: u64) -> Source {
    Source::new(&SEEDS.get(purpose, i, number), &SEEDS.get("hedge", i, 0), 0)
}

fn strings(purpose: &str, number: u64) -> [[u8; 64]; 2] {
    [0, 1].map(|k| SEEDS.get(purpose, k, number))
}

fn heard(replies: Replies<Abort>) -> Vec<Option<Vec<u8>>> {
    replies.into_iter().map(Result::ok).collect()
}

fn places(set: &[u8]) -> Vec<usize> {
    set.iter().map(|&i| i as usize - 1).collect()
}

fn each(reply: &Reply, count: usize) -> Vec<Vec<u8>> {
    (0..count).map(|p| reply.to(p)).collect()
}

fn keyed(meter: &mut Meter, committee: &Committee) -> (Shared, Vec<Host>) {
    meter.begin(Phase::Keygen);
    let (mut desk, task) = sealed::Keying::keygen(committee, true);
    let key = |i| StoreKey::new(&SEEDS.get("store", i, 0)).unwrap();
    let record = |i: usize| {
        let stored =
            Keys::given(&key(i), &SEEDS.get("kem", i, 0), &SEEDS.get("hedge", i, 0), order(committee));
        Keys::bind((&key(i), &stored), committee, i as u8 + 1, None).unwrap()
    };
    let keys = |i: usize| Keys::read(&key(i), &record(i)).unwrap();
    let mut parties = Vec::from_iter((0..5).map(|i| (key(i), None, None)));
    let mut messages = heard(meter.round(&places(&ALL), &mut parties, To::All(&task), |i, party, task| {
        let approved = &mut Some(ToMake { to: committee.hash() });
        let (run, first) = Keying::make(approved, committee, (&keys(i), None), task, source("key", i, 0))?;
        party.1 = Some(run);
        Ok(first)
    }));
    loop {
        match desk.round(&messages).expect("a key on these seeds") {
            Turn::Reply(reply) => {
                let replies = each(&reply, 5);
                let got = meter.round(&places(&ALL), &mut parties, To::Each(&replies), |i, party, bytes| {
                    let (key, run) = (&party.0, party.1.as_mut().unwrap());
                    match run.round(bytes)? {
                        Keyed::Send(message) | Keyed::Leave(message) => Ok(message),
                        Keyed::Store => {
                            let stored = run.record(key, (&record(i), None))?;
                            party.2 = Kept::read(key, &stored).map(Box::new);
                            run.stored(key, &stored)
                        }
                    }
                });
                messages = heard(got);
            }
            Turn::Done(on, reply) => {
                let host = |(p, (key, run, kept)): (usize, (_, Option<Keying>, Option<_>))| {
                    let mark = run.unwrap().confirm(&reply.to(p)).unwrap();
                    Host { keys: keys(p), key, kept: kept.unwrap(), mark }
                };
                return (on, parties.into_iter().enumerate().map(host).collect());
            }
        }
    }
}

/// The rounds of a batch. The desk gives its turn and the indices of the parties that take the reply. After a failure
/// the parties answer handed tags or disclose.
fn carried<P: Program + Send>(
    meter: &mut Meter,
    (set, task): (&[u8], &[u8]),
    mut desk: impl FnMut(&Messages) -> (Result<Turn<Batch>, Stop>, Vec<u8>),
    start: impl Fn(usize, &[u8]) -> Started<Prepare<P>> + Sync,
) -> Made {
    meter.begin(Phase::Offline);
    let mut parties = Vec::from_iter((0..5).map(|_| (None, None)));
    let mut messages = heard(meter.round(&places(set), &mut parties, To::All(task), |i, party, task| {
        let (run, first) = start(i, task)?;
        party.0 = Some(run);
        Ok(first)
    }));
    let step = |_, party: &mut (Option<Prepare<P>>, Option<Held>), bytes: &[u8]| {
        Ok(match party.0.as_mut().unwrap().round(bytes)? {
            Step::Send(message) => message,
            Step::Done(ready, message) => {
                party.1 = ready;
                message
            }
        })
    };
    loop {
        let (turn, readers) = desk(&messages);
        let at = places(&readers);
        match turn {
            Ok(Turn::Reply(reply)) => {
                messages = heard(meter.round(&at, &mut parties, To::Each(&each(&reply, at.len())), step))
            }
            Ok(Turn::Done(batch, reply)) => {
                meter.round(&at, &mut parties, To::Each(&each(&reply, at.len())), step);
                return Ok((batch, parties.into_iter().map(|party| party.1).collect()));
            }
            Err(Stop::Hand(hand)) => {
                let shut = (0..hand.len()).filter(|&p| !hand[p].is_empty());
                let (ids, tags): (Vec<_>, Vec<_>) = shut.map(|p| (at[p], hand[p].clone())).unzip();
                let got = meter.round(&ids, &mut parties, To::Each(&tags), |_, party, tags| {
                    Err(party.0.take().unwrap().handed(tags))
                });
                return Err(("handed", got.len()));
            }
            Err(Stop::Failed(Failure::Disclose)) => {
                let got = meter.round(&at, &mut parties, To::All(&[]), |_, party, _| {
                    party.0.take().and_then(Prepare::disclose).ok_or(Abort::OutOfTurn)
                });
                return Err(("disclosed", heard(got).iter().flatten().count()));
            }
            Err(Stop::Failed(_)) => panic!("no run here ends in another way"),
        }
    }
}

fn blocks<P: Program + Send>(
    meter: &mut Meter,
    on: &Shared,
    task: Task,
    start: impl Fn(usize, &[u8]) -> Started<Prepare<P>> + Sync,
) -> Made {
    let set = task.group.old.clone();
    let (mut desk, bytes) =
        Preparing::<P>::start(on, task, &SMALL, strings("blocks", meter.of(Phase::Offline).begun), true);
    carried(meter, (&set, &bytes), |messages| (desk.round(messages), desk.group().old.clone()), start)
}

/// One phase at the holders. It gives the number of signatures, or None after a failure.
fn phase(
    meter: &mut Meter,
    (batch, held): (&Batch, &mut [Option<Held>]),
    (mut desk, request): (Online, Vec<u8>),
    start: impl Fn(usize, &mut Ready, &[u8]) -> Started<Signing> + Sync,
) -> Option<usize> {
    meter.begin(Phase::Online);
    let at = Vec::from_iter((0..5).filter(|&i| held[i].is_some()));
    let mut parties = Vec::from_iter(held.iter_mut().map(|own| (own, None)));
    let mut messages = heard(meter.round(&at, &mut parties, To::All(&request), |i, party, request| {
        let (run, first) = start(i, party.0.as_mut().unwrap(), request)?;
        party.1 = Some(run);
        Ok(first)
    }));
    loop {
        let reply = match desk.round(batch, &messages).ok()? {
            Turn::Reply(reply) => reply,
            Turn::Done(signatures, _) => return Some(signatures.len()),
        };
        let replies = each(&reply, at.len());
        messages = heard(meter.round(&at, &mut parties, To::Each(&replies), |_, party, bytes| {
            let (Step::Send(message) | Step::Done((), message)) =
                party.0.as_mut().unwrap().round(party.1.as_mut().unwrap(), bytes)?;
            Ok(message)
        }));
    }
}

/// A meter that turns one bit in one message from or to machine 1.
fn turning(phase: Phase, step: usize, from_party: bool, at: usize) -> Meter {
    let mut meter = Meter::new(5);
    meter.tamper(move |hop, mut message| {
        if hop == (Hop { phase, step, party: 1, from_party }) {
            message[at] ^= 1;
        }
        Some(message)
    });
    meter
}

fn main() {
    maps(&D18);
    maps(&D35);

    let meter = &mut Meter::new(5);
    let (on, hosts) = keyed(meter, &run::majority::World::new(5, SEEDS).committee(3, 0, 5));
    let (message, report) = (run::majority::framed(b"c", b"m"), key_file::report(&on, b""));
    let sign = |_, own: &mut Ready, request: &[u8]| own.sign(&on.name, request, b"c", b"m");
    let file = |i: usize, own: &mut Ready, request: &[u8]| {
        own.sign_key_file(&hosts[i].kept, &hosts[i].key, &hosts[i].mark, request)
    };

    // Three parties deal, and the fourth holds outputs alone.
    let (set, plain) = (&ALL[..4], |number| {
        let hosts = &hosts;
        move |i: usize, task: &[u8]| {
            start::<Small>(&hosts[i].kept, &hosts[i].keys, task, source("plain", i, number), 5)
        }
    });
    let task = || batch::task(&on, set, &SMALL).unwrap();
    let (mut batch, mut held) = blocks(meter, &on, task(), plain(0)).unwrap();
    let left = batch.left();
    let (first, second) = left.split_at(2);
    let asked = Online::start(&mut batch, set, first, &message).unwrap();
    assert!(phase(meter, (&batch, &mut held), asked, sign) > Some(0));
    let asked = key_file::ask(&mut batch, set, second, &report).unwrap();
    assert!(phase(meter, (&batch, &mut held), asked, file) > Some(0));
    // A false product ends in disclosures, and a false view tag in handed tags.
    for (number, at, end) in [(1, 200, ("disclosed", 4)), (2, 0, ("handed", 1))] {
        let failed = blocks(&mut turning(Phase::Offline, 5, true, at), &on, task(), plain(number));
        assert_eq!(failed.err(), Some(end));
    }

    let task = packed::task(&on, &ALL, &SMALL, 2, 3).unwrap();
    let (mut batch, mut held) = blocks(meter, &on, task, |i, task| {
        start_packed::<Small>(&hosts[i].kept, &hosts[i].keys, task, source("packed", i, 0), [5, 2])
    })
    .unwrap();
    for s in 0..2 {
        let asked = packed::ask(&mut batch, &SMALL, &ALL, s, &[0, 1, 2], &message).unwrap();
        assert!(phase(meter, (&batch, &mut held), asked, sign) > Some(0));
    }
    // A false reply ends the phase, and the host drops its batch.
    let asked = packed::ask(&mut batch, &SMALL, &ALL, 0, &[3], &message).unwrap();
    assert!(phase(&mut turning(Phase::Online, 1, false, 8), (&batch, &mut held), asked, sign).is_none());
    assert_eq!(sign(1, held[1].as_mut().unwrap(), &[0]).err(), Some(Abort::OutOfTurn));

    let task = Task::batch(&on, &ALL, 4, 0, 0).unwrap();
    let (mut desk, bytes): (sealed::Preparing, _) =
        sealed::Preparing::start(&on, task, strings("strings", 0), true);
    let turn = |messages: &Messages| (desk.round(messages), desk.group().old.clone());
    let four = |i: usize, task: &[u8]| start_four(&hosts[i].kept, &hosts[i].keys, task, source("four", i, 1));
    let (mut batch, mut held) = carried(meter, (&ALL, &bytes), turn, four).unwrap();
    let left = batch.left();
    let (first, second) = left.split_at(2);
    let asked = Online::start(&mut batch, &ALL, first, &message).unwrap();
    assert!(phase(meter, (&batch, &mut held), asked, sign) > Some(0));
    let asked = key_file::ask(&mut batch, &ALL, second, &report).unwrap();
    assert!(phase(meter, (&batch, &mut held), asked, file) > Some(0));
}
