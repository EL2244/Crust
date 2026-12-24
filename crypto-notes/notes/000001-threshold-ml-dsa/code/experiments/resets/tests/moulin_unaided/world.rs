//! A recorded batch of three signers with one request to sign, and replays of one signer on changed replies.
use crate::common::{self, Group};
use crate::wire::{self, Field, READY, Route, View};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_K, LEN_L, PublicKey};
use moulin_core::hash::{encode, g, hash, hash_owned, spans};
use moulin_core::lift::phase;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::params::FIPS_SMALL;
use moulin_core::pick::{OffsetTable, Pick, pick};
use moulin_unaided::engine::{Engine, Plain};
use moulin_unaided::{
    Abort, Batch, Committee, Coordinator, Crs, GroupKey, Identity, Keygen, Party, Prepare, Prepared, Session,
    Share, Signing, Step, formatted,
};

use std::cell::RefCell;
use std::rc::Rc;

/// A key of 3 of 3, and what batches of four attempts read.
pub struct World {
    pub group: Group,
    pub crs: Crs,
    pub key: PublicKey,
    table: OffsetTable,
    /// The draw of the party at place 1 in the key generation, and the task and replies that it got.
    made: ([u8; 64], Vec<Vec<u8>>),
}

/// What a process starts from: an identity, a share and the bytes of its source.
pub struct Start<'a>(pub &'a Identity, pub &'a Share, pub [u8; 64]);

/// A round with the message of each place and the reply.
#[derive(Clone)]
pub struct Round {
    pub sent: Vec<Vec<u8>>,
    pub common: Vec<u8>,
    pub private: Vec<Vec<u8>>,
}

/// What the coordinator holds after a run.
#[derive(Clone)]
pub struct Record {
    pub lattice: bool,
    pub task: Vec<u8>,
    pub rounds: Vec<Round>,
    /// The public part of the nonce of each attempt that is not void.
    pub public: Vec<Option<Vec<Fq>>>,
    pub signatures: Vec<Vec<u8>>,
}

/// A signer from its first message in a batch to its last in one online phase.
pub struct Process<E: Engine> {
    batch: Party<Batch<E>>,
    ready: Option<Prepared>,
    signing: Option<Party<Signing>>,
}

impl<E: Engine> Process<E> {
    pub fn start(w: &World, start: &Start, task: &[u8]) -> (Self, Vec<u8>) {
        let (batch, first) = Batch::party(&w.crs, start.0, start.1, task, start.2).unwrap();
        (Self { batch, ready: None, signing: None }, first)
    }

    /// The next message, which is empty when the batch is ready. The signer approves each message that it is asked for,
    /// on the sharing of its batch.
    pub fn next(&mut self, w: &World, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        match (&mut self.ready, &mut self.signing) {
            (None, _) => match self.batch.round(&w.crs, reply)? {
                Step::Send(message) => return Ok(message),
                Step::Done(ready) => self.ready = Some(ready),
                _ => unreachable!("a batch stores nothing"),
            },
            (Some(ready), None) => {
                let sharing = ready.key_file().to_vec();
                let (party, first) = ready.sign(&sharing, reply, spans(reply, 3).unwrap()[2].of(reply))?;
                self.signing = Some(party);
                return Ok(first);
            }
            (Some(ready), Some(party)) => match party.round(ready, reply)? {
                Step::Send(message) | Step::Last(message) => return Ok(message),
                _ => return Err(Abort::OutOfTurn),
            },
        }
        Ok(Vec::new())
    }
}

/// The rounds of a session under an honest coordinator, from these first messages on.
fn carry<S: Session>(
    mut desk: Coordinator<S>,
    context: &S::Context,
    mut sent: Vec<Vec<u8>>,
    rounds: &mut Vec<Round>,
    mut step: impl FnMut(&[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort>,
) -> Result<S::AtCoordinator, Abort> {
    loop {
        (0..3).try_for_each(|i| desk.take(i, &sent[i]))?;
        let turn = desk.close(context)?;
        let (answers, r) = (!turn.readers.is_empty(), &turn.replies);
        let common = if answers { r.common(0).to_vec() } else { Vec::new() };
        rounds.push(Round { sent, common, private: (0..3).map(|i| r.private(i).to_vec()).collect() });
        sent = if answers { step(&[r.to(0), r.to(1), r.to(2)])? } else { Vec::new() };
        if let Some(done) = turn.done {
            return Ok(done);
        }
    }
}

/// One step of all processes, side by side.
pub fn step<E: Engine + Send>(
    w: &World,
    all: &mut [Process<E>],
    replies: &[Vec<u8>],
) -> Result<Vec<Vec<u8>>, Abort> {
    std::thread::scope(|s| {
        let running = Vec::from_iter(all.iter_mut().zip(replies).map(|(p, r)| s.spawn(move || p.next(w, r))));
        running.into_iter().map(|t| t.join().unwrap()).collect()
    })
}

/// What a replay shows: each message with the view on which it left, and the check that ended it, if one did.
pub struct Replay {
    pub sent: Vec<(Vec<u8>, View)>,
    pub end: Option<Abort>,
}

/// A change of the reply in one round, on its fields, its common part and its private part.
pub type Change<'a> = dyn Fn(&[Field], &mut Vec<u8>, &mut Vec<u8>) + Sync + 'a;

impl World {
    pub fn new(label: &'static str) -> Self {
        let (mut crs, seeds) = (Crs::new(), Seeds::Fixed(label));
        let mut made = ([0; 64], Vec::new());
        let run = |n| {
            let (mut meter, log) = (Meter::new(3), Rc::new(RefCell::new(Vec::new())));
            let keep = log.clone();
            meter.tamper(move |hop, message| {
                keep.borrow_mut().extend((hop.party == 1 && !hop.from_party).then(|| message.clone()));
                Some(message)
            });
            let group = common::keygen::<Plain>(&mut meter, &mut crs, (3, 3), 0, seeds, n);
            made = (seeds.get("keygen", 1, n), log.take());
            group
        };
        let group = common::lucky(run).unwrap();
        crs.prepare_batch(&group.committee, &group.key, &[1, 2, 3], 4).unwrap();
        let key = common::view::public(&group);
        Self { table: OffsetTable::new(key.matrix()), key, group, crs, made }
    }

    /// The share that a copy of the party at place 1 stores when it resumes key generation on the recorded replies, with
    /// the points mod q that it was dealt moved. The 21 masks of its listed sums move too, so that these sums stay.
    pub fn version(&self, by: &[Fq]) -> Share {
        let (Group { identities, committee, .. }, (draw, log)) = (&self.group, &self.made);
        let mut view = View { me: 1, keys: Vec::new(), sid: [0; 64], digest: [0; 64] };
        view.open(&log[0], &log[1]);
        let seed = &log[log.iter().position(|r| r.len() == Vector::values(1_301).len()).unwrap() + 1];
        let weights = |j: u16| g("u/weights", &[&view.sid, seed, &j.to_le_bytes()]).bytes::<LEN_L>();
        let mask = |j| {
            weights(j).iter().zip(by).fold(Fq::ZERO, |sum, (&w, &e)| sum - Fq::from_i64(w as i64 - 128) * e)
        };
        let by = Vec::from_iter(by.iter().copied().chain((0..21).map(mask)));
        let mut copy =
            Keygen::<Plain>::party(&self.crs, &identities[1], committee, &log[0], *draw).unwrap().0;
        for (r, mut reply) in log[1..].iter().cloned().enumerate() {
            if r == 2 {
                let dealt = read_values::<Fq>(&reply.split_off(reply.len() - Vector::values_q(1_301).len()));
                reply.extend(write_values(&Vec::from_iter(dealt.iter().zip(&by).map(|(&x, &e)| x + e))));
            }
            if let Step::Store(bytes, _) = copy.round(&self.crs, &reply).unwrap() {
                return Share::read(committee, &bytes).unwrap();
            }
        }
        unreachable!("the copy stores a share")
    }

    /// The party at a place, on a numbered draw of its source.
    pub fn start(&self, place: usize, draw: u64) -> Start<'_> {
        Start(
            &self.group.identities[place],
            &self.group.shares[place],
            resets::source("moulin-unaided", place, draw),
        )
    }

    /// A ready batch on these draws, at its signers and at the coordinator, with its record.
    pub fn batch<E: Engine + Send>(
        &self,
        lattice: bool,
        draws: [u64; 3],
    ) -> Result<(Vec<Process<E>>, Prepared, Record), Abort> {
        let g = &self.group;
        let (desk, task) = Batch::<E>::coordinator(&g.committee, &g.key, &[1, 2, 3], 4)?;
        let (mut all, first): (Vec<_>, Vec<_>) =
            (0..3).map(|i| Process::<E>::start(self, &self.start(i, draws[i]), &task)).unzip();
        let mut rounds = Vec::new();
        let ready = carry(desk, &self.crs, first, &mut rounds, |r| step(self, &mut all, r))?;
        let public = (0..4).map(|a| ready.public_nonce(a)).collect();
        Ok((all, ready, Record { lattice, task, rounds, public, signatures: Vec::new() }))
    }

    /// A batch, and a request that spends all its attempts on a message.
    pub fn record<E: Engine + Send>(&self, lattice: bool, draws: [u64; 3], message: &[u8]) -> Record {
        let (mut all, mut ready, mut record) = self.batch::<E>(lattice, draws).unwrap();
        let (desk, request) = ready.request(&ready.left(), &formatted(b"", message).unwrap()).unwrap();
        let first = step(self, &mut all, &vec![request.clone(); 3]).unwrap();
        record.rounds.push(Round { sent: vec![vec![]; 3], common: request, private: vec![vec![]; 3] });
        record.signatures =
            carry(desk, &ready, first, &mut record.rounds, |r| step(self, &mut all, r)).unwrap();
        record
    }

    /// The offset and challenge of each attempt that a request names, on the sums of the first online round.
    pub fn picks(&self, record: &Record, request: &[u8], sums: &[u8]) -> Vec<Option<Pick>> {
        let parts = spans(request, 3).unwrap();
        let (mu, sums) = (self.key.mu(parts[2].of(request)), read_values::<Fp>(sums));
        let one = |(&a, packed): (&u8, &[Fp])| {
            let y = record.public[a as usize].as_ref().unwrap();
            let ay = self.key.matrix().times(&y[..LEN_L]);
            let at =
                |j: usize| (packed[j / 2].value() >> (21 * (j % 2))) + phase(ay[j] + y[LEN_L + j]) as u64;
            pick(
                &self.table,
                FIPS_SMALL.margin,
                &mu,
                &Vec::from_iter((0..LEN_K).map(|j| at(j) as u16 & 0x3fff)),
            )
        };
        parts[1].of(request)[1..].iter().zip(sums.chunks(LEN_K / 2)).map(one).collect()
    }

    /// Starts a process anew and hands it the recorded replies, with a change in one round. The coordinator lists the
    /// process's own entries, and the parties in corrupt tag its view. The replay stops after the message of round last.
    pub fn replay<E: Engine>(
        &self,
        record: &Record,
        start: &Start,
        corrupt: &[usize],
        lie: Option<(usize, &Change)>,
        last: usize,
    ) -> Replay {
        let (me, (mut process, mut message)) =
            (start.1.index() as usize - 1, Process::<E>::start(self, start, &record.task));
        let mut view = View { me, keys: pair_keys(start.1), sid: [0; 64], digest: [0; 64] };
        let (mut sent, mut request) = (Vec::new(), Vec::new());
        for r in 0..record.rounds.len() {
            sent.push((message.clone(), view.clone()));
            let (fields, round) = (record.fields(r, me), &record.rounds[r]);
            let (mut common, mut private) = (round.common.clone(), round.private[me].clone());
            if r == last || r + 1 == record.rounds.len() {
                break;
            }
            for f in fields.iter().filter(|f| matches!(f.route, Route::List | Route::Echo)) {
                common[f.listed(me)].copy_from_slice(&message[f.sent.clone()]);
            }
            if r > READY && message.len() < common.len() {
                common = write_values(&read_values::<Fp>(&common)[..8 * message.len() / 44]);
            }
            if r == READY {
                let parts = spans(&common, 3).unwrap();
                common = encode(&[&view.sid, parts[1].of(&common), parts[2].of(&common)]).to_vec();
            }
            let told = lie.filter(|lie| lie.0 == r).map(|lie| {
                let before = private.clone();
                lie.1(&fields, &mut common, &mut private);
                private != before
            });
            for f in fields.iter().filter(|f| f.route == Route::Echo && told != Some(true)) {
                for &c in corrupt {
                    let at = f.private.start + 32 * (c - usize::from(c > me));
                    private[at..at + 32].copy_from_slice(&view.tag(c, f.name, &common[f.listed(c)]));
                }
            }
            message = match process.next(self, &[&common[..], &private].concat()) {
                Ok(message) => message,
                Err(abort) => return Replay { sent, end: Some(abort) },
            };
            if r == 0 {
                view.open(&record.task, &common);
            }
            if r == READY {
                let parts = spans(&common, 3).unwrap();
                view.digest = hash("u/sign", &[&view.digest, parts[1].of(&common), parts[2].of(&common)]);
                request = common;
                continue;
            }
            view.take(&common);
            if r == READY + 1 {
                let bytes = |p: Pick| [&(p.offset as u16).to_le_bytes()[..], &p.ctilde].concat();
                let picks =
                    self.picks(record, &request, &common).into_iter().map(|p| p.map_or(vec![], bytes));
                let parts = Vec::from_iter([view.digest.to_vec()].into_iter().chain(picks));
                view.digest = hash_owned("u/pick", &parts);
            }
        }
        Replay { sent, end: None }
    }
}

impl Record {
    /// The fields of round r as the party at a place meets them.
    pub fn fields(&self, r: usize, place: usize) -> Vec<Field> {
        let round = &self.rounds[r];
        wire::batch(
            r,
            self.lattice,
            [round.sent[place].len(), round.common.len(), round.private[place].len()],
        )
    }
}

/// One part of a stored share.
pub fn part(share: &Share, k: usize) -> Vec<u8> {
    let stored = share.write();
    spans(&stored[..stored.len() - 64], 6).unwrap()[k].of(&stored).to_vec()
}

fn pair_keys(share: &Share) -> Vec<Vec<u8>> {
    part(share, 5).chunks(32).map(<[u8]>::to_vec).collect()
}

/// A party that the adversary makes from public values alone. It has the place and the public key of a signer, and
/// an identity, a share, pair keys and coins of its own.
pub struct Twin {
    identity: Identity,
    share: Share,
    /// The signer's replies, with a task and commitments that fit the twin.
    pub record: Record,
}

impl Twin {
    pub fn start(&self) -> Start<'_> {
        Start(&self.identity, &self.share, [7; 64])
    }

    /// The twin passes the final check on the engine in the clear alone, so on the lattice engine it stops there.
    pub fn new<E: Engine>(w: &World, record: &Record, me: usize) -> Self {
        let mut all = Vec::from_iter((0..3).map(|i| Identity::new(resets::source("twin", i, 0))));
        let keys = Vec::from_iter(all.iter().map(|x| x.public_key().to_vec()));
        let (committee, public) = (Committee::new(3, 0, &keys, [0; 32], 0).unwrap(), w.group.key.write());
        let (named, mut parts) =
            (committee.hash(), Vec::from_iter(spans(&public, 7).unwrap().iter().map(|s| s.of(&public))));
        parts[1] = &named;
        let public = encode(&parts);
        let mut random = g("twin", &[]);
        let p = write_values(&Vec::from_iter((0..5_895).map(|_| random.value::<Fp>())));
        let q = write_values(&Vec::from_iter((0..LEN_L).map(|_| random.value::<Fq>())));
        let body = encode(&[&public, committee.bytes(), &[me as u8 + 1], &p, &q, &random.bytes::<96>()]);
        let share = Share::read(&committee, &[&body[..], &hash("u/stored", &[&body])].concat()).unwrap();
        let key = GroupKey::read(&public).unwrap();
        let task = Batch::<E>::coordinator(&committee, &key, &[1, 2, 3], 4).unwrap().1;
        let mut twin =
            Self { identity: all.swap_remove(me), share, record: Record { task, ..record.clone() } };
        let others = Vec::from_iter((0..3).filter(|&i| i != me));
        let view = w.replay::<E>(&twin.record, &twin.start(), &others, None, 1).sent.remove(1).1;
        let opening = |r: usize, i: usize| &record.rounds[r].common[64 * i..64 * (i + 1)];
        for (k, (r, name)) in [(2, "toss-1"), (12, "toss-2"), (14, "toss-3")].into_iter().enumerate() {
            for &i in &others {
                let (at, made) = (384 * i + 128 * k, view.commit(i, name, opening(r, i), &[0; 64]));
                twin.record.rounds[1].common[at..at + 128].copy_from_slice(&made);
            }
        }
        let seen = w.replay::<E>(&twin.record, &twin.start(), &others, None, 19);
        if let Some(share) = check_share(&seen) {
            let minus = Vec::from_iter(share.iter().map(|&x| -Fp::reduce(x as u64)));
            for (i, value) in [(others[0], write_values(&minus)), (others[1], vec![0; 17])] {
                let made = view.commit(i, "load-open", opening(19, i), &value);
                twin.record.rounds[18].common[81 * i..81 * (i + 1)].copy_from_slice(&made);
            }
        }
        twin
    }
}

/// The padded check share of the loading, once its commitment has opened.
pub fn check_share(replay: &Replay) -> Option<Vec<u128>> {
    let (commitment, (opening, view)) = (&replay.sent.get(18)?.0, replay.sent.get(19)?);
    let opened = view.commit(view.me, "load-open", &opening[..64], &commitment[64..81]);
    Some(wire::read(&[wire::values(17)], &opened[64..]))
}
