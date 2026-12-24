//! Majority Moulin as the root: a quorum of the holders signs, and moves the key to the members of each new term.
//!
//! A record is the public part of one sharing of the key. After a move the new holders sign their own
//! record with the key. This proof tells old holders that they may erase their shares, and tells later
//! members who holds the key.

use crate::ext;
pub use crate::ext::Done;
use crate::ext::Work;
use crate::record::Store;
use crate::record::{Record, Serving, derive, framed, get_items, hear, proved, put_item};
use crate::signer::{self, Job, Lasting, Progress, Root, Said, Seed, Upkeep};
use chain_core::bytes::{get_u64, put_u64};
use chain_core::committee::{faults, quorum};
use chain_core::{DIGEST, Digest};
use moulin_majority::committee::{CONTEXT, Committee, KEM_KEY, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Keying, Online, Preparing, Turn, complaints};
use moulin_majority::prepare::Prepare;
use moulin_majority::reshare::Reshare;
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step, ext::kem_key};
use std::collections::BTreeSet;
use zeroize::Zeroizing;

/// Attempts in a batch.
const ATTEMPTS: usize = 4;
/// Shares that a party stores for one coordinator in a term.
const STORED: usize = 2;

const TASK: u8 = 0;
const PREPARE: u8 = 1;
const DISCLOSE: u8 = 2;
const SIGN: u8 = 3;
const ONLINE: u8 = 4;
const GIVE: u8 = 5;
const TAKE: u8 = 6;
const GIVING: u8 = 7;
const TAKING: u8 = 8;
const CONFIRM: u8 = 9;

fn committee(order: u64, domain: &Digest, holders: &[Digest], keys: &[Vec<u8>]) -> Option<Committee> {
    let mut named = holders.concat();
    put_u64(&mut named, order);
    let context = [*domain, ext::hash(b"side-signer/holders", &named)].concat();
    let context = <&[u8; CONTEXT]>::try_from(&context[..]).ok()?;
    let sized = keys.len() == holders.len() && keys.iter().all(|key| key.len() == KEM_KEY);
    Committee::new(u8::try_from(quorum(keys.len().max(1))).ok().filter(|_| sized)?, keys, context)
}

/// A share on disk.
struct Held {
    record: Record,
    share: Share,
    kem: Lasting,
    /// The member who coordinated the move.
    by: usize,
    /// Whether all new holders have said that they stored their shares.
    confirmed: bool,
}

/// What a party holds in memory for the session that it serves.
#[derive(Default)]
struct Party {
    /// The coordinator of the session.
    by: usize,
    prepare: Option<Prepare>,
    on: Option<[u8; 64]>,
    batch: Option<Batch>,
    signing: Option<Signing>,
    give: Option<Reshare>,
    /// The move that the party takes, with its number and the seed of the key that it enrolled.
    take: Option<(Reshare, u64, Lasting)>,
}

enum Phase {
    Preparing(Box<Preparing>),
    Landing(Box<Preparing>, Batch),
    Disclosing(Box<Preparing>),
    Online(Box<Online>, Batch),
    Moving(Box<Keying>),
    Confirming,
    Judging,
}

/// The places of a round: the peer at each, and its reply.
struct Place {
    peer: usize,
    asked: bool,
    done: bool,
    reply: Option<Vec<u8>>,
}

struct Lead {
    on: Record,
    message: Vec<u8>,
    proves: bool,
    barred: Vec<usize>,
    task: Option<Task>,
    phase: Phase,
    places: Vec<Place>,
    batches: usize,
}

/// One validator's part.
pub struct MoulinRoot {
    public: Vec<u8>,
    /// Whether batches pack several values in each polynomial where the sizes allow it.
    packs: bool,
    held: Vec<Held>,
    serving: Serving,
    store: Store,
    /// A secret that protects the keys of the party if seeds can be predicted. Each proof, each batch that
    /// the party coordinates and each run that it serves replace it by a hash.
    lasting: Lasting,
    /// The holders of the serving record who have said that it serves with them.
    heard: BTreeSet<Digest>,
    /// The highest number of a move that the party has approved.
    approved: u64,
    /// The number of the last move in which the party gave.
    given: u64,
    first: bool,
    domain: Digest,
    members: Vec<Digest>,
    me: Digest,
    /// The seed of the key that is enrolled in that move, until the move starts.
    enrolled: Option<Lasting>,
    party: Box<Party>,
    lead: Option<Box<Lead>>,
    selector: Option<([u8; 64], Selector)>,
    /// The marks on the other sharing, while a move waits for its proof.
    spare: Option<([u8; 64], Selector)>,
    step: u64,
}

/// The uses of the lasting secret.
const AT_BATCH: u8 = 0;
const FOR_SALTS: u8 = 1;
const FOR_KEY: u8 = 2;
const AT_PROOF: u8 = 3;
const AT_RUN: u8 = 4;
const FOR_REPLY: u8 = 5;

/// A seed that also rests on a lasting secret, for one use and its input.
fn hedged(lasting: &Seed, seed: &Seed, using: u8, about: &[u8]) -> Lasting {
    let mut out = signer::lasting(&[0; 64]);
    mldsa::Xof::labelled(b"side-signer/hedge")
        .with(lasting)
        .with(seed)
        .with(&[using])
        .with(about)
        .finish()
        .squeeze(&mut out[..]);
    out
}

/// The tags of the items in a reply.
const SILENT: u8 = 0;
const WAITS: u8 = 1;
const DONE: u8 = 2;

fn answer<T>(step: Result<Step<T>, Abort>, keep: impl FnOnce(T)) -> (u8, Vec<u8>) {
    match step {
        Ok(Step::Send(message)) => (WAITS, message),
        Ok(Step::Done(result, message)) => {
            keep(result);
            (DONE, message)
        }
        Err(Abort::Complaint(party)) => (DONE, vec![party]),
        Err(_) => (SILENT, Vec::new()),
    }
}

impl MoulinRoot {
    /// The part of a validator that holds no share yet, with a secret that only the state keeps. `store` gets
    /// the state to keep on disk each time that it changes, and returns once it is written.
    pub fn new(public: Vec<u8>, packs: bool, lasting: &Seed, store: Store) -> Self {
        Self {
            public,
            packs,
            held: Vec::new(),
            serving: None,
            store,
            lasting: signer::lasting(lasting),
            heard: BTreeSet::new(),
            approved: 0,
            given: 0,
            first: true,
            domain: [0; DIGEST],
            members: Vec::new(),
            me: [0; DIGEST],
            enrolled: None,
            party: Box::default(),
            lead: None,
            selector: None,
            spare: None,
            step: 0,
        }
    }

    /// The committee for key generation among the first members, who bring these encapsulation keys.
    pub fn first_committee(members: &[Digest], keys: &[Vec<u8>]) -> Option<Committee> {
        committee(0, &[0; DIGEST], members, keys)
    }

    /// Whether `share` is the share of `me`, under the seed `kem`, from key generation for the key
    /// `public` on the [first committee](MoulinRoot::first_committee) of `members`.
    pub fn is_first(public: &[u8], members: &[Digest], me: &Digest, share: &Share, kem: &Seed) -> bool {
        let made = &share.public.committee;
        let keys: Vec<_> = (1..=made.n()).map(|i| made.key(i as u8).to_vec()).collect();
        let place = usize::from(share.index).wrapping_sub(1);
        share.public.key.bytes() == public
            && Self::first_committee(members, &keys).is_some_and(|first| first.hash() == made.hash())
            && members.get(place) == Some(me)
            && keys.get(place) == Some(&kem_key(kem))
    }

    /// Takes the first share, if it passes [`MoulinRoot::is_first`]. The members are those of genesis.
    #[must_use = "a validator whose share is refused does not start the chain"]
    pub fn launch(&mut self, members: &[Digest], me: &Digest, share: Share, kem: &Seed) -> Option<()> {
        Self::is_first(&self.public, members, me, &share, kem).then_some(())?;
        let record =
            Record { order: 0, domain: [0; DIGEST], holders: members.to_vec(), shared: share.public.clone() };
        self.serving = Some((record.clone(), None));
        self.held.push(Held { record, share, kem: signer::lasting(kem), by: 0, confirmed: true });
        self.save();
        Some(())
    }

    fn save(&mut self) {
        let state = self.state();
        (self.store)(&state);
    }

    /// The state that is kept on disk.
    pub fn state(&self) -> Zeroizing<Vec<u8>> {
        let mut items: Vec<Zeroizing<Vec<u8>>> = Vec::new();
        if let Some((record, proof)) = &self.serving {
            items.extend([record.encode().into(), proof.clone().unwrap_or_default().into()]);
        }
        for held in &self.held {
            let marks = vec![held.by as u8, u8::from(held.confirmed)];
            let share = held.share.write().to_vec();
            items.extend([held.record.encode().into(), share.into(), held.kem.to_vec().into(), marks.into()]);
        }
        // The buffer never moves, so that no copy of a secret is left behind.
        let mut out =
            Zeroizing::new(Vec::with_capacity(72 + items.iter().map(|i| 9 + i.len()).sum::<usize>()));
        put_u64(&mut out, self.approved);
        out.extend_from_slice(&self.lasting[..]);
        items.iter().for_each(|item| put_item(&mut out, u8::from(self.serving.is_none()), item));
        out
    }

    /// Takes the state that was stored last, whole or not at all.
    #[must_use = "a validator whose state is not one of the key does not start"]
    pub fn load(&mut self, stored: &[u8]) -> Option<()> {
        let taken = self.read(stored);
        if taken.is_none() {
            self.store = Box::new(|_| panic!("a part that refused its state must not overwrite it"));
        }
        taken
    }

    fn read(&mut self, stored: &[u8]) -> Option<()> {
        let (approved, stored) = stored.split_at_checked(8)?;
        let (lasting, stored) = stored.split_first_chunk::<64>()?;
        let items = get_items(stored)?;
        let serves = items.first().is_some_and(|(tag, _)| *tag == 0);
        let (first, rest) = items.split_at_checked(if serves { 2 } else { 0 })?;
        let serving = match first {
            [(_, record), (_, proof)] => {
                Some((Record::decode(record, committee)?, (!proof.is_empty()).then(|| proof.to_vec())))
            }
            _ => None,
        };
        let mut held = Vec::new();
        for entry in rest.chunks(4) {
            let [(_, record), (_, share), (_, kem), (_, [by, confirmed])] = entry else { return None };
            held.push(Held {
                record: Record::decode(record, committee)?,
                share: Share::read(share)?,
                kem: signer::lasting((*kem).try_into().ok()?),
                by: usize::from(*by),
                confirmed: *confirmed == 1,
            });
        }
        let ours = |shared: &Shared| shared.key.bytes() == &self.public[..];
        let served = serving.iter().all(|(record, _)| ours(&record.shared));
        (served && held.iter().all(|held| ours(&held.record.shared) && ours(&held.share.public)))
            .then_some(())?;
        (self.approved, self.serving, self.held) = (get_u64(approved, 0), serving, held);
        self.lasting.copy_from_slice(lasting);
        Some(())
    }

    /// The number of shares on disk.
    pub fn shares(&self) -> usize {
        self.held.len()
    }

    /// Whether the serving record names this holder.
    fn named(&self, id: &Digest) -> bool {
        self.serving.as_ref().is_some_and(|(record, _)| record.holders.contains(id))
    }

    fn peer(&self, id: &Digest) -> Option<usize> {
        self.members.iter().chain(&self.others()).position(|peer| peer == id)
    }

    /// Whether the key has yet to move in this term.
    fn stale(&self) -> bool {
        self.serving.as_ref().is_none_or(|(record, _)| record.domain != self.domain && !self.first)
    }

    /// The record that waits for its proof.
    fn unproven(&self) -> Option<&Record> {
        let (serving, proof) = self.serving.as_ref()?;
        if proof.is_none() {
            return Some(serving);
        }
        let fresh = |held: &&Held| {
            held.confirmed && held.record.domain == self.domain && held.record.order > serving.order
        };
        self.held.iter().rfind(fresh).map(|held| &held.record)
    }

    /// The holders of `on` for the next batch or move, by their numbers.
    fn pick(&mut self, on: &Record, barred: &[usize]) -> Option<(Vec<u8>, usize, usize)> {
        let linked = |(i, id): (usize, &Digest)| {
            self.peer(id).filter(|peer| !barred.contains(peer)).map(|_| i as u8 + 1)
        };
        let linked: Vec<u8> = on.holders.iter().enumerate().filter_map(linked).collect();
        let committee = &on.shared.committee;
        if self.selector.as_ref().is_some_and(|(name, _)| *name != on.shared.name) {
            std::mem::swap(&mut self.selector, &mut self.spare);
        }
        if self.selector.as_ref().is_none_or(|(name, _)| *name != on.shared.name) {
            self.selector = Some((on.shared.name, Selector::new(committee.n(), committee.t(), ATTEMPTS)));
        }
        let selector = &mut self.selector.as_mut()?.1;
        let pick = selector.pick(&linked)?;
        Some(if self.packs { selector.widen(&pick) } else { (pick.parties, 0, 0) })
    }

    fn places(&self, on: &Record, numbers: &[u8]) -> Option<Vec<Place>> {
        let place = |number: &u8| {
            let peer = self.peer(&on.holders[usize::from(*number) - 1])?;
            Some(Place { peer, asked: false, done: false, reply: None })
        };
        numbers.iter().map(place).collect()
    }

    /// Sends an item to each place that still waits. A peer with two places gets one request.
    fn send(&mut self, item: impl Fn(usize) -> (u8, Vec<u8>)) -> Progress {
        let Some(lead) = &mut self.lead else {
            return Progress::Failed;
        };
        self.step += 1;
        let mut requests: Vec<(usize, Vec<u8>)> = Vec::new();
        for (at, place) in lead.places.iter_mut().enumerate() {
            (place.asked, place.reply) = (!place.done, None);
            if place.asked {
                let known = requests.iter().position(|(peer, _)| *peer == place.peer);
                let slot = known.unwrap_or_else(|| {
                    requests.push((place.peer, self.step.to_be_bytes().to_vec()));
                    requests.len() - 1
                });
                let (tag, bytes) = item(at);
                put_item(&mut requests[slot].1, tag, &bytes);
            }
        }
        Progress::Send(requests)
    }

    fn batch(&mut self, seed: &Seed) -> Option<Progress> {
        let lead = self.lead.as_mut().filter(|lead| lead.batches < lead.on.shared.committee.f() + 2)?;
        lead.batches += 1;
        let (on, barred) = (lead.on.clone(), lead.barred.clone());
        let (set, k, w) = self.pick(&on, &barred)?;
        let task = Task::batch(&on.shared, &set, ATTEMPTS, k, w)?;
        // The secret moves on before the salts are drawn, so that seeds that repeat give no salt twice.
        self.lasting = hedged(&self.lasting, seed, AT_BATCH, &[]);
        self.save();
        let seed = hedged(&self.lasting, seed, FOR_SALTS, &on.shared.name);
        let salts = [derive(&seed, [255, 0]), derive(&seed, [255, 1])];
        let (desk, bytes) = Preparing::start_on(&on.shared, task.clone(), salts);
        let places = self.places(&on, &set)?;
        let lead = self.lead.as_mut()?;
        (lead.task, lead.phase, lead.places) = (Some(task), Phase::Preparing(Box::new(desk)), places);
        Some(self.send(|_| (TASK, [&on.shared.name[..], &bytes].concat())))
    }

    fn again(&mut self, found: &Findings, seed: &Seed) -> Option<Progress> {
        self.selector.as_mut()?.1.note(found);
        self.batch(seed)
    }

    fn attempt(&mut self, mut batch: Batch, seed: &Seed) -> Option<Progress> {
        let Some(number) = batch.left().first().copied() else {
            return self.batch(seed);
        };
        let lead = self.lead.as_ref()?;
        let group = &lead.task.as_ref()?.group;
        let (desk, request) =
            Online::start(&mut batch, &group.old, &[number], &framed(&lead.message)).ok()?;
        let places = self.places(&lead.on, &group.points(&group.holders))?;
        let lead = self.lead.as_mut()?;
        (lead.phase, lead.places) = (Phase::Online(Box::new(desk), batch), places);
        Some(self.send(|_| (SIGN, request.clone())))
    }

    /// The coordinator's step on the replies in hand. A missing reply counts as silence.
    fn advance(&mut self, seed: &Seed) -> Option<Progress> {
        let lead = self.lead.as_mut()?;
        let replies: Vec<Option<Vec<u8>>> = lead.places.iter_mut().map(|place| place.reply.take()).collect();
        let to = |tag: u8, reply: Reply| move |at: usize| (tag, reply.to(at));
        match std::mem::replace(&mut lead.phase, Phase::Confirming) {
            Phase::Preparing(mut desk) => {
                // In a packed batch the parties that hold no output leave at the commit point.
                let size = desk.group().old.len();
                lead.places.truncate(size);
                match desk.round(&replies[..size]) {
                    Ok(Turn::Reply(reply)) => {
                        lead.phase = Phase::Preparing(desk);
                        Some(self.send(to(PREPARE, reply)))
                    }
                    Ok(Turn::Done(batch, reply)) => {
                        lead.phase = Phase::Landing(desk, batch);
                        Some(self.send(to(PREPARE, reply)))
                    }
                    Err(Failure::Disclose) => {
                        lead.phase = Phase::Disclosing(desk);
                        lead.places.iter_mut().for_each(|place| place.done = false);
                        Some(self.send(|_| (DISCLOSE, Vec::new())))
                    }
                    Err(Failure::Found(found)) => self.again(&found, seed),
                    Err(Failure::Abort(_)) => self.batch(seed),
                }
            }
            Phase::Landing(desk, batch) => {
                let found = complaints(desk.group(), &lead.task.as_ref()?.group.old, &replies);
                if found.disputes.is_empty() { self.attempt(batch, seed) } else { self.again(&found, seed) }
            }
            Phase::Disclosing(desk) => {
                let step = self.step;
                lead.phase = Phase::Judging;
                Some(Progress::Replay(Work::new(move || (step, desk.identify(&replies)))))
            }
            Phase::Judging => {
                lead.phase = Phase::Judging;
                Some(Progress::Wait)
            }
            Phase::Online(mut desk, batch) => match desk.round(&batch, &replies) {
                Ok(Turn::Reply(reply)) => {
                    lead.phase = Phase::Online(desk, batch);
                    Some(self.send(to(ONLINE, reply)))
                }
                Ok(Turn::Done(signatures, _)) => match signatures.into_iter().next() {
                    Some(proof) if lead.proves => {
                        Some(Progress::Done(Some([proof, lead.on.encode()].concat())))
                    }
                    Some(signature) => Some(Progress::Signed(signature)),
                    None => self.attempt(batch, seed),
                },
                Err(Failure::Found(found)) => self.again(&found, seed),
                Err(_) => self.batch(seed),
            },
            Phase::Moving(mut desk) => {
                let olds = lead.task.as_ref()?.group.old.clone();
                match desk.round(&replies) {
                    Ok(Turn::Reply(reply)) => {
                        lead.phase = Phase::Moving(desk);
                        let tag = |at: usize| if at < olds.len() { GIVING } else { TAKING };
                        Some(self.send(|at| (tag(at), reply.to(at))))
                    }
                    Ok(Turn::Done(_, reply)) => {
                        lead.places.iter_mut().skip(olds.len()).for_each(|place| place.done = false);
                        Some(self.send(to(CONFIRM, reply)))
                    }
                    Err(_) => {
                        let asked = olds.iter().zip(&lead.places).zip(&replies);
                        // A member may refuse for its new place, so silence counts at leavers alone.
                        let left = |place: &Place| place.asked && place.peer >= self.members.len();
                        let silent = asked.filter(|((_, place), reply)| left(place) && reply.is_none());
                        let silent = silent.map(|((number, _), _)| *number).collect();
                        self.selector.as_mut()?.1.note(&Findings { silent, ..Findings::default() });
                        None
                    }
                }
            }
            Phase::Confirming => Some(Progress::Done(None)),
        }
    }

    fn begin(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Option<Progress> {
        let (on, message) = match job {
            Job::Prove => self.unproven().map(|record| (record.clone(), record.claim()))?,
            Job::Sign(message) => (self.serving.as_ref()?.0.clone(), message.clone()),
            Job::Move { .. } => (self.serving.as_ref()?.0.clone(), Vec::new()),
        };
        let (proves, barred) = (*job == Job::Prove, barred.to_vec());
        let (task, phase, places) = (None, Phase::Confirming, Vec::new());
        let lead =
            Lead { on: on.clone(), message, proves, barred: barred.clone(), task, phase, places, batches: 0 };
        self.lead = Some(Box::new(lead));
        let Job::Move { order, keys } = job else {
            return self.batch(seed);
        };
        let to = committee(*order, &self.domain, &self.members, keys)?;
        // A failed move names nobody, so each try draws its old parties afresh, known faults last.
        self.pick(&on, &barred)?;
        let selector = &self.selector.as_ref()?.1;
        let marked = |i: &u8| selector.named().contains(i) || selector.queue().contains(i);
        let mut set: Vec<u8> = (1..=on.holders.len() as u8).collect();
        set.sort_by_cached_key(|i| (marked(i), derive(seed, [254, *i])));
        set.truncate(on.shared.committee.t());
        set.sort_unstable();
        let (desk, bytes) = Keying::reshare(&on.shared, &set, &to)?;
        let mut places = self.places(&on, &set)?;
        places.extend((0..to.n()).map(|peer| Place { peer, asked: false, done: false, reply: None }));
        let lead = self.lead.as_mut()?;
        lead.task = Task::reshare(&on.shared, &set, &to);
        (lead.phase, lead.places) = (Phase::Moving(Box::new(desk)), places);
        let tag = |at: usize| if at < set.len() { GIVE } else { TAKE };
        Some(self.send(|at| (tag(at), [&on.shared.name[..], &bytes].concat())))
    }

    /// The message that the job lets this party sign on the sharing `name`.
    fn approved(&self, job: &Job, name: &[u8; 64]) -> Option<Vec<u8>> {
        match job {
            Job::Sign(message) => Some(message.clone()),
            Job::Prove => {
                let first =
                    self.serving.as_ref().is_some_and(|(r, proof)| r.shared.name == *name && proof.is_none());
                let held =
                    self.held.iter().find(|held| held.record.shared.name == *name && held.confirmed)?;
                (first || held.record.domain == self.domain).then(|| held.record.claim())
            }
            Job::Move { .. } => None,
        }
    }

    fn item(&mut self, from: usize, tag: u8, bytes: &[u8], job: &Job, seed: &Seed) -> Option<(u8, Vec<u8>)> {
        let named = || Some((<[u8; 64]>::try_from(bytes.get(..64)?).ok()?, &bytes[64..]));
        let seeds = Zeroizing::new([derive(seed, [tag, 0]), derive(seed, [tag, 1])]);
        let (order, target) = match job {
            Job::Move { order, keys } => (*order, committee(*order, &self.domain, &self.members, keys)),
            _ => (0, None),
        };
        let party = &mut *self.party;
        Some(match tag {
            TASK => {
                let (name, task) = named()?;
                let held = self.held.iter().find(|held| held.record.shared.name == name)?;
                Task::read_batch(task, &held.record.shared).filter(|task| task.attempts == ATTEMPTS)?;
                let (prepare, message) = Prepare::start(&held.share, task, &seeds[0]).ok()?;
                (party.prepare, party.on) = (Some(prepare), Some(name));
                (WAITS, message)
            }
            PREPARE => answer(party.prepare.as_mut()?.round(bytes), |batch| party.batch = batch),
            DISCLOSE => (DONE, party.prepare.take()?.disclose()?),
            SIGN => {
                let name = party.on?;
                let message = framed(&self.approved(job, &name)?);
                let (signing, first) = self.party.batch.as_mut()?.sign(bytes, &message).ok()?;
                self.party.signing = Some(signing);
                (WAITS, first)
            }
            ONLINE => {
                let step = party.signing.as_mut()?.round(party.batch.as_ref()?, bytes);
                if step.is_err() {
                    (party.batch, party.signing) = (None, None);
                }
                answer(step, |()| ())
            }
            GIVE => {
                // A member has approved the number at its enrolment, and another holder does so now.
                let (name, task) = named()?;
                let held = self.held.iter().find(|held| held.record.shared.name == name)?;
                let enrolled = order == self.approved && order > self.given && self.enrolled.is_some();
                if !enrolled && (order <= self.approved || self.members.contains(&self.me)) {
                    return None;
                }
                let (give, message) = Reshare::give(&held.share, &target?, &held.kem, task, &seeds).ok()?;
                (party.give, self.approved, self.given) = (Some(give), order, order);
                self.save();
                (WAITS, message)
            }
            TAKE => {
                // The enrolment for this number is spent whatever follows, and a give beside it stands only if this passes.
                let (kem, give) = (self.enrolled.take_if(|_| order == self.approved), party.give.take());
                let (name, task) = named()?;
                let proved = |(on, proof): &&(Record, Option<_>)| on.shared.name == name && proof.is_some();
                let (on, _) = self.serving.as_ref().filter(proved)?;
                let stored =
                    self.held.iter().filter(|held| held.record.domain == self.domain && held.by == from);
                let kem = kem.filter(|_| stored.count() < STORED)?;
                let (take, message) = Reshare::take(&on.shared, &target?, &kem, task, &seeds).ok()?;
                (party.take, party.give) = (Some((take, order, kem)), give);
                (WAITS, message)
            }
            GIVING => answer(party.give.as_mut()?.round(bytes), |_| ()),
            TAKING => {
                let ((take, order, kem), mut made) = (party.take.as_mut()?, None);
                let reply = answer(take.round(bytes), |share| made = share);
                if let Some(share) = made {
                    let (order, domain, holders) = (*order, self.domain, self.members.clone());
                    let record = Record { order, domain, holders, shared: share.public.clone() };
                    let kem = signer::lasting(kem);
                    self.held.push(Held { record, share, kem, by: from, confirmed: false });
                    self.save();
                }
                reply
            }
            CONFIRM => {
                let (take, order, _) = party.take.take()?;
                take.confirm(bytes).ok()?;
                self.held.iter_mut().find(|held| held.record.order == order)?.confirmed = true;
                self.save();
                (DONE, Vec::new())
            }
            _ => return None,
        })
    }
}

fn nobody() -> Box<Party> {
    Box::new(Party { by: usize::MAX, ..Party::default() })
}

impl Root for MoulinRoot {
    fn public(&self) -> Vec<u8> {
        self.public.clone()
    }

    fn enter(&mut self, first: bool, domain: &Digest, members: &[Digest], me: &Digest) {
        (self.first, self.domain, self.members, self.me) = (first, *domain, members.to_vec(), *me);
        (self.enrolled, self.party, self.lead) = (None, nobody(), None);
    }

    fn others(&self) -> Vec<Digest> {
        let holders = self.serving.iter().flat_map(|(record, _)| &record.holders);
        holders.filter(|id| !self.members.contains(id)).copied().collect()
    }

    fn knows(&self) -> bool {
        self.serving.is_some()
    }

    fn upkeep(&self) -> Option<Upkeep> {
        if self.unproven().is_some() {
            return Some(Upkeep::Prove);
        }
        self.stale().then_some(Upkeep::Move)
    }

    fn enrol(&mut self, order: u64, seed: &Seed) -> Option<Vec<u8>> {
        if order <= self.approved || !self.stale() || !self.members.contains(&self.me) {
            return None;
        }
        let seed = hedged(&self.lasting, seed, FOR_KEY, &order.to_be_bytes());
        let key = kem_key(&seed);
        (self.approved, self.enrolled, self.party) = (order, Some(seed), nobody());
        self.save();
        Some(key)
    }

    fn greeting(&self) -> Vec<u8> {
        proved(&self.serving).to_be_bytes().to_vec()
    }

    fn notice(&mut self, from: &Digest, notice: &[u8]) -> Option<Said> {
        let member = self.members.contains(&self.me);
        let heard = hear(&self.serving, &self.public, committee, &mut self.heard, [&self.me, from], notice);
        let (record, proof) = match heard {
            Ok(newer) => newer,
            Err(said) => return said,
        };
        // Parties end their runs on a proof, so what the running session notes says nothing.
        (self.lead, self.selector, self.spare) = (None, None, None);
        self.heard.clear();
        self.lasting = hedged(&self.lasting, &[0; 64], AT_PROOF, &record.order.to_be_bytes());
        self.held.retain(|held| held.record.order >= record.order);
        let take = self.party.take.take().filter(|(_, order, _)| *order > record.order);
        *self.party = Party { by: self.party.by, take, ..Party::default() };
        // A proof ends the enrolments of lower number, and all once the key has moved in this term.
        let (newer, order) = (self.approved > record.order, record.order);
        self.serving = Some((record, Some(proof)));
        self.enrolled = self.enrolled.take().filter(|_| newer && self.stale());
        self.approved = self.approved.max(order);
        self.save();
        Some(Said::All(if member && self.named(&self.me) { self.greeting() } else { notice.to_vec() }))
    }

    fn rest(&mut self) {
        (self.enrolled, self.party) = (None, nobody());
    }

    fn opens(&self, request: &[u8]) -> bool {
        let items = request.get(8..).and_then(get_items).unwrap_or_default();
        items.iter().any(|(tag, _)| [TASK, GIVE, TAKE].contains(tag))
    }

    fn holds(&self) -> bool {
        let holders = self.serving.as_ref().map_or(0, |(record, _)| record.holders.len());
        let hands = proved(&self.serving) > 0 && !self.named(&self.me) && self.heard.len() <= faults(holders);
        !self.held.is_empty() || hands
    }

    fn start(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Progress {
        // Steps start at a random number, so that no late reply counts in another session.
        self.step = get_u64(&derive(seed, [253, 0]), 0) >> 1;
        self.begin(job, barred, seed).unwrap_or(Progress::Failed)
    }

    fn take(&mut self, from: usize, reply: &[u8], seed: &Seed) -> Progress {
        let (Some(lead), Some((step, items))) = (&mut self.lead, reply.split_at_checked(8)) else {
            return Progress::Wait;
        };
        if get_u64(step, 0) != self.step {
            return Progress::Wait;
        }
        let places = lead.places.iter_mut().filter(|place| place.peer == from && place.asked);
        for (place, (tag, bytes)) in places.zip(get_items(items).unwrap_or_default()) {
            (place.asked, place.done) = (false, tag != WAITS);
            place.reply = (tag != SILENT).then(|| bytes.to_vec());
        }
        if lead.places.iter().any(|place| place.asked) { Progress::Wait } else { self.late(seed) }
    }

    fn late(&mut self, seed: &Seed) -> Progress {
        self.advance(seed).unwrap_or(Progress::Failed)
    }

    fn found(&mut self, done: Done, seed: &Seed) -> Progress {
        let Some(lead) = &self.lead else { return Progress::Failed };
        let judges = matches!(lead.phase, Phase::Judging);
        match done.take::<(u64, Findings)>() {
            Ok(done) if judges && done.0 == self.step => {
                self.again(&done.1, seed).unwrap_or(Progress::Failed)
            }
            _ => Progress::Wait,
        }
    }

    fn serve(&mut self, coordinator: usize, request: &[u8], job: &Job, seed: &Seed) -> Option<Vec<u8>> {
        let (step, items) = request.split_at_checked(8)?;
        let items = get_items(items)?;
        // Only a holder that stays has two places, an old one and a new one.
        if !matches!(items[..], [_] | [(GIVE, _), (TAKE, _)] | [(GIVING, _), (TAKING, _)]) {
            return None;
        }
        // A member gives only beside taking, which spends its enrolment.
        if matches!(items[..], [(GIVE, _)]) && self.members.contains(&self.me) {
            return None;
        }
        let opens = self.opens(request);
        if opens {
            *self.party = Party { by: coordinator, ..Party::default() };
        }
        let moves = |(tag, _): &(u8, _)| (*tag >= GIVE) == matches!(job, Job::Move { .. });
        if self.party.by != coordinator || !items.iter().all(moves) {
            return None;
        }
        // The secret moves on before a run draws its seeds, so that a request that repeats gets no dealing twice.
        if opens {
            self.lasting = hedged(&self.lasting, seed, AT_RUN, &[]);
            self.save();
        }
        let (mut reply, seed) = (step.to_vec(), &hedged(&self.lasting, seed, FOR_REPLY, request));
        let both = matches!(items[..], [(GIVE, _), (TAKE, _)]);
        for (tag, bytes) in items {
            let (tag, bytes) = self.item(coordinator, tag, bytes, job, seed).unwrap_or((SILENT, Vec::new()));
            put_item(&mut reply, tag, &bytes);
            // After a failed step, nothing of a batch serves again.
            if tag == SILENT {
                (self.party.batch, self.party.signing) = (None, None);
            }
        }
        (!both || self.party.take.is_some()).then_some(reply)
    }
}
