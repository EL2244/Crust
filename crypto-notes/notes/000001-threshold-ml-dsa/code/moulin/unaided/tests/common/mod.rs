//! Sessions of honest parties on the harness's meter: key generation, preprocessing, signing and resharing. The
//! demo, the tests and the benchmark share them. A test plays a cheater by altering messages on the meter.
#![allow(dead_code)]

pub mod counts;
pub mod lies;
pub mod pool;
pub mod view;

use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To, meter, stock};
use moulin_unaided::engine::Engine;
use moulin_unaided::{
    Abort, Batch, Committee, Consent, Coordinator, Crs, GroupKey, Identity, Join, Keygen, Mark, Party,
    Prepare, Prepared, Reshare, Session, Share, Signing, Step, formatted,
};

/// The byte by which a committee names FIPS 204's key, and the lopsided key for up to 32 signers.
pub const STANDARD: u8 = 0;
pub const LOPSIDED: u8 = 1;

/// How a session ended early.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ended {
    /// These parties aborted in one round, by their places in the session.
    Parties(Vec<(usize, Abort)>),
    /// The coordinator refused a message or its own check.
    Coordinator(Abort),
    /// A message to or from this place did not come.
    Missing(usize),
    /// The run gave no result of the kind that was asked.
    Nothing(&'static str),
}

impl Ended {
    /// Whether honest parties can end so, and may start again.
    pub fn by_chance(&self) -> bool {
        match self {
            Ended::Parties(aborts) => aborts.iter().all(|(_, abort)| abort.by_chance()),
            Ended::Coordinator(abort) => abort.by_chance(),
            _ => false,
        }
    }

    /// All of these places aborted for this reason, and no other did.
    pub fn all(places: usize, abort: Abort) -> Ended {
        Ended::Parties((0..places).map(|place| (place, abort)).collect())
    }
}

/// A committee with its key. Party i has the number first + i - 1 on the meter.
pub struct Group {
    pub identities: Vec<Identity>,
    pub committee: Committee,
    pub key: GroupKey,
    pub shares: Vec<Share>,
    pub marks: Vec<Mark>,
    pub first: usize,
}

/// A batch at the coordinator and at its signers, with their numbers on the meter.
pub struct Ready {
    pub coordinator: Prepared,
    pub signers: Vec<Prepared>,
    pub numbers: Vec<usize>,
    /// The sharing that the signers' consents name.
    pub sharing: Vec<u8>,
}

/// What a whole run made.
pub struct Outcome {
    pub committee: Committee,
    pub key: GroupKey,
    pub signers: Vec<u8>,
    pub public_key: Vec<u8>,
    pub signatures: Vec<Vec<u8>>,
    /// Attempts that met a message.
    pub attempts: u64,
    /// Attempts that were void.
    pub void: u64,
    pub batches: u64,
    /// Whether the last attempt failed, so that its message waits.
    pub waits: bool,
    /// The seconds that a signer spent on public tables ahead of the first batch.
    pub expansion: f64,
}

impl Outcome {
    pub fn new(group: &Group) -> Self {
        Outcome {
            committee: group.committee.clone(),
            key: group.key.clone(),
            signers: last_signers(group),
            public_key: group.key.public_key().to_vec(),
            signatures: Vec::new(),
            attempts: 0,
            void: 0,
            batches: 0,
            waits: false,
            expansion: 0.0,
        }
    }

    /// Notes a ready batch of this size, of which so many attempts are left. A void attempt counts as made and failed.
    pub fn prepared(&mut self, meter: &mut Meter, size: usize, left: usize) {
        let void = (size - left) as u64;
        meter.attempts(void, 0);
        self.void += void;
        self.batches += 1;
    }

    /// Begins a batch of this size, which the run may have counted already to expand its tables. It counts as offline,
    /// as for a party that holds a spare batch. At 67 signers a spare batch of four leaves 0.9 to 1.4% of signatures
    /// waiting, by the key, so above 32 signers a batch of four for which a message waits counts as online.
    pub fn begin(&self, meter: &mut Meter, begun: &mut bool, size: usize) {
        let online = self.waits && size == 4 && self.signers.len() > 32;
        if std::mem::take(begun) || online {
            meter.restart(Phase::Offline);
        } else {
            meter.begin(Phase::Offline);
        }
        if online {
            meter.book(Phase::Online);
        }
    }

    /// The next message: the count of signatures so far, in eight bytes.
    pub fn message(&self) -> [u8; 8] {
        (self.signatures.len() as u64).to_le_bytes()
    }

    /// Notes one attempt on the next message, and its signature if one came. Stock verifiers check it.
    pub fn tried(&mut self, meter: &mut Meter, signed: Vec<Vec<u8>>) {
        self.attempts += 1;
        self.waits = signed.is_empty();
        meter.attempts(1, signed.len() as u64);
        for signature in signed {
            stock::assert_verifies(&self.public_key, b"", &self.message(), &signature);
            meter.signed();
            self.signatures.push(signature);
        }
    }

    /// The seconds that the busiest party spent on batches ahead of a message, without the public tables.
    pub fn batch_time(&self, meter: &Meter) -> f64 {
        meter.of(Phase::Offline).cpu.iter().copied().fold(0.0, f64::max) - self.expansion
    }

    /// The void attempts, and all that were prepared.
    pub fn void_share(&self) -> (f64, u64) {
        (self.void as f64, self.void + self.attempts)
    }
}

/// Why a party sent nothing in a round. An empty message is still a message.
enum Quiet {
    Listens,
    Aborts(Abort),
}

pub type Sent = Result<Option<Vec<u8>>, Abort>;

/// One delivery to these places, and their next messages. The last delivery of a session counts as no round.
pub fn deliver<P: Send>(
    meter: &mut Meter,
    numbers: &[usize],
    places: &[usize],
    slots: &mut [P],
    to: To,
    last: bool,
    step: &(impl Fn(usize, &mut P, &[u8]) -> Sent + Sync),
) -> Result<Vec<Option<Vec<u8>>>, Ended> {
    let ids: Vec<usize> = places.iter().map(|&place| numbers[place]).collect();
    let listed = slots.iter_mut().enumerate().filter(|(place, _)| places.contains(place)).collect();
    let work = |_: usize, (place, slot): (usize, &mut P), incoming: &[u8]| match step(place, slot, incoming) {
        Ok(Some(message)) => Ok(((), message)),
        Ok(None) => Err(Quiet::Listens),
        Err(abort) => Err(Quiet::Aborts(abort)),
    };
    let answers = if last {
        meter.deliver_by_value(&ids, listed, to, work)
    } else {
        meter.round_by_value(&ids, listed, to, work)
    };
    let (mut messages, mut aborts, mut missing) = (vec![None; numbers.len()], Vec::new(), None);
    for (&place, answer) in places.iter().zip(answers) {
        match answer {
            Ok(((), message)) => messages[place] = Some(message),
            Err(Silence::Aborted(Quiet::Listens)) => {}
            Err(Silence::Aborted(Quiet::Aborts(abort))) => aborts.push((place, abort)),
            Err(Silence::Dropped) => missing = Some(place),
        }
    }
    match (aborts.is_empty(), missing) {
        (false, _) => Err(Ended::Parties(aborts)),
        (true, Some(place)) => Err(Ended::Missing(place)),
        (true, None) => Ok(messages),
    }
}

/// A session from its task to its end. start gives a party's first message and step its later ones.
#[allow(clippy::too_many_arguments)]
pub fn carry<S: Session, P: Send>(
    meter: &mut Meter,
    mut coordinator: Coordinator<S>,
    context: &S::Context,
    task: &[u8],
    numbers: &[usize],
    slots: &mut [P],
    start: impl Fn(usize, &mut P, &[u8]) -> Sent + Sync,
    step: impl Fn(usize, &mut P, &[u8]) -> Sent + Sync,
) -> Result<S::AtCoordinator, Ended> {
    let everyone: Vec<usize> = (0..numbers.len()).collect();
    let mut messages = deliver(meter, numbers, &everyone, slots, To::All(task), false, &start)?;
    loop {
        for place in coordinator.owing() {
            let message = messages[place].take().ok_or(Ended::Missing(place))?;
            meter.coordinator(|| coordinator.take(place, &message)).map_err(Ended::Coordinator)?;
        }
        let turn = meter.coordinator(|| coordinator.close(context)).map_err(Ended::Coordinator)?;
        if !turn.readers.is_empty() {
            let last = turn.done.is_some();
            messages = if turn.replies.alike() {
                let to = To::All(turn.replies.common(turn.readers[0]));
                deliver(meter, numbers, &turn.readers, slots, to, last, &step)?
            } else {
                let each: Vec<Vec<u8>> =
                    meter.coordinator(|| turn.readers.iter().map(|&place| turn.replies.to(place)).collect());
                deliver(meter, numbers, &turn.readers, slots, To::Each(&each), last, &step)?
            };
        }
        if let Some(done) = turn.done {
            return Ok(done);
        }
    }
}

/// A party in a session, and what it ended with.
pub struct Slot<S: Session> {
    party: Option<Party<S>>,
    done: Option<S::AtParty>,
    mark: Option<Mark>,
}

impl<S: Session> Slot<S> {
    pub fn empty() -> Self {
        Slot { party: None, done: None, mark: None }
    }

    pub fn begin(&mut self, started: Result<(Party<S>, Vec<u8>), Abort>) -> Sent {
        let (party, message) = started?;
        self.party = Some(party);
        Ok(Some(message))
    }

    pub fn step(&mut self, context: &S::Context, incoming: &[u8]) -> Sent {
        match self.party.as_mut().ok_or(Abort::OutOfTurn)?.round(context, incoming)? {
            Step::Send(message) | Step::Last(message) | Step::Store(_, message) => Ok(Some(message)),
            Step::Listen => Ok(None),
            Step::Done(value) => {
                self.done = Some(value);
                Ok(None)
            }
        }
    }
}

impl<S: Session<AtParty = Share>> Slot<S> {
    /// A step by the call that gives the mark.
    fn marking(&mut self, round: impl FnOnce(&mut Party<S>) -> Result<Step<(Share, Mark)>, Abort>) -> Sent {
        match round(self.party.as_mut().ok_or(Abort::OutOfTurn)?)? {
            Step::Send(message) | Step::Last(message) | Step::Store(_, message) => Ok(Some(message)),
            Step::Listen => Ok(None),
            Step::Done((share, mark)) => {
                (self.done, self.mark) = (Some(share), Some(mark));
                Ok(None)
            }
        }
    }
}

fn marks<S: Session>(slots: &[Slot<S>]) -> Vec<Mark> {
    slots.iter().filter_map(|slot| slot.mark.clone()).collect()
}

pub fn results<S: Session>(slots: Vec<Slot<S>>) -> Result<Vec<S::AtParty>, Ended> {
    slots.into_iter().map(|slot| slot.done.ok_or(Ended::Nothing("a party has no result"))).collect()
}

/// Fresh identities and their committee, with this order number.
pub fn committee(t: usize, n: usize, set: u8, seeds: Seeds, number: u64) -> (Vec<Identity>, Committee) {
    let identities: Vec<Identity> = (0..n).map(|i| Identity::new(seeds.get("identity", i, number))).collect();
    let keys: Vec<Vec<u8>> = identities.iter().map(|identity| identity.public_key().to_vec()).collect();
    let committee =
        Committee::new(t as u8, set, &keys, [0; 32], number).expect("the committee is well formed");
    (identities, committee)
}

/// The consent to move this share to this committee.
pub fn consent(share: &Share, new: &Committee) -> Consent {
    Consent { sharing: share.key_file(), index: share.index(), target: new.hash() }
}

/// One key generation of T of N.
pub fn keygen<E: Engine + Send>(
    meter: &mut Meter,
    crs: &mut Crs,
    size: (usize, usize),
    set: u8,
    seeds: Seeds,
    number: u64,
) -> Result<Group, Ended> {
    meter.begin(Phase::Keygen);
    one_try::<E>(meter, crs, size, set, seeds, number)
}

/// Public tables that the parties with these numbers each expand. They share one process and one copy, and the meter
/// counts the work at each of them. The seconds of this work come with the tables.
pub fn expanded<T>(
    meter: &mut Meter,
    numbers: &[usize],
    expand: impl FnOnce() -> Result<T, Abort>,
) -> Result<(T, f64), Ended> {
    let (tables, time) = meter::thread_time(expand);
    let mut parties = vec![(); numbers.iter().max().map_or(0, |&most| most + 1)];
    meter.local(numbers, &mut parties, |_, _| meter::charge((time, time)));
    Ok((tables.map_err(Ended::Coordinator)?, time))
}

/// A key of T of N, from no reference string. The phase begins once, so tries that end by chance count toward the key
/// that passes.
pub fn key<E: Engine + Send>(
    meter: &mut Meter,
    (t, n): (usize, usize),
    set: u8,
    seeds: Seeds,
) -> Result<Group, Ended> {
    let on = committee(t, n, set, seeds, 0).1;
    meter.begin(Phase::Keygen);
    // The coordinator's calls take a string too, and read none of it.
    meter.coordinator(Crs::new);
    let (mut crs, _) = expanded(meter, &Vec::from_iter(0..n), || {
        let mut crs = Crs::new();
        crs.prepare_keygen(&on).map(|()| crs)
    })?;
    lucky(|number| {
        meter.restart(Phase::Keygen);
        one_try::<E>(meter, &mut crs, (t, n), set, seeds, number)
    })
}

fn one_try<E: Engine + Send>(
    meter: &mut Meter,
    crs: &mut Crs,
    (t, n): (usize, usize),
    set: u8,
    seeds: Seeds,
    number: u64,
) -> Result<Group, Ended> {
    let (identities, committee) = committee(t, n, set, seeds, 0);
    crs.prepare_keygen(&committee).map_err(Ended::Coordinator)?;
    let crs = &*crs;
    let opened = meter.coordinator(|| Keygen::<E>::coordinator(&committee));
    let (coordinator, task) = opened.map_err(Ended::Coordinator)?;
    let (numbers, mut slots): (Vec<usize>, Vec<Slot<Keygen<E>>>) = (0..n).map(|i| (i, Slot::empty())).unzip();
    let start = |i: usize, slot: &mut Slot<Keygen<E>>, task: &[u8]| {
        slot.begin(Keygen::party(crs, &identities[i], &committee, task, seeds.get("keygen", i, number)))
    };
    let step = |_: usize, s: &mut Slot<Keygen<E>>, m: &[u8]| s.marking(|party| Keygen::round(party, crs, m));
    let key = carry(meter, coordinator, crs, &task, &numbers, &mut slots, start, step)?;
    let (marks, shares) = (marks(&slots), results(slots)?);
    meter.store(shares[0].write().len() + pool::BESIDE_SHARE);
    Ok(Group { identities, committee, key, shares, marks, first: 0 })
}

/// One batch of preprocessing on these rising indices of the committee, from 1.
pub fn batch<E: Engine + Send>(
    meter: &mut Meter,
    crs: &mut Crs,
    group: &Group,
    signers: &[u8],
    attempts: u8,
    seeds: Seeds,
    number: u64,
) -> Result<Ready, Ended> {
    crs.prepare_batch(&group.committee, &group.key, signers, attempts).map_err(Ended::Coordinator)?;
    batch_on::<E>(meter, crs, group, signers, attempts, seeds, number)
}

/// The same on a reference string that is already expanded for it.
pub fn batch_on<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    group: &Group,
    signers: &[u8],
    attempts: u8,
    seeds: Seeds,
    number: u64,
) -> Result<Ready, Ended> {
    meter.begin(Phase::Offline);
    begun_batch::<E>(meter, crs, group, signers, attempts, seeds, number)
}

/// The numbers of these indices of a group on the meter.
pub fn numbers(group: &Group, signers: &[u8]) -> Vec<usize> {
    signers.iter().map(|&i| group.first + i as usize - 1).collect()
}

fn begun_batch<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    group: &Group,
    signers: &[u8],
    attempts: u8,
    seeds: Seeds,
    number: u64,
) -> Result<Ready, Ended> {
    let opened =
        meter.coordinator(|| Batch::<E>::coordinator(&group.committee, &group.key, signers, attempts));
    let (coordinator, task) = opened.map_err(Ended::Coordinator)?;
    let numbers = numbers(group, signers);
    let mut slots: Vec<Slot<Batch<E>>> = signers.iter().map(|_| Slot::empty()).collect();
    let start = |place: usize, slot: &mut Slot<Batch<E>>, task: &[u8]| {
        let share = &group.shares[signers[place] as usize - 1];
        slot.begin(Batch::party(
            crs,
            &group.identities[signers[place] as usize - 1],
            share,
            task,
            seeds.get("batch", numbers[place], number),
        ))
    };
    let done = carry(meter, coordinator, crs, &task, &numbers, &mut slots, start, |_, s, m| s.step(crs, m))?;
    Ok(Ready { coordinator: done, signers: results(slots)?, numbers, sharing: group.shares[0].key_file() })
}

/// The online rounds on these attempts and a message under the empty context. It gives each signature that came.
pub fn sign(
    meter: &mut Meter,
    ready: &mut Ready,
    attempts: &[u8],
    message: &[u8],
) -> Result<Vec<Vec<u8>>, Ended> {
    online(meter, ready, attempts, &formatted(b"", message).expect("the context is short"), None)
}

/// The online rounds on the group's key file.
pub fn sign_key_file(
    meter: &mut Meter,
    ready: &mut Ready,
    group: &Group,
    attempts: &[u8],
) -> Result<Vec<Vec<u8>>, Ended> {
    online(meter, ready, attempts, &group.key.key_file(group.committee.order()), Some(&group.marks))
}

fn online(
    meter: &mut Meter,
    ready: &mut Ready,
    attempts: &[u8],
    message: &[u8],
    marks: Option<&[Mark]>,
) -> Result<Vec<Vec<u8>>, Ended> {
    meter.begin(Phase::Online);
    let opened = meter.coordinator(|| ready.coordinator.request(attempts, message));
    let (coordinator, request) = opened.map_err(Ended::Coordinator)?;
    let mut slots: Vec<(&mut Prepared, Slot<Signing>)> =
        ready.signers.iter_mut().map(|p| (p, Slot::empty())).collect();
    let sharing = &ready.sharing;
    let start = |place: usize, slot: &mut (&mut Prepared, Slot<Signing>), request: &[u8]| {
        let index = slot.0.signers()[place] as usize;
        slot.1.begin(match marks {
            Some(marks) => slot.0.sign_key_file(&marks[index - 1], request),
            None => slot.0.sign(sharing, request, message),
        })
    };
    let step =
        |_: usize, slot: &mut (&mut Prepared, Slot<Signing>), incoming: &[u8]| slot.1.step(slot.0, incoming);
    carry(meter, coordinator, &ready.coordinator, &request, &ready.numbers, &mut slots, start, step)
}

/// A party of a resharing.
#[allow(clippy::large_enum_variant)]
enum Side<E: Engine> {
    Old(Slot<Reshare<E>>),
    New(Slot<Join<E>>),
}

/// A resharing from these indices of the group to a fresh committee of T' of N', whose numbers on the meter follow
/// the group's.
pub fn reshare<E: Engine + Send>(
    meter: &mut Meter,
    crs: &mut Crs,
    group: &Group,
    signers: &[u8],
    (t, n): (usize, usize),
    seeds: Seeds,
    number: u64,
) -> Result<Group, Ended> {
    let (identities, new) = committee(t, n, group.committee.set(), seeds, 1);
    crs.prepare_reshare(&group.committee, &group.key, signers).map_err(Ended::Coordinator)?;
    let crs = &*crs;
    meter.begin(Phase::Reshare);
    let opened = meter.coordinator(|| Reshare::<E>::coordinator(&group.committee, &group.key, signers, &new));
    let (coordinator, task) = opened.map_err(Ended::Coordinator)?;
    let first = group.first + group.shares.len();
    let numbers: Vec<usize> =
        signers.iter().map(|&i| group.first + i as usize - 1).chain(first..first + n).collect();
    let old = signers.iter().map(|_| Side::Old(Slot::empty()));
    let mut slots: Vec<Side<E>> = old.chain((0..n).map(|_| Side::New(Slot::empty()))).collect();
    let start = |place: usize, side: &mut Side<E>, task: &[u8]| {
        let seed = || seeds.get("reshare", numbers[place], number);
        match side {
            Side::Old(slot) => {
                let i = signers[place] as usize - 1;
                let (identity, share) = (&group.identities[i], &group.shares[i]);
                slot.begin(Reshare::party(crs, identity, share, &new, &consent(share, &new), task, seed()))
            }
            Side::New(slot) => {
                let identity = &identities[place - signers.len()];
                slot.begin(Join::party(identity, &group.committee, &group.key, &new, task, seed()))
            }
        }
    };
    let step = |_: usize, side: &mut Side<E>, incoming: &[u8]| match side {
        Side::Old(slot) => slot.step(crs, incoming),
        Side::New(slot) => slot.marking(|party| Join::round(party, incoming)),
    };
    let key = carry(meter, coordinator, crs, &task, &numbers, &mut slots, start, step)?;
    let joined: Vec<_> = slots
        .into_iter()
        .filter_map(|side| if let Side::New(slot) = side { Some(slot) } else { None })
        .collect();
    Ok(Group { marks: marks(&joined), shares: results(joined)?, identities, committee: new, key, first })
}

/// Runs a session again, on the next number, while it ends by chance.
pub fn lucky<T>(mut session: impl FnMut(u64) -> Result<T, Ended>) -> Result<T, Ended> {
    let mut number = 0;
    loop {
        match session(number) {
            Err(ended) if ended.by_chance() && number < 8 => number += 1,
            result => return result,
        }
    }
}

/// The last T indices of a group.
pub fn last_signers(group: &Group) -> Vec<u8> {
    let (t, n) = (group.committee.threshold() as u8, group.committee.size() as u8);
    (n - t + 1..=n).collect()
}

/// The reference string that batches of this size read.
pub fn string(committee: &Committee, key: &GroupKey, signers: &[u8], attempts: u8) -> Result<Crs, Abort> {
    let mut crs = Crs::new();
    crs.prepare_batch(committee, key, signers, attempts).map(|()| crs)
}

/// Spends whole batches, one attempt at a time, until this many messages are signed. Stock verifiers check each
/// signature.
pub fn spend<E: Engine + Send>(
    meter: &mut Meter,
    crs: &mut Crs,
    group: &Group,
    signatures: u64,
    attempts: u8,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    crs.prepare_batch(&group.committee, &group.key, &last_signers(group), attempts)
        .map_err(Ended::Coordinator)?;
    spend_on::<E>(meter, crs, false, group, signatures, attempts, seeds)
}

/// The same on an expanded string, where the first batch may have begun.
fn spend_on<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    mut begun: bool,
    group: &Group,
    signatures: u64,
    attempts: u8,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    let (signers, mut outcome) = (last_signers(group), Outcome::new(group));
    while (outcome.signatures.len() as u64) < signatures {
        if outcome.batches > signatures + 8 {
            return Err(Ended::Nothing("no attempt signs"));
        }
        let base = 16 * outcome.batches;
        let mut ready = lucky(|number| {
            outcome.begin(meter, &mut begun, attempts as usize);
            begun_batch::<E>(meter, crs, group, &signers, attempts, seeds, base + number)
        })?;
        outcome.prepared(meter, attempts as usize, ready.coordinator.left().len());
        for number in ready.coordinator.left() {
            let signed = sign(meter, &mut ready, &[number], &outcome.message())?;
            outcome.tried(meter, signed);
        }
    }
    Ok(outcome)
}

/// A whole run from fresh identities: a key, and then whole batches until this many messages are signed. The signers
/// expand a new reference string for their batches.
pub fn run<E: Engine + Send>(
    meter: &mut Meter,
    t: usize,
    n: usize,
    set: u8,
    signatures: u64,
    attempts: u8,
    seeds: Seeds,
) -> Result<Outcome, Ended> {
    let group = key::<E>(meter, (t, n), set, seeds)?;
    let signers = last_signers(&group);
    meter.begin(Phase::Offline);
    let (crs, expansion) = expanded(meter, &numbers(&group, &signers), || {
        string(&group.committee, &group.key, &signers, attempts)
    })?;
    Ok(Outcome { expansion, ..spend_on::<E>(meter, &crs, true, &group, signatures, attempts, seeds)? })
}
