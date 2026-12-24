//! What tests, the demo and the benchmark share: four parties from a stock key, and an honest coordinator whose
//! requests and the parties' replies go through the meter.
#![allow(dead_code)]
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::{Coordinator, Counts, Status};
use nunatak_stateless::keygen::Party as KeygenParty;
use nunatak_stateless::keygen::coordinator::Coordinator as KeygenCoordinator;
use nunatak_stateless::keygen::disk::Disk;
use nunatak_stateless::keygen::seeds::{Certificate, Purpose};
use nunatak_stateless::keygen::wire::{self, Request, Signatures};
use nunatak_stateless::keys;
use nunatak_stateless::link::{Fact, Stop, formatted};
use nunatak_stateless::oracle::{RULES, View};
use nunatak_stateless::params::LIMIT;
use nunatak_stateless::party::Party;
use nunatak_stateless::reference::verdict_in_clear;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use zeroize::Zeroizing;

/// A copy of a party's disk, through its bytes.
pub fn copied(party: &KeygenParty) -> Disk {
    *Disk::decode(&party.disk().encode()).expect("a disk")
}

/// The four parties of one key.
pub struct World {
    /// Parties 0 to 3.
    pub parties: Vec<Party>,
    /// The public key.
    pub pk: Vec<u8>,
    /// The key's digest.
    pub kd: [u8; 64],
    /// Triples that failed on earlier messages, which the coordinator puts last.
    pub failed: Vec<[usize; 3]>,
    /// The encoded keys, for a party that is copied or restored.
    pub stored: Vec<Zeroizing<Vec<u8>>>,
    /// Whether every party drops its cached session before each request, as a party restarted between rounds would.
    pub lose_caches: bool,
    /// The refusals that ended sessions in the last signing: the party and its reason.
    pub refusals: Vec<(usize, Abort)>,
    /// How many times the coordinator goes through its order (None for its default).
    pub passes: Option<usize>,
    /// With honest parties, the attempts that the definition of the signature tests, as the last signing that
    /// signed found them (see [tested]).
    pub tested: usize,
    /// The requests of the last signing on which the caller's timer ran out.
    pub timed_out: usize,
    /// The source of each coordinator's fresh bytes, and the number of coordinators so far.
    pub fresh: (Seeds, u64),
}

/// A stamp for requests that a test forms itself.
pub const STAMP: [u8; 32] = [7; 32];

/// The context and the message inside a formatted message.
pub fn parts(formatted: &[u8]) -> (&[u8], &[u8]) {
    formatted[2..].split_at(formatted[1] as usize)
}

/// A party's answers on a formatted message, which most tests hold since they also need mu.
pub trait Approves {
    /// Party::answer on the context and the message inside approved.
    fn answer_on(&mut self, request: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort>;
    /// Party::answer_named on the same.
    fn named_on(&mut self, request: &[u8], approved: &[u8]) -> Result<Vec<u8>, Stop>;
}

impl Approves for Party {
    fn answer_on(&mut self, request: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort> {
        let (ctx, message) = parts(approved);
        self.answer(request, ctx, message)
    }
    fn named_on(&mut self, request: &[u8], approved: &[u8]) -> Result<Vec<u8>, Stop> {
        let (ctx, message) = parts(approved);
        self.answer_named(request, ctx, message)
    }
}

/// A coordinator for a formatted message, on fixed fresh bytes.
#[allow(clippy::too_many_arguments)]
pub fn coordinator(
    pk: &[u8],
    kd: View,
    approved: &[u8],
    plan: u8,
    live: usize,
    spare: usize,
    attempts: usize,
    order: Vec<[usize; 3]>,
) -> Result<Coordinator, Abort> {
    let (ctx, message) = parts(approved);
    Coordinator::new(pk, kd, ctx, message, &[9; 32], plan, live, spare, attempts, order)
}

/// The attempts that a signing decided on nonces up to the one that signed: each that failed (T1) or (T2), the
/// passing one of each nonce that then failed (T3), and the one that signed. Attempts on later nonces, which a
/// schedule with several live nonces runs ahead, are left out, so that every schedule counts the same attempts.
fn tested(c: &Coordinator) -> usize {
    let mut facts = Vec::new();
    for party in 0..4 {
        for fact in c.cookies_of(party) {
            if !facts.contains(&fact) {
                facts.push(fact);
            }
        }
    }
    let (mut signing, mut passed) = (0, 1);
    while facts.contains(&Fact::High(signing)) {
        // A nonce whose last attempt failed had no passing attempt.
        if !facts.contains(&Fact::Low(signing, LIMIT - 1)) {
            passed += 1;
        }
        signing += 1;
    }
    passed + facts.iter().filter(|f| matches!(f, Fact::Low(nu, _) if *nu <= signing)).count()
}

/// The verdict on an attempt: whether it passes (T1) and (T2), and whether its nonce then passes (T3).
pub type Verdict = (bool, bool);
/// The attempt fails (T1) or (T2).
pub const FAILS: Verdict = (false, false);
/// The attempt passes (T1) and (T2), and its nonce fails (T3) on it.
pub const ENDS_NONCE: Verdict = (true, false);
/// The attempt passes all three tests.
pub const SIGNS: Verdict = (true, true);

/// The 24 choices of roles (D, E1, E2) among four parties, in a fixed order.
pub fn all_roles() -> Vec<[usize; 3]> {
    let mut out = Vec::new();
    for d in 0..4 {
        for e1 in 0..4 {
            for e2 in 0..4 {
                if d != e1 && d != e2 && e1 != e2 {
                    out.push([d, e1, e2]);
                }
            }
        }
    }
    out
}

/// One choice of roles for each of the four triples, so that each party is left out once.
pub fn four_triples() -> Vec<[usize; 3]> {
    vec![[0, 1, 2], [3, 0, 1], [2, 3, 0], [1, 2, 3]]
}

/// How a signing goes: the plan of the adder, the nonces live at once, and the attempts a nonce in a session.
#[derive(Clone, Copy, Debug)]
pub struct Schedule {
    /// 0 for one exchange a digit, 1 for two exchanges before the carry's.
    pub plan: u8,
    /// Nonces live at once.
    pub nonces: usize,
    /// Nonces rounded ahead of the live ones.
    pub spare: usize,
    /// Attempts a nonce in each session.
    pub attempts: usize,
}

/// The schedule of the first row of Table 1 of proofs/stateless-four.md, on plan 1.
pub const CALM: Schedule = Schedule { plan: 1, nonces: 1, spare: 0, attempts: 2 };

impl World {
    /// A fresh key from the seeds of a run, split by a trusted dealer.
    pub fn generate(seeds: Seeds) -> World {
        let seed: [u8; 32] = seeds.get("key", 0, 0);
        let (pk, stored) = keys::generate(&seed).expect("a key");
        let mut parties = Vec::new();
        for i in 0..4 {
            parties.push(Party::decode(&stored[i]).expect("stored keys"));
        }
        let kd = parties[0].keys().kd;
        World {
            parties,
            pk,
            kd,
            failed: Vec::new(),
            stored: stored.to_vec(),
            lose_caches: false,
            refusals: Vec::new(),
            passes: None,
            tested: 0,
            timed_out: 0,
            fresh: (seeds, 0),
        }
    }

    /// The first message "name i", under the empty context, on which each listed attempt (nu, a) has its verdict, so
    /// that a test meets the steps that it needs whatever the hashes give.
    pub fn message_with(&self, name: &str, wanted: &[(u32, u32, Verdict)]) -> Vec<u8> {
        let stored = &self.stored;
        let search = move || {
            let keys = [0, 1, 2, 3].map(|i| keys::Keys::decode(&stored[i]).expect("stored keys"));
            for i in 0..4000 {
                let message = format!("{name} {i}").into_bytes();
                let m = formatted(b"", &message).expect("a short context");
                if wanted.iter().all(|&(nu, a, verdict)| verdict_in_clear(&keys, &m, nu, a) == Some(verdict))
                {
                    return message;
                }
            }
            panic!("no message fits")
        };
        // Four decoded keys are large, so the search has a stack of its own.
        std::thread::scope(|scope| {
            let thread = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(scope, search);
            thread.expect("a thread").join().expect("a message")
        })
    }

    /// Signs one message: the coordinator tries the triples in order, those that failed before last, and sends
    /// every request and reply through the meter.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        ctx: &[u8],
        message: &[u8],
        schedule: Schedule,
        order: &[[usize; 3]],
    ) -> Result<(Vec<u8>, Counts), Abort> {
        let mut triples = Vec::new();
        for i in 0..order.len() {
            if !self.failed.contains(&order[i]) {
                triples.push(order[i]);
            }
        }
        for i in 0..order.len() {
            if self.failed.contains(&order[i]) {
                triples.push(order[i]);
            }
        }
        let fresh = self.fresh.0.get("stamps", 0, self.fresh.1);
        self.fresh.1 += 1;
        let mut c = Coordinator::new(
            &self.pk,
            self.kd,
            ctx,
            message,
            &fresh,
            schedule.plan,
            schedule.nonces,
            schedule.spare,
            schedule.attempts,
            triples,
        )?;
        if let Some(n) = self.passes {
            c = c.with_passes(n);
        }
        self.drive(meter, &mut c, ctx, message)
    }

    /// Runs a coordinator to its end through the meter.
    pub fn drive(
        &mut self,
        meter: &mut Meter,
        c: &mut Coordinator,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<(Vec<u8>, Counts), Abort> {
        meter.begin(Phase::Online);
        self.timed_out = 0;
        // The last request sent to each party, for the timer that reports a silent party.
        let mut last: [Vec<u8>; 4] = Default::default();
        // A bound on rounds far above any honest signing, so that a coordinator that never ends fails a test.
        for _ in 0..20_000 {
            let requests = meter.coordinator(|| c.requests());
            if requests.is_empty() {
                // Nothing to send while a request is open: the timer runs out, and the party counts as silent.
                let open = c.open();
                if open.is_empty() || *c.status() != Status::Going {
                    break;
                }
                for party in open {
                    if c.take(party, &last[party], Err(Abort::Link)) {
                        self.timed_out += 1;
                    }
                }
                continue;
            }
            let mut ids = Vec::new();
            let mut messages = Vec::new();
            for (party, bytes) in requests {
                last[party] = bytes.clone();
                ids.push(party);
                messages.push(bytes);
            }
            let lose = self.lose_caches;
            let replies = meter.round(&ids, &mut self.parties, To::Each(&messages), |_, p: &mut Party, m| {
                if lose {
                    p.forget();
                }
                p.answer(m, ctx, message)
            });
            meter.coordinator(|| {
                for (k, reply) in replies.into_iter().enumerate() {
                    // A request or reply that was lost leaves the request open, until the timer runs out on it.
                    match reply {
                        Ok(bytes) => c.take(ids[k], &messages[k], Ok(bytes)),
                        Err(Silence::Aborted(a)) => c.take(ids[k], &messages[k], Err(a)),
                        Err(Silence::Dropped) => false,
                    };
                }
            });
        }
        for t in c.failed() {
            if !self.failed.contains(t) {
                self.failed.push(*t);
            }
        }
        // A triple that signed leaves the memory, which only orders triples and names nobody.
        if let Some(t) = c.signer() {
            self.failed.retain(|x| *x != t);
        }
        self.refusals = c.refusals().to_vec();
        match c.status() {
            Status::Signed(sig) => {
                meter.signed_stock(&self.pk, ctx, message, sig);
                self.tested = tested(c);
                Ok((sig.clone(), c.counts()))
            }
            _ => Err(Abort::Order),
        }
    }

    /// Drops every party's cached session, as restarts would.
    pub fn forget_all(&mut self) {
        for p in self.parties.iter_mut() {
            p.forget();
        }
    }
}

/// A last delivery, and then the stored keys that the caller reads.
pub trait Ends {
    /// The stored keys after the delivery, or the refusal.
    fn end(&mut self, delivery: &[u8]) -> Result<Zeroizing<Vec<u8>>, Abort>;
}

impl Ends for KeygenParty {
    fn end(&mut self, delivery: &[u8]) -> Result<Zeroizing<Vec<u8>>, Abort> {
        self.finish(delivery)?;
        self.stored().ok_or(Abort::Key)
    }
}

/// The caller's write of a party's disk, which comes before the outcome of a call leaves. Here the bytes go nowhere.
fn written<T>(party: &KeygenParty, outcome: T) -> T {
    drop(party.disk().encode());
    outcome
}

/// How many coordinators the callers of the tests name to each party.
pub const COORDINATORS: usize = 4;

/// The identity key pair of coordinator k. Those below [COORDINATORS] are named.
pub fn coordinator_key(k: usize) -> (Vec<u8>, Zeroizing<Vec<u8>>) {
    nunatak_stateless::ext::identity(&[200 + k as u8; 32])
}

/// A party to which the callers have named the coordinators.
pub fn named(mut party: KeygenParty) -> KeygenParty {
    for k in 0..COORDINATORS {
        party.name_coordinator(&coordinator_key(k).0).expect("a name");
    }
    party
}

/// The bytes from which the first coordinator draws its stamps.
pub const FIRST_STAMPS: [u8; 32] = [100; 32];

/// Bytes for the stamps of a later start, which no other start gets.
pub fn later_stamps() -> [u8; 32] {
    static STARTS: AtomicU64 = AtomicU64::new(0);
    let mut fresh = [101; 32];
    fresh[..8].copy_from_slice(&STARTS.fetch_add(1, Ordering::Relaxed).to_le_bytes());
    fresh
}

/// The first coordinator of a purpose, with key 0.
pub fn first_coordinator(purpose: &Purpose) -> KeygenCoordinator {
    let (key, secret) = coordinator_key(0);
    KeygenCoordinator::new(purpose, &key, &secret, &FIRST_STAMPS).expect("a coordinator")
}

/// The keys of all named coordinators.
pub fn coordinator_keys() -> Vec<Vec<u8>> {
    (0..COORDINATORS).map(|k| coordinator_key(k).0).collect()
}

/// Coordinator k, which takes over and holds nothing.
pub fn taking_over(purpose: &Purpose, k: usize) -> KeygenCoordinator {
    let (key, secret) = coordinator_key(k);
    let fresh = later_stamps();
    KeygenCoordinator::take_over(purpose, &key, &secret, &fresh, &coordinator_keys()).expect("a coordinator")
}

/// Coordinator k after a restart from its disk.
pub fn restarting(purpose: &Purpose, k: usize, disk: &[u8]) -> Result<KeygenCoordinator, Abort> {
    let (key, secret) = coordinator_key(k);
    KeygenCoordinator::restart(purpose, &key, &secret, &later_stamps(), &coordinator_keys(), disk)
}

/// A certificate on Lambda with these accepts, which coordinator k signs whatever they are, as one that lies does.
pub fn certificate(pi: &View, lambda: &View, accepts: Signatures, k: usize) -> Box<Certificate> {
    let (key, secret) = coordinator_key(k);
    Box::new(Certificate::make(pi, lambda, accepts, &key, &secret).expect("a certificate"))
}

/// The digest by which this party names a request or a delivery.
pub fn names(party: &KeygenParty, message: &[u8]) -> View {
    wire::answers(&party.disk().purpose, party.disk().me, message)
}

/// The outcome of a delivery on the link: the digest that names the delivery, and 255 or the code of a refusal.
pub fn outcome_bytes(named: &View, outcome: Result<(), Abort>) -> Vec<u8> {
    [&named[..], &[outcome.map_or_else(|e| e as u8, |()| 255)]].concat()
}

/// Reads an outcome.
pub fn read_outcome(bytes: &[u8]) -> Option<(View, Result<(), Abort>)> {
    use Abort::*;
    let reasons = [Malformed, Order, Link, Fact, Proof, Tag, Claim, Verify, Cache, Key, Unapproved];
    match bytes.split_first_chunk()? {
        (named, [255]) => Some((*named, Ok(()))),
        (named, [code]) => Some((*named, Err(*reasons.get(*code as usize)?))),
        _ => None,
    }
}

/// The kind of a request, which stands behind its stamp.
pub fn kind(request: &[u8]) -> u8 {
    wire::unstamped(request)[0]
}

/// A request under the stamp of the sent one.
pub fn restamped(sent: &[u8], request: &Request) -> Vec<u8> {
    wire::stamped(sent[1..=wire::STAMP].try_into().expect("a stamp"), &request.encode())
}

/// The step that a request asks for, without the view that it names or the transcript on which it rests.
pub fn last_step(request: &[u8]) -> Option<Request> {
    match Request::decode(request).ok()? {
        Request::At { request, .. } => Some(*request),
        Request::Whole(mut steps) => steps.pop(),
        other => Some(other),
    }
}

/// The purpose of a key generation among four parties with identity keys from the seeds of a run, and the parties
/// with their identity secrets and purpose seeds, each with the named coordinators.
pub fn keygen_parties(seeds: Seeds) -> (Purpose, Vec<KeygenParty>) {
    let (purpose, parties) = unnamed_parties(seeds, b"a key for the stateless signer");
    (purpose, parties.into_iter().map(named).collect())
}

/// The purpose of a task and its parties, to which no coordinator is named yet.
pub fn unnamed_parties(seeds: Seeds, task: &[u8]) -> (Purpose, Vec<KeygenParty>) {
    let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut secrets = Vec::new();
    for i in 0..4 {
        let (pk, sk) = nunatak_stateless::ext::identity(&seeds.get("identity", i, 0));
        identities[i] = pk;
        secrets.push(sk);
    }
    let purpose = Purpose { task: task.to_vec(), identities, rules: RULES };
    let mut parties = Vec::new();
    for i in 0..4 {
        let fresh = seeds.get("purpose", i, 0);
        parties.push(KeygenParty::new(i, &purpose, &secrets[i], &fresh).expect("a party"));
    }
    (purpose, parties)
}

/// What a key generation gave: each party's stored keys, or none, and the coordinator's counts and names.
pub struct Generated {
    /// The encoded keys of each party that finished.
    pub stored: Vec<Option<Zeroizing<Vec<u8>>>>,
    /// Lists, repeats and complaints.
    pub counts: nunatak_stateless::keygen::coordinator::Counts,
    /// The parties that the coordinator named.
    pub named: [bool; 4],
    /// Whether the coordinator ended, with no delivery due.
    pub done: bool,
    /// The refusals that parties gave, with the party.
    pub refusals: Vec<(usize, Abort)>,
}

/// Runs key generation to its end through the meter under Phase::Keygen, with an honest coordinator.
pub fn run_keygen(
    meter: &mut Meter,
    purpose: &nunatak_stateless::keygen::seeds::Purpose,
    parties: &mut [nunatak_stateless::keygen::Party],
) -> Generated {
    meter.begin(Phase::Keygen);
    let mut c = first_coordinator(purpose);
    let mut stored = vec![None; 4];
    drive_keygen(meter, &mut c, parties, &mut stored)
}

/// Drives a coordinator of key generation through the meter until it ends, keeping each party's stored keys.
pub fn drive_keygen(
    meter: &mut Meter,
    c: &mut nunatak_stateless::keygen::coordinator::Coordinator,
    parties: &mut [nunatak_stateless::keygen::Party],
    stored: &mut [Option<Zeroizing<Vec<u8>>>],
) -> Generated {
    use nunatak_stateless::keygen::coordinator::Status as KeygenStatus;
    // A bound far above any run, so that a coordinator that never ends fails a test.
    for _ in 0..400 {
        match c.status() {
            KeygenStatus::Going => {
                // The coordinator's disk is written before its requests leave.
                let (requests, _disk) = meter.coordinator(|| (c.requests(), c.disk()));
                if requests.is_empty() {
                    continue;
                }
                let mut ids = Vec::new();
                let mut messages = Vec::new();
                for (party, bytes) in requests {
                    ids.push(party);
                    messages.push(bytes);
                }
                let replies = meter.round(&ids, parties, To::Each(&messages), |_, p, m| {
                    let reply = p.answer(m);
                    written(p, reply)
                });
                meter.coordinator(|| {
                    for (k, reply) in replies.into_iter().enumerate() {
                        let reply = reply.map_err(|e| match e {
                            Silence::Aborted(a) => a,
                            Silence::Dropped => Abort::Link,
                        });
                        c.take(ids[k], reply);
                    }
                });
            }
            KeygenStatus::Deliver => {
                let deliveries = meter.coordinator(|| c.deliveries());
                let mut ids = Vec::new();
                let mut messages = Vec::new();
                for (party, bytes) in deliveries {
                    ids.push(party);
                    messages.push(bytes);
                }
                // The coordinator reads the outcomes, so the delivery counts as a round.
                let kept = Mutex::new(&mut *stored);
                let outcomes = meter.round(&ids, parties, To::Each(&messages), |i, p, m| {
                    let (named, outcome) = p.finish_named(m);
                    let keys = outcome.and_then(|()| p.stored().ok_or(Abort::Key));
                    let outcome = keys.map(|bytes| kept.lock().unwrap()[i] = Some(bytes));
                    written(p, Ok::<_, Abort>(outcome_bytes(&named, outcome)))
                });
                let pi = parties[0].disk().purpose;
                meter.coordinator(|| {
                    for (k, bytes) in outcomes.into_iter().enumerate() {
                        if let Some((named, outcome)) = bytes.ok().and_then(|b| read_outcome(&b)) {
                            c.delivered(ids[k], &named, outcome);
                        }
                        if c.awaits(ids[k]) {
                            // The timer runs out.
                            c.delivered(ids[k], &wire::answers(&pi, ids[k], &messages[k]), Err(Abort::Link));
                        }
                    }
                });
            }
            KeygenStatus::Done | KeygenStatus::Failed => break,
        }
    }
    Generated {
        stored: stored.to_vec(),
        counts: c.counts(),
        named: c.named(),
        done: c.status() == KeygenStatus::Done,
        refusals: c.refusals().to_vec(),
    }
}

impl World {
    /// A fresh key from distributed key generation on the seeds of a run, through the meter under Phase::Keygen.
    pub fn keygen(meter: &mut Meter, seeds: Seeds) -> World {
        let (purpose, mut parties) = unnamed_parties(seeds, b"a key for the stateless signer");
        let (key, secret) = nunatak_stateless::ext::identity(&seeds.get("coordinator", 0, 0));
        for party in parties.iter_mut() {
            let named = party.name_coordinator(&key);
            written(party, named).expect("a name");
        }
        let fresh = seeds.get("stamps of key generation", 0, 0);
        let mut c = KeygenCoordinator::new(&purpose, &key, &secret, &fresh).expect("a coordinator");
        meter.begin(Phase::Keygen);
        let generated = drive_keygen(meter, &mut c, &mut parties, &mut [None, None, None, None]);
        let mut stored = Vec::new();
        let mut signers = Vec::new();
        for i in 0..4 {
            let bytes = generated.stored[i].clone().expect("keys of every party");
            signers.push(Party::decode(&bytes).expect("stored keys"));
            // A party keeps its disk of key generation beside the signer's keys, for repairs.
            meter.store(bytes.len() + parties[i].disk().encode().len());
            stored.push(bytes);
        }
        let published = c.published().expect("final signatures");
        let (pk, kd) = (published.ready(&purpose).expect("a key that is ready"), published.kd);
        World {
            parties: signers,
            pk,
            kd,
            failed: Vec::new(),
            stored,
            lose_caches: false,
            refusals: Vec::new(),
            passes: None,
            tested: 0,
            timed_out: 0,
            fresh: (seeds, 0),
        }
    }
}
