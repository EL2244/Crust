//! An in-memory committee and network, which the tests, the demo and the benchmark share.
#![allow(dead_code, clippy::result_large_err)]
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use moulin_majority_full::signer::*;

/// A disk in memory.
#[derive(Default)]
pub struct Memory(pub Mutex<BTreeMap<[u8; 64], Secret<Vec<u8>>>>);

impl Disk for Memory {
    fn read(&self, name: &[u8; 64]) -> Option<Secret<Vec<u8>>> {
        self.0.lock().unwrap().get(name).cloned()
    }
    fn lacks(&self, name: &[u8; 64]) -> bool {
        !self.0.lock().unwrap().contains_key(name)
    }
    fn create(&self, name: &[u8; 64], bytes: &[u8]) -> bool {
        let mut files = self.0.lock().unwrap();
        !files.contains_key(name) && files.insert(*name, Secret::new(bytes.to_vec())).is_none()
    }
}

/// A source of random bytes for one process.
pub type Source = Box<dyn FnMut(&mut [u8]) + Send>;

/// Fresh seeds of the harness. They follow from one seed of the process, which HARNESS_SEED sets and a panic prints,
/// so a host takes the system's source instead.
pub fn fresh() -> Source {
    Box::new(|out| {
        out.chunks_mut(64).for_each(|part| part.copy_from_slice(&harness::seed::fresh::<64>()[..part.len()]))
    })
}

/// Bytes that follow from the label alone, so that a run can be replayed.
pub fn fixed(label: String) -> Source {
    let mut count = 0;
    Box::new(move |out| {
        for part in out.chunks_mut(64) {
            part.copy_from_slice(&harness::seed::fixed::<64>(&label, count)[..part.len()]);
            count += 1;
        }
    })
}

/// The bytes of one party for one purpose, from the seeds of a run.
pub fn seeded(seeds: Seeds, purpose: String, party: u8) -> Source {
    let mut count = 0;
    Box::new(move |out| {
        for part in out.chunks_mut(64) {
            part.copy_from_slice(&seeds.get::<64>(&purpose, party.into(), count)[..part.len()]);
            count += 1;
        }
    })
}

/// The parts in a row, each after its length in bits, as tasks, openings, reports and key files are written.
pub fn encode(parts: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    for part in parts {
        let bits = (8 * part.len() as u64).to_be_bytes();
        let skip = bits.iter().take(7).take_while(|&&byte| byte == 0).count();
        out.push(8 - skip as u8);
        out.extend([&bits[skip..], part].concat());
    }
    out
}

/// The parts of bytes that encode gave.
pub fn parts(mut bytes: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    while let Some((&width, rest)) = bytes.split_first() {
        let (bits, rest) = rest.split_at(width.into());
        let (part, rest) = rest.split_at(bits.iter().fold(0, |x, &byte| x << 8 | byte as usize) / 8);
        out.push(part);
        bytes = rest;
    }
    out
}

/// The time in nanoseconds, as the first count of a process's draws.
pub fn nanoseconds() -> u64 {
    let since = SystemTime::now().duration_since(UNIX_EPOCH).expect("a clock after 1970");
    since.as_nanos() as u64
}

/// One process, with the run that it is in.
pub struct Node {
    pub signer: Signer,
    /// The run that the process started last.
    pub run: Option<Run>,
    common: Arc<Vec<u8>>,
    /// Whether the last step gave a message, and whether that message is a complaint.
    said: Option<bool>,
    pub batch: Option<Batch>,
    pub report: Option<Report>,
}

impl Node {
    fn opened(&mut self, opened: Result<(Run, Vec<u8>), Error>) -> Result<Vec<u8>, Error> {
        let (run, message) = opened?;
        (self.run, self.said) = (Some(run), Some(false));
        Ok(message)
    }

    fn step(&mut self, number: usize, private: &[u8]) -> Result<Vec<u8>, Error> {
        let reply =
            Reply { common: std::mem::take(&mut self.common), private: private.to_vec(), round: number };
        self.said = None;
        match self.signer.step(self.run.ok_or(Error::NoSuchRun)?, reply)? {
            Next::Send(message) | Next::Last(message) | Next::Reshared(message) => {
                self.said = Some(false);
                return Ok(message);
            }
            Next::Complaint(message) => {
                self.said = Some(true);
                return Ok(message);
            }
            Next::Report(report) => self.report = Some(report),
            Next::Ready(batch) => self.batch = Some(batch),
            Next::Missed => {}
        }
        Ok(Vec::new())
    }
}

/// What a test sees or alters on the network. Rounds count from 1 in each run.
pub trait Tap {
    /// The coordinator's first message, which names the run.
    fn opened(&mut self, _message: &[u8]) {}
    /// The next message of a party that the test plays itself, in place of the party's process.
    fn plays(&mut self, _party: Party) -> Option<Vec<u8>> {
        None
    }
    /// The message of a party in this round.
    fn sent(&mut self, _round: usize, _from: Party, _message: &mut Vec<u8>) {}
    /// The disclosure of a party that the test plays itself. It is empty if the party discloses nothing.
    fn discloses(&mut self, _party: Party) -> Option<Vec<u8>> {
        None
    }
    /// The disclosure of a party after a failed batch. It counts as a message of the round after the last.
    fn disclosed(&mut self, round: usize, from: Party, message: &mut Vec<u8>) {
        self.sent(round, from, message);
    }
    /// The two parts of the coordinator's reply to this round.
    fn replied(&mut self, _round: usize, _to: Party, _common: &mut Arc<Vec<u8>>, _private: &mut Vec<u8>) {}
    /// Whether the coordinator replays the parties of a failed batch on several threads.
    fn threads(&self) -> bool {
        false
    }
}

/// Leaves all messages as they are.
pub struct Honest;
impl Tap for Honest {}

/// Why a run ended early: the first error of a party or of the coordinator, and what the coordinator found.
pub struct Failure {
    pub error: Error,
    pub finding: Finding,
}

impl std::fmt::Debug for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}, named {:?}, pairs {:?}", self.error, self.finding.cheaters, self.finding.pairs)
    }
}

/// Carries a run from its first message to its outcome. The function place gives the index of a party in nodes.
fn carry<Out: Outcome>(
    meter: &mut Meter,
    mut session: Session<Out>,
    nodes: &mut [&mut Node],
    place: impl Fn(Party) -> usize,
    first: &[u8],
    open: impl Fn(usize, &mut Signer, &[u8]) -> Result<(Run, Vec<u8>), Error> + Sync,
    tap: &mut dyn Tap,
) -> Result<Out, Failure> {
    let everyone = session.places().to_vec();
    let mut asked = everyone.clone();
    let ids = |list: &[Party]| list.iter().map(|&party| place(party)).collect::<Vec<_>>();
    tap.opened(first);
    let mut answers = meter.round(&ids(&asked), nodes, To::All(first), |i, node, bytes| {
        let opened = open(i, &mut node.signer, bytes);
        node.opened(opened)
    });
    for round in 1.. {
        let (mut replies, mut error, mut heard) = (Vec::new(), None, Vec::new());
        for (&party, answer) in asked.iter().zip(answers) {
            let (answer, said) = match tap.plays(party) {
                Some(message) => (Ok(message), true),
                None => (answer, nodes[place(party)].said.is_some()),
            };
            match answer {
                Err(Silence::Aborted(e)) => error = error.or(Some(e)),
                Err(Silence::Dropped) => error = error.or(Some(Error::BadMessage)),
                Ok(mut message) if said => {
                    tap.sent(round, party, &mut message);
                    heard.push((party, message));
                }
                Ok(_) => {}
            }
        }
        for (party, message) in heard {
            match meter.coordinator(|| session.take_at(party, &message)) {
                Ok(taken) => replies.extend(taken.unwrap_or_default()),
                Err(e) => error = error.or(Some(e)),
            }
        }
        let outcome = match error {
            Some(e) => Err(e),
            None if session.noted() => Err(Error::BadMessage),
            None => meter.coordinator(|| session.advance()),
        };
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(error) => {
                // Before the lock of a batch the parties open their seeds, and the coordinator replays their work.
                if session.asks_disclosure() {
                    let disclosed = meter.round(&ids(&everyone), nodes, To::All(&[]), |_, node, _| {
                        node.signer.disclose(node.run.ok_or(Error::NoSuchRun)?)
                    });
                    for (&party, disclosed) in everyone.iter().zip(disclosed) {
                        let disclosed = match tap.discloses(party) {
                            Some(played) => Some(played).filter(|played| !played.is_empty()),
                            None => disclosed.ok(),
                        };
                        if let (Party::Old(old), Some(mut disclosed)) = (party, disclosed) {
                            tap.disclosed(round + 1, party, &mut disclosed);
                            _ = meter.coordinator(|| session.take_disclosure(old, &disclosed));
                        }
                    }
                }
                let on_threads = |work: &(dyn Fn() + Sync)| {
                    std::thread::scope(|scope| (0..2).for_each(|_| _ = scope.spawn(work)));
                };
                let finding = match tap.threads() {
                    true => session.finding_by(true, on_threads),
                    false => meter.coordinator(|| session.finding(true)),
                };
                return Err(Failure { error, finding });
            }
        };
        assert!(outcome.is_some() || !replies.is_empty(), "round {round} awaits a party that the test plays");
        // The common part goes out as one shared buffer, so that large committees fit in memory.
        let mut private = Vec::new();
        asked.clear();
        for (party, mut reply) in replies {
            tap.replied(round, party, &mut reply.common, &mut reply.private);
            let common = &reply.common;
            meter.deliver(&[place(party)], nodes, To::All(common), |_, node, bytes| {
                node.common =
                    if bytes.as_ptr() == common.as_ptr() { common.clone() } else { Arc::new(bytes.to_vec()) };
                Ok::<(), ()>(())
            });
            asked.push(party);
            private.push(reply.private);
        }
        let step = |_, node: &mut &mut Node, bytes: &[u8]| node.step(round, bytes);
        if let Some(outcome) = outcome {
            let done = meter.deliver(&ids(&asked), nodes, To::Each(&private), step);
            for (done, &party) in done.iter().zip(&asked).filter(|&(_, &party)| tap.plays(party).is_none()) {
                let i = place(party);
                let error = match done {
                    Err(Silence::Aborted(error)) => *error,
                    _ if nodes[i].said == Some(true) => Error::EchoFailed,
                    _ => continue,
                };
                return Err(Failure { error, finding: Finding::default() });
            }
            return Ok(outcome);
        }
        answers = meter.round(&ids(&asked), nodes, To::Each(&private), step);
    }
    unreachable!()
}

fn old(party: Party) -> usize {
    match party {
        Party::Old(number) | Party::New(number) => number as usize - 1,
    }
}

/// The label with the order number after that of the old label, since a key moves only to a higher one.
pub fn later(old: &[u8; 32], mut label: [u8; 32]) -> [u8; 32] {
    let order = u64::from_le_bytes(*old.first_chunk().expect("8 bytes"));
    label[..8].copy_from_slice(&order.checked_add(1).expect("a higher number is left").to_le_bytes());
    label
}

/// The bytes of a ready batch at one signer, were it written out: the opened difference to the key's mask, and for
/// each attempt the shares mod P and mod q and the public image.
pub fn batch_bytes(attempts: usize) -> usize {
    (44 * 2_816 + attempts * (44 * (2_816 + 256 + 121) + 23 * (2_816 + 1_536))) / 8
}

/// A committee of processes with their long-term keys and disks.
pub struct Group {
    pub committee: Committee,
    pub seeds: Vec<HostSeed>,
    pub disks: Vec<Arc<Memory>>,
    pub nodes: Vec<Node>,
    /// The coordinator's random source.
    pub source: Source,
    /// The count of attempts of the last batch.
    pub made: u8,
    /// The first count of a process's draws. Replayable runs start at 0, and take a new label for each start.
    pub first_count: fn() -> u64,
}

impl Group {
    /// A committee in which t parties sign. Party i takes its long-term key from keys(i), and its random bytes from
    /// random(i), for i from 1. The coordinator takes random(0).
    pub fn new(
        t: u8,
        n: u8,
        label: [u8; 32],
        keys: impl Fn(u8) -> Source,
        random: impl Fn(u8) -> Source,
    ) -> Self {
        let seeds: Vec<_> = (1..=n).map(|i| HostSeed::generate(keys(i)).expect("random bytes")).collect();
        let public: Vec<_> = seeds.iter().map(HostSeed::host_key).collect();
        let committee = Committee::new(t, 32, &public, &ct::open(label), &Title::from_bytes([6; 64]))
            .expect("3 <= t <= n <= 128");
        let disks = seeds.iter().map(|_| Arc::default()).collect();
        let (nodes, source) = (Vec::new(), random(0));
        let mut group = Self { committee, seeds, disks, nodes, source, made: 0, first_count: || 0 };
        group.restart(random);
        group
    }

    /// The bytes on the disk of the first party, and its long-term seed.
    pub fn lasting_bytes(&self) -> usize {
        self.disks[0].0.lock().unwrap().values().map(|share| share.len()).sum::<usize>() + 128
    }

    /// A committee on fresh seeds of the harness, whose processes count their draws from the time of their start.
    pub fn random(t: u8, n: u8) -> Self {
        Self::random_under(t, n, harness::seed::fresh())
    }

    /// The same, with a label that lets it take a key from this committee.
    pub fn random_later(&self, t: u8, n: u8) -> Self {
        Self::random_under(t, n, later(self.committee.label(), harness::seed::fresh()))
    }

    fn random_under(t: u8, n: u8, label: [u8; 32]) -> Self {
        let mut group = Self::new(t, n, label, |_| fresh(), |_| fresh());
        group.first_count = nanoseconds;
        group.restart(|_| fresh());
        group
    }

    /// A committee whose every byte follows from the name.
    pub fn replayable(t: u8, n: u8, name: &str) -> Self {
        Self::replayable_under(t, n, name, harness::seed::fixed(name, 0))
    }

    /// The same, with a label that lets it take a key from this committee.
    pub fn replayable_later(&self, t: u8, n: u8, name: &str) -> Self {
        Self::replayable_under(t, n, name, later(self.committee.label(), harness::seed::fixed(name, 0)))
    }

    fn replayable_under(t: u8, n: u8, name: &str, label: [u8; 32]) -> Self {
        Self::new(t, n, label, |i| fixed(format!("{name}/key/{i}")), |i| fixed(format!("{name}/random/{i}")))
    }

    /// A committee whose every byte follows from the seeds of a run and the name.
    pub fn seeded(t: u8, n: u8, seeds: Seeds, name: &str) -> Self {
        Self::seeded_under(t, n, seeds, name, seeds.get(name, 0, 0))
    }

    /// The same, with a label that lets it take a key from this committee.
    pub fn seeded_later(&self, t: u8, n: u8, seeds: Seeds, name: &str) -> Self {
        Self::seeded_under(t, n, seeds, name, later(self.committee.label(), seeds.get(name, 0, 0)))
    }

    fn seeded_under(t: u8, n: u8, seeds: Seeds, name: &str, label: [u8; 32]) -> Self {
        let from = |purpose: &'static str| move |i| seeded(seeds, format!("{name}/{purpose}"), i);
        Self::new(t, n, label, from("key"), from("random"))
    }

    /// Starts all processes anew on their disks. Approvals and batches end with a process.
    pub fn restart(&mut self, random: impl Fn(u8) -> Source) {
        self.source = random(0);
        self.nodes = (1..)
            .zip(self.seeds.iter().zip(&self.disks))
            .map(|(i, (seed, disk))| Node {
                signer: Signer::new(seed, &self.committee, disk.clone(), random(i), (self.first_count)()),
                run: None,
                common: Arc::default(),
                said: None,
                batch: None,
                report: None,
            })
            .collect();
    }

    fn reports(&mut self) -> Vec<(u8, Report)> {
        (1..).zip(&mut self.nodes).filter_map(|(i, node)| Some((i, node.report.take()?))).collect()
    }

    /// One run of key generation. An honest run ends with KeyRefused about once in 25 times.
    pub fn generate(&mut self, meter: &mut Meter, tap: &mut dyn Tap) -> Result<Vec<(u8, Report)>, Failure> {
        for node in &mut self.nodes {
            node.signer
                .approve_key_generation(&self.committee.hash(), &self.committee.title())
                .expect("no key yet");
        }
        let (session, task) =
            meter.coordinator(|| Session::key_generation(&self.committee)).expect("a committee");
        let open = |_, signer: &mut Signer, bytes: &[u8]| signer.start(&Task::received(bytes.to_vec()));
        carry(
            meter,
            session,
            &mut self.nodes.iter_mut().collect::<Vec<_>>(),
            old,
            task.as_bytes(),
            open,
            tap,
        )?;
        Ok(self.reports())
    }

    /// Runs key generation until it gives a key, and counts refused runs with it.
    pub fn reported(&mut self, meter: &mut Meter) -> Vec<(u8, Report)> {
        meter.begin(Phase::Keygen);
        loop {
            match self.generate(meter, &mut Honest) {
                Ok(reports) => return reports,
                Err(failure) => assert_eq!(failure.error, Error::KeyRefused),
            }
        }
    }

    /// The same, and the key certifies its own report.
    pub fn key(&mut self, meter: &mut Meter) -> GroupKey {
        let reports = self.reported(meter);
        self.certify(&reports, None)
    }

    /// The key of these reports, with a threshold signature on the report as its certificate, off the meter.
    pub fn certify(&mut self, reports: &[(u8, Report)], earlier: Option<&GroupKey>) -> GroupKey {
        let signers: Vec<u8> =
            reports.iter().map(|report| report.0).take(self.committee.threshold().into()).collect();
        self.certify_on(&mut Meter::new(self.nodes.len()), |_| fresh(), reports, earlier, (&signers, None))
    }

    /// The same on this meter, with batches of four attempts side by side among these parties under this packing.
    /// Separate processes on the same disks sign, with these sources. The meter does not see the reports that the
    /// parties send each other, since these do not pass through the coordinator.
    pub fn certify_on(
        &mut self,
        meter: &mut Meter,
        random: impl Fn(u8) -> Source,
        reports: &[(u8, Report)],
        earlier: Option<&GroupKey>,
        (parties, packing): (&[u8], Option<[u8; 2]>),
    ) -> GroupKey {
        let title = self.committee.title();
        let nodes = std::mem::take(&mut self.nodes);
        let source = std::mem::replace(&mut self.source, fresh());
        self.restart(random);
        let ids: Vec<usize> = reports.iter().map(|report| report.0 as usize - 1).collect();
        let own = |i: usize| &reports[ids.iter().position(|&j| j == i).unwrap()].1;
        meter.round(&ids, &mut self.nodes, To::All(&[]), |i, _, _| Ok::<_, ()>(own(i).as_bytes().to_vec()));
        let reported =
            meter.coordinator(|| Reported::agreed(&self.committee, reports)).expect("t equal reports");
        let kept = Kept::new(self.committee.hash(), reported.claimed_hash(), title);
        for vouched in meter.local(&ids, &mut self.nodes, |i, node| node.signer.vouch(own(i), &kept)) {
            vouched.expect("the party holds this key");
        }
        let tap = &mut Honest;
        let certificate = loop {
            let mut batch =
                self.preprocess(meter, &reported, parties, 4, packing, tap).expect("an honest batch");
            if let Some(signature) = self.sign(meter, &mut batch, 4, reported.holding(), tap).unwrap().pop() {
                break signature;
            }
        };
        (self.nodes, self.source) = (nodes, source);
        let committee = &self.committee;
        let keys = meter.deliver(&ids, &mut self.nodes, To::All(certificate.as_bytes()), |_, _, bytes| {
            let certificate = Signature::received(bytes.to_vec());
            match earlier {
                None => GroupKey::trust(committee, reports, &certificate, &title),
                Some(earlier) => GroupKey::reshared(committee, reports, &certificate, earlier, &title),
            }
        });
        harness::meter::all(keys).expect("the certificate verifies").remove(0)
    }

    /// Prepares a batch of attempts among these parties. With packing [k, w], each polynomial holds k values, the
    /// first w parties keep the batch, and the others only help.
    pub fn preprocess(
        &mut self,
        meter: &mut Meter,
        key: &Reported,
        parties: &[u8],
        attempts: u8,
        packing: Option<[u8; 2]>,
        tap: &mut dyn Tap,
    ) -> Result<ReadyBatch, Failure> {
        meter.begin(Phase::Offline);
        let opened = meter.coordinator(|| match packing {
            None => Session::batch(key, parties, attempts, &mut self.source),
            Some(packing) => Session::packed(key, parties, attempts, packing, &mut self.source),
        });
        let (session, task) = opened.map_err(|error| Failure { error, finding: Finding::default() })?;
        let open = |_, signer: &mut Signer, bytes: &[u8]| signer.start(&Task::received(bytes.to_vec()));
        let mut nodes: Vec<_> = self.nodes.iter_mut().collect();
        let batch: ReadyBatch = carry(meter, session, &mut nodes, old, task.as_bytes(), open, tap)?;
        // A large set can lower the count, and attempts that are void count as made.
        if let Some(Asks::Batch { attempts, .. }) = task.asks() {
            self.made = attempts;
        }
        meter.attempts(self.made as u64 - batch.attempts_left() as u64, 0);
        Ok(batch)
    }

    /// Each party approves the message under the key.
    pub fn approve(&mut self, key: &GroupKey, message: &Message) {
        let kept = Kept::new(self.committee.hash(), *key.key_hash(), self.committee.title());
        for node in &mut self.nodes {
            node.signer.approve(key, &kept, message).expect("the party holds this key");
        }
    }

    /// These parties approve the message, as online work on the meter.
    pub fn approve_on(&mut self, meter: &mut Meter, key: &GroupKey, parties: &[u8], message: &Message) {
        let kept = Kept::new(self.committee.hash(), *key.key_hash(), self.committee.title());
        let ids: Vec<usize> = parties.iter().map(|&i| i as usize - 1).collect();
        meter.restart(Phase::Online);
        for approved in meter.local(&ids, &mut self.nodes, |_, node| node.signer.approve(key, &kept, message))
        {
            approved.expect("the party holds this key");
        }
    }

    /// Runs the next attempts of a batch side by side on an approved message, and gives the signatures that pass.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        batch: &mut ReadyBatch,
        attempts: usize,
        message: &dyn Signed,
        tap: &mut dyn Tap,
    ) -> Result<Vec<Signature>, Failure> {
        meter.begin(Phase::Online);
        let opened = meter.coordinator(|| batch.signing::<Vec<Signature>>(attempts, message));
        let (session, opening) = opened.map_err(|error| Failure { error, finding: Finding::default() })?;
        let batches: Vec<_> = self.nodes.iter().map(|node| node.batch).collect();
        let open = |i: usize, signer: &mut Signer, bytes: &[u8]| {
            signer.open_signing(batches[i].ok_or(Error::NoSuchRun)?, &Opening::received(bytes.to_vec()))
        };
        carry(
            meter,
            session,
            &mut self.nodes.iter_mut().collect::<Vec<_>>(),
            old,
            opening.as_bytes(),
            open,
            tap,
        )
    }

    /// Drops the batch that each party holds.
    pub fn drop_batch(&mut self) {
        for node in &mut self.nodes {
            if let Some(batch) = node.batch.take() {
                node.signer.end(batch.run());
            }
        }
    }

    /// Moves the key from these parties to a new committee, on approvals that the meter counts too. On the meter the
    /// new parties follow the old ones.
    pub fn reshare(
        &mut self,
        meter: &mut Meter,
        key: &GroupKey,
        parties: &[u8],
        new: &mut Group,
        tap: &mut dyn Tap,
    ) -> Result<Vec<(u8, Report)>, Failure> {
        let (from, to, n) = (self.committee.hash(), &new.committee, self.nodes.len());
        let word = resharing_word(&to.title(), &from, &to.hash(), key.key_hash());
        let mut nodes: Vec<_> = self.nodes.iter_mut().chain(&mut new.nodes).collect();
        let ids: Vec<_> = parties.iter().map(|&i| i as usize - 1).chain(n..nodes.len()).collect();
        meter.begin(Phase::Reshare);
        meter.local(&ids, &mut nodes, |i, node| match i < n {
            true => _ = node.signer.approve_resharing(key, &from, to, &word, 1),
            false => node.signer.approve_joining(key, &from, to, &word, 1).expect("an approval"),
        });
        let opened = meter.coordinator(|| Session::resharing(key, parties, to));
        let (session, task) = opened.map_err(|error| Failure { error, finding: Finding::default() })?;
        let place = |party| if let Party::New(_) = party { n + old(party) } else { old(party) };
        let open = |i: usize, signer: &mut Signer, bytes: &[u8]| {
            let task = Task::received(bytes.to_vec());
            if i < n { signer.start(&task) } else { signer.join(&task) }
        };
        carry(meter, session, &mut nodes, place, task.as_bytes(), open, tap)?;
        Ok(new.reports())
    }
}

/// Checks a signature with the stock verifiers.
pub fn assert_verifies(key: &GroupKey, context: &[u8], text: &[u8], signature: &Signature) {
    harness::stock::assert_verifies(key.public_key().as_bytes(), context, text, signature.as_bytes());
}
