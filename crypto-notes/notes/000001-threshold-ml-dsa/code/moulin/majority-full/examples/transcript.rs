//! transcript PLAY FILE writes each value of one session on fixed tapes, so that
//! lean/ties/test/moulin-majority-full-vectors.sh can run the same session and compare. The plays are three, packed, reshare and kem.
//!
//! A record is a kind, a run, a round (two bytes), a party (0 for the coordinator, 128 + i for a new party), a length
//! (four bytes, low byte first) and so many bytes. The kinds are the constants below.
#[path = "../tests/support/plays.rs"]
#[allow(dead_code)]
mod plays;
#[path = "../tests/support/mod.rs"]
mod support;

use std::time::Instant;

use ml_kem::kem::KeyExport;
use ml_kem::{Decapsulate, DecapsulationKey1024, EncapsulationKey1024, Seed};
use moulin_majority_full::signer::*;
use plays::tape;
use support::{Group, Node, assert_verifies, later};

const NAME: u8 = 1;
const COMMITTEE: u8 = 2;
const HOST: u8 = 3;
const OPENING: u8 = 4;
const SENT: u8 = 5;
const COMMON: u8 = 6;
const PRIVATE: u8 = 7;
const SHARE: u8 = 8;
const REPORT: u8 = 9;
const HOLDING: u8 = 10;
const SIGNATURE: u8 = 11;
const KEY_FILE: u8 = 12;
const PUBLIC: u8 = 13;
const APPROVED: u8 = 14;
const TAPE: u8 = 15;
const MICROSECONDS: u8 = 16;
const KEM: u8 = 17;

#[derive(Default)]
struct Out {
    bytes: Vec<u8>,
    run: u8,
    /// One line for each run: its name, rounds, bytes and times.
    lines: Vec<String>,
}

impl Out {
    fn put(&mut self, kind: u8, round: usize, party: u8, bytes: &[u8]) {
        self.bytes.extend([kind, self.run]);
        self.bytes.extend((round as u16).to_le_bytes());
        self.bytes.push(party);
        self.bytes.extend((bytes.len() as u32).to_le_bytes());
        self.bytes.extend(bytes);
    }

    fn begin(&mut self, name: &str) {
        self.run += 1;
        self.put(NAME, 0, 0, name.as_bytes());
        self.lines.push(name.into());
    }
}

fn number(party: Party) -> u8 {
    match party {
        Party::Old(i) => i,
        Party::New(i) => 128 + i,
    }
}

/// Carries an honest run as carry of tests/support does, and times each call. Round 0 holds the times of the starts,
/// and round r those of the steps on the replies to round r. It gives None if a call gives an error.
fn carry<O: Outcome>(
    out: &mut Out,
    mut session: Session<O>,
    nodes: &mut [&mut Node],
    olds: usize,
    first: &[u8],
    open: impl Fn(Party, &mut Node, &[u8]) -> Result<(Run, Vec<u8>), Error>,
) -> Option<O> {
    let place = |party| match party {
        Party::Old(i) => i as usize - 1,
        Party::New(i) => olds + i as usize - 1,
    };
    let (mut times, mut sent, mut replied) = (std::collections::BTreeMap::<u8, u64>::new(), 0, 0);
    let mut timed = |out: &mut Out, round: usize, party: u8, start: Instant| {
        let took = start.elapsed().as_micros() as u64;
        *times.entry(party).or_default() += took;
        out.put(MICROSECONDS, round, party, &took.to_le_bytes());
    };
    out.put(OPENING, 0, 0, first);
    let mut messages = Vec::new();
    for party in session.places().to_vec() {
        let start = Instant::now();
        let (run, message) = open(party, nodes[place(party)], first).ok()?;
        timed(out, 0, number(party), start);
        nodes[place(party)].run = Some(run);
        messages.push((party, message));
    }
    for round in 1.. {
        let mut replies = Vec::new();
        for (party, message) in &messages {
            out.put(SENT, round, number(*party), message);
            sent += message.len();
        }
        let start = Instant::now();
        for (party, message) in messages.drain(..) {
            replies.extend(session.take_at(party, &message).ok()?.unwrap_or_default());
        }
        let outcome = session.advance().ok()?;
        timed(out, round, 0, start);
        for (party, reply) in &replies {
            out.put(COMMON, round, number(*party), &reply.common);
            out.put(PRIVATE, round, number(*party), &reply.private);
            assert_eq!(reply.round, round);
            replied += reply.common.len() + reply.private.len();
        }
        for (party, reply) in replies {
            let node = &mut nodes[place(party)];
            let start = Instant::now();
            let next = node.signer.step(node.run?, reply).ok()?;
            timed(out, round, number(party), start);
            match next {
                Next::Send(message) | Next::Last(message) | Next::Reshared(message) => {
                    messages.push((party, message))
                }
                Next::Complaint(_) => return None,
                Next::Report(report) => node.report = Some(report),
                Next::Ready(batch) => node.batch = Some(batch),
                Next::Missed => {}
            }
        }
        if let Some(outcome) = outcome {
            let line = out.lines.last_mut().unwrap();
            *line +=
                &format!(": {round} rounds, {sent} bytes sent, {replied} replied, microseconds {times:?}");
            return Some(outcome);
        }
    }
    unreachable!()
}

/// A committee on the tapes under a prefix. If it takes a key from an old one, its parties count from 129 in the records.
fn committee(out: &mut Out, t: u8, n: u8, prefix: &str, old: Option<&Group>) -> Group {
    let mut label = [0; 32];
    tape(0, &format!("{prefix}label"))(&mut label);
    let (first, label) = old.map_or((0, label), |old| (128, later(old.committee.label(), label)));
    let random = |i: u8| match i {
        0 => format!("{prefix}random coordinator"),
        _ => format!("{prefix}random {i}"),
    };
    let group = Group::new(t, n, label, |i| tape(0, &format!("{prefix}host {i}")), |i| tape(0, &random(i)));
    out.put(COMMITTEE, 0, first, group.committee.as_bytes());
    for i in 0..=n {
        out.put(TAPE, 0, first + i, random(i).as_bytes());
    }
    for i in 1..=n {
        let mut seed = [0; 128];
        tape(0, &format!("{prefix}host {i}"))(&mut seed);
        out.put(HOST, 0, first + i, &seed);
    }
    group
}

fn start(_: Party, node: &mut Node, bytes: &[u8]) -> Result<(Run, Vec<u8>), Error> {
    node.signer.start(&Task::received(bytes.to_vec()))
}

/// The reports and stored shares after a keying run.
fn stored(out: &mut Out, group: &mut Group, first: u8) -> Option<Vec<(u8, Report)>> {
    let mut reports = Vec::new();
    for (i, node) in (1..).zip(&mut group.nodes) {
        let report = node.report.take()?;
        out.put(REPORT, 0, first + i, report.as_bytes());
        reports.push((i, report));
    }
    for (i, disk) in (1..).zip(&group.disks) {
        out.put(SHARE, 0, first + i, &disk.read(&group.committee.hash())?);
    }
    Some(reports)
}

fn generate(out: &mut Out, group: &mut Group) -> Option<Vec<(u8, Report)>> {
    out.begin("key");
    for node in &mut group.nodes {
        node.signer.approve_key_generation(&group.committee.hash(), &group.committee.title()).ok()?;
    }
    let (session, task) = Session::key_generation(&group.committee).ok()?;
    carry(out, session, &mut group.nodes.iter_mut().collect::<Vec<_>>(), 0, task.as_bytes(), start)?;
    stored(out, group, 0)
}

fn sign(out: &mut Out, group: &mut Group, batch: &mut ReadyBatch, message: &dyn Signed) -> Option<Signature> {
    let (session, opening) = batch.signing::<Vec<Signature>>(2, message).ok()?;
    let open = |_, node: &mut Node, bytes: &[u8]| {
        node.signer.open_signing(node.batch.ok_or(Error::NoSuchRun)?, &Opening::received(bytes.to_vec()))
    };
    let mut nodes: Vec<_> = group.nodes.iter_mut().collect();
    let signatures = carry(out, session, &mut nodes, 0, opening.as_bytes(), open)?;
    for signature in &signatures {
        out.put(SIGNATURE, 0, 0, signature.as_bytes());
    }
    signatures.into_iter().next()
}

/// Each party vouches, a batch of four attempts is made, two attempts sign the holding, and two sign a message that
/// each party approves. In these runs the parties of the group count from 1.
fn certify_and_sign(
    out: &mut Out,
    group: &mut Group,
    reports: &[(u8, Report)],
    packing: Option<[u8; 2]>,
    earlier: Option<&GroupKey>,
) -> Option<GroupKey> {
    let title = group.committee.title();
    let reported = Reported::agreed(&group.committee, reports).ok()?;
    let kept = Kept::new(group.committee.hash(), reported.claimed_hash(), title);
    out.begin("batch");
    for (i, report) in reports {
        group.nodes[*i as usize - 1].signer.vouch(report, &kept).ok()?;
    }
    let parties: Vec<u8> = (1..=group.committee.parties()).collect();
    let (session, task) = match packing {
        None => Session::batch(&reported, &parties, 4, &mut group.source),
        Some(packing) => Session::packed(&reported, &parties, 4, packing, &mut group.source),
    }
    .ok()?;
    let mut batch =
        carry(out, session, &mut group.nodes.iter_mut().collect::<Vec<_>>(), 0, task.as_bytes(), start)?;
    (batch.attempts_left() == 4).then_some(())?;
    out.begin("sign holding");
    out.put(HOLDING, 0, 0, reported.holding().as_bytes());
    let certificate = sign(out, group, &mut batch, reported.holding())?;
    let key = match earlier {
        None => GroupKey::trust(&group.committee, reports, &certificate, &title),
        Some(earlier) => GroupKey::reshared(&group.committee, reports, &certificate, earlier, &title),
    }
    .ok()?;
    out.put(KEY_FILE, 0, 0, &key.to_stored());
    out.put(PUBLIC, 0, 0, key.public_key().as_bytes());
    out.begin("sign message");
    let (context, text) = (b"replay", b"one whole run");
    out.put(APPROVED, 0, 0, context);
    out.put(APPROVED, 1, 0, text);
    let message = Message::new(context, text).ok()?;
    group.approve(&key, &message);
    let signature = sign(out, group, &mut batch, &message)?;
    assert_verifies(&key, context, text, &signature);
    Some(key)
}

fn play(name: &str, prefix: &str) -> Option<Out> {
    let out = &mut Out::default();
    let (n, packing) = if name == "packed" { (5, Some([2, 3])) } else { (3, None) };
    let mut group = committee(out, 3, n, prefix, None);
    let reports = generate(out, &mut group)?;
    let key = certify_and_sign(out, &mut group, &reports, packing, None)?;
    if name == "reshare" {
        out.begin("reshare");
        let mut new = committee(out, 3, 3, &format!("{prefix}new "), Some(&group));
        let (from, to) = (group.committee.hash(), new.committee.clone());
        let word = resharing_word(&to.title(), &from, &to.hash(), key.key_hash());
        for node in &mut group.nodes {
            node.signer.approve_resharing(&key, &from, &to, &word, 1).ok()?;
        }
        for node in &mut new.nodes {
            node.signer.approve_joining(&key, &from, &to, &word, 1).ok()?;
        }
        let (session, task) = Session::resharing(&key, &[1, 2, 3], &to).ok()?;
        let open = |party, node: &mut Node, bytes: &[u8]| match party {
            Party::Old(_) => node.signer.start(&Task::received(bytes.to_vec())),
            Party::New(_) => node.signer.join(&Task::received(bytes.to_vec())),
        };
        let mut nodes: Vec<_> = group.nodes.iter_mut().chain(&mut new.nodes).collect();
        carry(out, session, &mut nodes, 3, task.as_bytes(), open)?;
        let reports = stored(out, &mut new, 128)?;
        certify_and_sign(out, &mut new, &reports, None, Some(&key))?;
    }
    Some(std::mem::take(out))
}

/// Cases of ML-KEM-1024, by the round field. 0: seed and key. 1: key, coins, ciphertext and secret. 2: seed,
/// ciphertext and secret. 3: bytes, and whether they pass as a key.
fn kem() -> Out {
    let mut out = Out::default();
    let mut source = tape(0, "kem");
    for case in 0..8 {
        let (mut seed, mut coins) = ([0; 64], [0; 32]);
        source(&mut seed);
        source(&mut coins);
        let secret = DecapsulationKey1024::from_seed(Seed::from(seed));
        let key = secret.encapsulation_key().to_bytes().to_vec();
        out.put(KEM, 0, case, &[&seed[..], &key].concat());
        let (sent, shared) = secret.encapsulation_key().encapsulate_deterministic(&coins.into());
        out.put(KEM, 1, case, &[&key[..], &coins, &sent, &shared].concat());
        let mut sent = sent.to_vec();
        for changed in [false, true] {
            sent[97 * case as usize] ^= changed as u8;
            let got = secret.decapsulate(sent[..].try_into().unwrap());
            out.put(KEM, 2, case, &[&seed[..], &sent, &got].concat());
        }
        for change in 0..4 {
            let mut key = key.clone();
            match change {
                1 => key[1540] ^= 0xff,
                2 => key[3 * 61 * case as usize + 2] = 0xd0 + case / 4,
                3 => key[3 * case as usize..][..2].copy_from_slice(&[case % 3, 0x0d]),
                _ => {}
            }
            let valid = key[..].try_into().ok().and_then(|key| EncapsulationKey1024::new(key).ok()).is_some();
            out.put(KEM, 3, case, &[&key[..], &[valid as u8]].concat());
        }
    }
    out
}

fn main() {
    let arguments: Vec<String> = std::env::args().collect();
    let [_, name, file] = &arguments[..] else { panic!("transcript PLAY FILE") };
    let out = match name.as_str() {
        "kem" => kem(),
        "three" | "packed" | "reshare" => {
            (0..).find_map(|k| play(name, &format!("{name} {k} "))).expect("some tape gives both signatures")
        }
        _ => panic!("the plays are three, packed, reshare and kem"),
    };
    out.lines.iter().for_each(|line| println!("{line}"));
    std::fs::write(file, &out.bytes).expect("the file can be written");
}
