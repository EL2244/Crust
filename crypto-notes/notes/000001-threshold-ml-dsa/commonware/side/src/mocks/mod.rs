//! A stand-in for the root, for tests and benchmarks.
//!
//! It is an ideal functionality: one stock key in a box that all parts share, which signs a message
//! once enough members have approved it. The rounds and bytes of a session are settings, and the
//! members stay the same.

mod launch;

pub use launch::{ceremony, launch};

use crate::signer::{Job, Progress, Root, Said, Seed, Upkeep};
use chain_core::Digest;
use chain_scheme::{Backend, Plain};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

struct Vault {
    secret: <Plain as Backend>::Secret,
    public: Vec<u8>,
    approvals: Mutex<BTreeMap<Vec<u8>, BTreeSet<usize>>>,
}

struct Session {
    message: Vec<u8>,
    chosen: Vec<usize>,
    spare: Vec<usize>,
    replied: BTreeSet<usize>,
    round: u8,
}

/// One member's part of the stand-in.
pub struct IdealRoot {
    vault: Arc<Vault>,
    me: usize,
    n: usize,
    signers: usize,
    rounds: u8,
    bytes: usize,
    session: Option<Session>,
    /// Whether each session starts with a replay.
    pub replays: bool,
}

impl IdealRoot {
    /// The parts of `n` members. A session takes `signers` of them through `rounds` rounds, with
    /// replies of `bytes` bytes.
    pub fn deal(seed: &[u8; 32], n: usize, signers: usize, rounds: u8, bytes: usize) -> Vec<Self> {
        let (secret, public) = Plain::generate(seed);
        let vault = Arc::new(Vault { secret, public: public.to_vec(), approvals: Mutex::default() });
        let part =
            |me| Self { vault: vault.clone(), me, n, signers, rounds, bytes, session: None, replays: false };
        (0..n).map(part).collect()
    }

    fn ask(session: &mut Session) -> Progress {
        session.replied.clear();
        let request = [&[session.round][..], &session.message].concat();
        Progress::Send(session.chosen.iter().map(|i| (*i, request.clone())).collect())
    }
}

impl Root for IdealRoot {
    fn public(&self) -> Vec<u8> {
        self.vault.public.clone()
    }

    fn enter(&mut self, _: bool, _: &Digest, _: &[Digest], _: &Digest) {}

    fn others(&self) -> Vec<Digest> {
        Vec::new()
    }

    fn upkeep(&self) -> Option<Upkeep> {
        None
    }

    fn enrol(&mut self, _: u64, _: &Seed) -> Option<Vec<u8>> {
        None
    }

    fn greeting(&self) -> Vec<u8> {
        Vec::new()
    }

    fn notice(&mut self, _: &Digest, _: &[u8]) -> Option<Said> {
        None
    }

    fn rest(&mut self) {}

    fn opens(&self, request: &[u8]) -> bool {
        request.first() == Some(&0)
    }

    fn holds(&self) -> bool {
        true
    }

    fn start(&mut self, job: &Job, barred: &[usize], _: &Seed) -> Progress {
        let members: Vec<usize> =
            (0..self.n).map(|k| (self.me + k) % self.n).filter(|i| !barred.contains(i)).collect();
        let (Job::Sign(message), Some((chosen, spare))) = (job, members.split_at_checked(self.signers))
        else {
            return Progress::Failed;
        };
        let (message, chosen, spare) = (message.to_vec(), chosen.to_vec(), spare.to_vec());
        let session =
            self.session.insert(Session { message, chosen, spare, replied: BTreeSet::new(), round: 0 });
        if self.replays { Progress::Replay(crate::Work::new(|| ())) } else { Self::ask(session) }
    }

    fn found(&mut self, _: crate::Done, _: &Seed) -> Progress {
        self.session.as_mut().map_or(Progress::Failed, Self::ask)
    }

    fn take(&mut self, from: usize, reply: &[u8], _: &Seed) -> Progress {
        let Some(session) = &mut self.session else {
            return Progress::Failed;
        };
        if session.chosen.contains(&from) && reply.first() == Some(&session.round) {
            session.replied.insert(from);
        }
        if session.replied.len() < self.signers {
            return Progress::Wait;
        }
        session.round += 1;
        if session.round < self.rounds {
            return Self::ask(session);
        }
        let approvals = self.vault.approvals.lock().expect("no holder panics");
        match approvals.get(&session.message) {
            Some(members) if members.len() >= self.signers => {
                Progress::Signed(Plain::sign(&self.vault.secret, &session.message).to_vec())
            }
            _ => Progress::Failed,
        }
    }

    fn late(&mut self, _: &Seed) -> Progress {
        let Some(session) = &mut self.session else {
            return Progress::Failed;
        };
        session.chosen.retain(|i| session.replied.contains(i));
        let missing = self.signers - session.chosen.len();
        if session.spare.len() < missing {
            return Progress::Failed;
        }
        session.chosen.extend(session.spare.drain(..missing));
        session.round = 0;
        Self::ask(session)
    }

    fn serve(&mut self, _: usize, request: &[u8], job: &Job, _: &Seed) -> Option<Vec<u8>> {
        let (round, message) = request.split_first()?;
        if !matches!(job, Job::Sign(approved) if approved == message) {
            return None;
        }
        let mut approvals = self.vault.approvals.lock().expect("no holder panics");
        approvals.entry(message.to_vec()).or_default().insert(self.me);
        let mut reply = vec![0; self.bytes.max(1)];
        reply[0] = *round;
        Some(reply)
    }
}
