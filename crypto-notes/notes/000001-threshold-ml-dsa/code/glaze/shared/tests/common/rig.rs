//! A block step by step, for tests that change a message or the order of steps.
use super::{Run, Source};
use harness::Meter;
use harness::seed::Seeds;
use pingo::Abort;
use pingo::coordinator::Session;
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::key::Key;
use pingo::params;
use pingo::session::Pool;
use pingo::wire::Reader;
use std::sync::{Arc, OnceLock};

pub const CTX: &[u8] = b"a context";
pub const MSG: &[u8] = b"a message";

/// One key for 5 of 7 with three active signers, on a set that is not the first five parties.
pub fn small() -> &'static [Arc<Key>] {
    static KEYS: OnceLock<Vec<Arc<Key>>> = OnceLock::new();
    KEYS.get_or_init(|| {
        super::dealt(&params::row(5, 7, 3).unwrap(), &[0, 2, 3, 5, 6], Seeds::Fixed("small")).1
    })
}

/// A ready pool on the small key, with dealt coins.
pub fn ready(blocks: usize, attempts: usize, source: Source, change: &dyn Fn(usize, &mut Pool)) -> Run {
    let (layout, seeds) = (Layout { blocks, attempts }, Seeds::Fixed("rig"));
    super::pool(&mut Meter::new(7), small(), layout, source, seeds, 0, change).expect("a pool")
}

/// A pool of two blocks of two attempts, each of which passes.
pub fn passing() -> Run {
    ready(2, 2, Source::Middle(0), &|_, _| {})
}

/// The end of a block.
pub struct End {
    /// Whether the sum toward each keeper is its key.
    pub opened: Vec<bool>,
    pub signature: Option<Vec<u8>>,
}

impl End {
    pub fn all(&self) -> bool {
        self.opened.iter().all(|&x| x)
    }
    pub fn none(&self) -> bool {
        self.opened.iter().all(|&x| !x) && self.signature.is_none()
    }
}

impl Run {
    pub fn at(&mut self, place: usize) -> &mut Pool {
        self.pools[self.set[place]].as_mut().unwrap()
    }

    /// Reveal at a place, on an approval for the filed names and set and for its party.
    pub fn reveal(&mut self, place: usize, request: &[u8], ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let approved = super::approval(&self.filed.0, &self.filed.1, self.set[place], ctx, msg);
        self.at(place).reveal_for(request, &approved)
    }

    /// One step at each listed place.
    pub fn each(
        &mut self,
        places: &[usize],
        step: impl Fn(usize, &mut Pool) -> Result<Vec<u8>, Abort>,
    ) -> Result<Vec<Vec<u8>>, Abort> {
        places.iter().map(|&p| step(p, self.at(p))).collect()
    }

    pub fn commits(&mut self, b: usize) -> Vec<Vec<u8>> {
        let (request, seeds, set) = (self.coordinator.commit(b), self.seeds, self.set.clone());
        let step = |p: usize, x: &mut Pool| x.commit(&request, &seeds.get("commit", set[p], b as u64));
        self.each(&self.coordinator.actives(b), step).expect("commit")
    }

    /// Commits, and gives the requests of Reveal by place.
    pub fn before_reveal(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let sent = self.commits(b);
        let block = self.coordinator.committed(b, &sent).unwrap();
        self.coordinator.reveal(block, CTX, MSG).unwrap()
    }

    pub fn reveals(&mut self, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let all: Vec<usize> = (0..self.set.len()).collect();
        all.iter().map(|&p| self.reveal(p, &each[p], CTX, MSG)).collect()
    }

    pub fn before_score(&mut self, b: usize) -> (Session, Vec<u8>) {
        let (mut s, each) = self.before_reveal(b);
        let sent = self.reveals(&each).expect("reveal");
        let request = self.coordinator.revealed(&mut s, &sent).unwrap();
        (s, request)
    }

    pub fn scores(&mut self, b: usize, request: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        let (seeds, set) = (self.seeds, self.set.clone());
        let step = |p: usize, x: &mut Pool| x.score(request, &seeds.get("score", set[p], b as u64));
        self.each(&self.coordinator.actives(b), step)
    }

    /// The first passing attempt from a number on, with the request of Prove.
    pub fn before_prove(&mut self, b: usize, from: usize) -> Option<(Session, usize, Vec<u8>)> {
        let (mut s, request) = self.before_score(b);
        let sent = self.scores(b, &request).expect("score");
        let (k, request) = self.coordinator.scored_from(&mut s, &sent, from).unwrap()?;
        Some((s, k, request))
    }

    pub fn proofs(&mut self, b: usize, request: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        self.each(&self.coordinator.actives(b), |_, x| x.prove(request))
    }

    /// The proofs, and the requests of Answer by place.
    pub fn before_answer(&mut self, b: usize) -> (Session, Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let (mut s, _, request) = self.before_prove(b, 0).expect("an attempt passes");
        let proofs = self.proofs(b, &request).expect("prove");
        let each = self.coordinator.proved(&mut s, &proofs).unwrap();
        (s, proofs, each)
    }

    pub fn answers(&mut self, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let all: Vec<usize> = (0..self.set.len()).collect();
        self.each(&all, |p, x| x.answer(&each[p]))
    }

    /// The sums toward the keepers.
    pub fn sums(&self, replies: &[Vec<u8>]) -> Vec<Fe> {
        let part = |r: &Vec<u8>, m: usize| Reader::new(&r[32 * m..]).field().unwrap();
        (0..self.group.d.row.f + 1).map(|m| replies.iter().fold(Fe::ZERO, |s, r| s + part(r, m))).collect()
    }

    /// The true keys of the keepers of a block under a view.
    pub fn lock_keys(&self, b: usize, view: &[u8; 64]) -> Vec<Fe> {
        let keepers = &self.coordinator.actives(b)[..self.group.d.row.f + 1];
        keepers.iter().map(|&p| self.keys[p].seeds.locks(view, keepers).own.unwrap()).collect()
    }

    /// What the replies to Answer give. A signature must pass the stock verifiers.
    pub fn end(&self, b: usize, s: Session, replies: &[Vec<u8>]) -> End {
        let (sums, keys) = (self.sums(replies), self.lock_keys(b, s.view()));
        let opened = sums.iter().zip(&keys).map(|(x, y)| x == y).collect();
        let signature = self.coordinator.answered(s, replies).unwrap();
        if let Some(sig) = &signature {
            harness::stock::assert_verifies(&self.group.public.pk, CTX, MSG, sig);
        }
        End { opened, signature }
    }

    /// A whole block in which an attempt passes.
    pub fn whole(&mut self, b: usize) -> End {
        let (s, _, each) = self.before_answer(b);
        let replies = self.answers(&each).expect("answer");
        self.end(b, s, &replies)
    }
}
