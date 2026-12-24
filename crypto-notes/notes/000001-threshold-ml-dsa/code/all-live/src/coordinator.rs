//! The coordinator of a signing session. It holds no secret and is not trusted. It sends one request to all parties
//! in each round, and a signature that it outputs passes the stock verifier.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::group::Group;
use crate::pack;
use crate::padded;
use crate::params::ANSWERS;
use crate::params::K;
use crate::params::RESPONSE;
use crate::steer;
use crate::steer::Pick;
use mldsa::Poly;
use mldsa::Set;
use mldsa::ring;

/// A session, from the parties' commitments to a signature.
pub struct Session {
    /// The group under which the session began; every later call must name it.
    gid: Digest,
    /// The last step taken: 1 committed, 2 reveal, 3 revealed, 4 flagged, 5 responded.
    stage: u8,
    pub(crate) digests: Vec<u8>,
    pub(crate) sum: Vec<u8>,
    pub(crate) mu: Digest,
    seeds: Vec<u8>,
    picks: Vec<Pick>,
    passed: u64,
}

/// The first party whose value has another length, or 0.
fn misfit(values: &[Vec<u8>], len: usize) -> Party {
    let mut first = 0;
    for j in 0..values.len() {
        if first == 0 && values[j].len() != len {
            first = j as Party + 1;
        }
    }
    first
}

fn require(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}

/// For each attempt, whether all parties accept it, and the first party whose bits do not decode, or 0.
fn common(values: &[Vec<u8>], count: usize) -> (Vec<u8>, Party) {
    let (mut all, mut first) = (vec![1; count], 0);
    for j in 0..values.len() {
        match pack::take_bits(&values[j], count) {
            Some(bits) => keep(&bits, &mut all),
            None => first = if first == 0 { j as Party + 1 } else { first },
        }
    }
    (all, first)
}

fn keep(bits: &[u8], all: &mut [u8]) {
    for k in 0..all.len() {
        all[k] &= bits[k];
    }
}

/// Adds the m-th response of each party to z, and gives the first party with a value from q on, or 0.
fn add_responses(values: &[Vec<u8>], m: usize, z: &mut [Poly]) -> Party {
    let mut first = 0;
    for j in 0..values.len() {
        let part = pack::take(&values[j][RESPONSE * m..RESPONSE * (m + 1)], 23, z.len());
        if pack::below_q(&part) {
            add_mod_q(&part, z);
        } else if first == 0 {
            first = j as Party + 1;
        }
    }
    first
}

fn add_mod_q(x: &[Poly], z: &mut [Poly]) {
    for l in 0..z.len() {
        ring::add_assign(&mut z[l], &x[l]);
    }
}

impl Session {
    /// A session on the Commit values of all parties, in order.
    pub fn committed(g: &Group, values: &[Vec<u8>]) -> Result<Session, Abort> {
        let row = &g.row;
        if values.len() != row.parties() {
            return Err(Abort::Refused);
        }
        let len = row.attempts * row.padded_len();
        require(misfit(values, 64 + len))?;
        let (mut digests, mut total) = (Vec::new(), vec![[0; 256]; K * row.attempts]);
        for j in 0..values.len() {
            digests.extend_from_slice(&values[j][..64]);
            padded::add(&pack::take(&values[j][64..], row.bits, K * row.attempts), row.bits, &mut total);
        }
        let mut sum = vec![0; len];
        pack::put(&total, row.bits, &mut sum, 0);
        Ok(Session {
            gid: g.gid,
            stage: 1,
            digests,
            sum,
            mu: [0; 64],
            seeds: Vec::new(),
            picks: Vec::new(),
            passed: 0,
        })
    }

    /// The attempts that all parties accepted, once the accept bits are in.
    pub fn passed(&self) -> u64 {
        self.passed
    }

    /// Refuses a call out of order, under another group, or one that lacks a value for each party.
    pub(crate) fn ready(&self, g: &Group, stage: u8, values: usize) -> Result<(), Abort> {
        if self.stage == stage && self.gid[..] == g.gid[..] && values == g.row.parties() {
            Ok(())
        } else {
            Err(Abort::Refused)
        }
    }

    /// The Reveal request, for a context of at most 255 bytes. Each party learns the message from its application.
    pub fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.ready(g, 1, g.row.parties())?;
        (self.mu, self.stage) = (g.mu(ctx, msg)?, 2);
        let mut out = self.digests.clone();
        out.extend_from_slice(&self.sum);
        Ok(out)
    }

    /// Takes the seeds, tests each on its digest, and gives the Flag request.
    pub fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.ready(g, 2, values.len())?;
        require(misfit(values, 48))?;
        let mut seeds = Vec::new();
        for j in 0..values.len() {
            seeds.extend_from_slice(&values[j]);
        }
        require(padded::unopened(g, &self.digests, &seeds))?;
        (self.seeds, self.stage) = (seeds.clone(), 3);
        Ok(seeds)
    }

    /// Takes the accept bits, and gives the Respond request for the first two attempts that have a challenge and
    /// that all parties accept, or None if there is none. It steers these attempts alone.
    pub fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.ready(g, 3, values.len())?;
        let (all, false_bits) = common(values, g.row.attempts);
        require(false_bits)?;
        let mut request = Vec::new();
        for k in 0..all.len() {
            self.passed += u64::from(all[k]);
            if all[k] == 1 && self.picks.len() < ANSWERS {
                let w = padded::open(g, &self.sum, &self.seeds, k, 1);
                if let Some(p) = steer::steer(&g.steer, g.row.hidden, &self.mu, &w) {
                    self.picks.push(p);
                    request.extend_from_slice(&(k as u16).to_le_bytes());
                }
            }
        }
        self.stage = 4;
        Ok(if request.is_empty() { None } else { Some(request) })
    }

    /// Takes the responses, and gives the signature of the first attempt whose sum fits the format, if one does.
    pub fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.ready(g, 4, values.len())?;
        require(misfit(values, RESPONSE * self.picks.len()))?;
        let (mut found, mut wide) = (None, 0);
        for m in 0..self.picks.len() {
            let p = &self.picks[m];
            let mut z = steer::offset(p.offset);
            let first = add_responses(values, m, &mut z);
            wide = if wide == 0 { first } else { wide };
            let mut sig = vec![0; Set::MlDsa65.sig_len()];
            if found.is_none() && g.key.assemble_for(&p.c, &p.hash, &z, &p.w1, &mut sig) {
                found = Some(sig);
            }
        }
        require(wide)?;
        self.stage = 5;
        Ok(found)
    }
}
