//! The coordinator of a signing session among a signer set. It holds no secret and is not trusted. It sends one request
//! to all signers in each round, and a signature that it outputs passes the stock verifier.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::group::Group;
use crate::hash;
use crate::pack;
use crate::padded;
use crate::params::ANSWERS;
use crate::params::K;
use crate::params::L;
use crate::params::RESPONSE;
use crate::params::TAU;
use crate::piece;
use crate::sets;
use crate::steer;
use crate::steer::Pick;
use mldsa::Poly;
use mldsa::Set;
use mldsa::ring;

impl Session {
    /// Refuses a group other than the session's.
    fn same(&self, g: &Group) -> Result<(), Abort> {
        if g.gid[..] == self.gid[..] { Ok(()) } else { Err(Abort::Refused) }
    }

    /// Refuses another group, a call out of order, or one that lacks a value for each signer.
    pub(crate) fn expects(&self, g: &Group, stage: u8, values: usize) -> Result<(), Abort> {
        self.same(g)?;
        self.ready(stage, values)
    }

    /// The identifier of the session, once the Reveal request is made.
    pub(crate) fn session(&self) -> Digest {
        hash::session(&self.gid, &self.mu, self.set, &self.digests, &self.sum)
    }
}

/// Whether s is a signer set of the group with this many members.
pub(crate) fn fills(g: &Group, s: Parties, values: usize) -> bool {
    let signers = sets::members(s);
    sets::quorum(g.row.t, g.row.n, s, leader(&signers)) && values == signers.len()
}

/// A session, from the signers' commitments to a signature, on messages without their heads.
pub(crate) struct Session {
    /// The key of the session; each step refuses another group.
    gid: Digest,
    /// The last step taken: 1 committed, 2 reveal, 3 revealed, 4 flagged, 5 responded.
    stage: u8,
    set: Parties,
    signers: Vec<Party>,
    digests: Vec<u8>,
    sum: Vec<u8>,
    mu: Digest,
    seeds: Vec<u8>,
    picks: Vec<Pick>,
    passed: u64,
    tried: u64,
}

/// The first signer whose value has another length, or 0.
fn misfit(signers: &[Party], values: &[Vec<u8>], len: usize) -> Party {
    let mut first = 0;
    for m in 0..values.len() {
        if first == 0 && values[m].len() != len {
            first = signers[m];
        }
    }
    first
}

fn require(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}

/// A signer that sent nothing, as one does whose application does not approve, or one that stopped at a failed check,
/// is named by nobody.
fn silent(values: &[Vec<u8>]) -> Result<(), Abort> {
    let mut found = false;
    for m in 0..values.len() {
        found |= values[m].is_empty();
    }
    if found { Err(Abort::Nobody) } else { Ok(()) }
}

/// The first member of a list, or 0.
fn leader(signers: &[Party]) -> Party {
    if signers.is_empty() { 0 } else { signers[0] }
}

/// Keeps the attempts that these bits accept too.
fn keep(all: &mut [u8], bits: &[u8]) {
    for k in 0..all.len() {
        all[k] &= bits[k];
    }
}

/// For each attempt, whether all signers accept it, and the first signer whose bits do not decode, or 0.
fn common(signers: &[Party], values: &[Vec<u8>], count: usize) -> (Vec<u8>, Party) {
    let (mut all, mut first) = (vec![1; count], 0);
    for m in 0..values.len() {
        match pack::take_bits(&values[m], count) {
            Some(bits) => keep(&mut all, &bits),
            None => first = if first == 0 { signers[m] } else { first },
        }
    }
    (all, first)
}

/// Adds the m-th response of each signer to z, and gives the first signer with a value from q on, or 0.
fn add_responses(signers: &[Party], values: &[Vec<u8>], m: usize, z: &mut [Poly]) -> Party {
    let mut first = 0;
    for j in 0..values.len() {
        let part = pack::take(&values[j][RESPONSE * m..RESPONSE * (m + 1)], 23, z.len());
        if pack::below_q(&part) {
            add_mod_q(&part, z);
        } else if first == 0 {
            first = signers[j];
        }
    }
    first
}

fn add_mod_q(x: &[Poly], z: &mut [Poly]) {
    for l in 0..z.len() {
        ring::add_assign(&mut z[l], &x[l]);
    }
}

/// Takes c times the fraction phi off z.
fn less_fraction(g: &Group, c: &Poly, z: &mut [Poly]) {
    for l in 0..L {
        ring::sub_assign(&mut z[l], &piece::times_challenge(c, &g.fraction[l]));
    }
}

/// Whether the challenge has all its terms. It lacks some, with chance under 2^-256, if the bytes of SampleInBall run
/// out, and the verifier then refuses.
fn whole(c: &Poly) -> bool {
    let mut count = 0;
    for j in 0..256 {
        count += i128::from(c[j] != 0);
    }
    count == TAU
}

/// The signature of a pick on the summed response z, if it fits the format.
fn combine(g: &Group, p: &Pick, z: &[Poly]) -> Option<Vec<u8>> {
    let mut sig = vec![0; Set::MlDsa65.sig_len()];
    if whole(&p.c) && g.key.assemble_for(&p.c, &p.hash, z, &p.w1, &mut sig) { Some(sig) } else { None }
}

impl Session {
    /// A session on the Commit values of the members of the signer set s, in their order.
    pub(crate) fn committed(g: &Group, s: Parties, values: &[Vec<u8>]) -> Result<Session, Abort> {
        let row = &g.row;
        let signers = sets::members(s);
        if !sets::quorum(row.t, row.n, s, leader(&signers)) || values.len() != signers.len() {
            return Err(Abort::Refused);
        }
        let len = row.attempts * row.padded_len();
        silent(values)?;
        require(misfit(&signers, values, 64 + len))?;
        let (mut digests, mut total) = (Vec::new(), vec![[0; 256]; K * row.attempts]);
        for m in 0..values.len() {
            digests.extend_from_slice(&values[m][..64]);
            padded::add(&pack::take(&values[m][64..], row.bits, K * row.attempts), row.bits, &mut total);
        }
        let mut sum = vec![0; len];
        pack::put(&total, row.bits, &mut sum, 0);
        let (seeds, picks, mu) = (Vec::new(), Vec::new(), [0; 64]);
        Ok(Session {
            gid: g.gid,
            stage: 1,
            set: s,
            signers,
            digests,
            sum,
            mu,
            seeds,
            picks,
            passed: 0,
            tried: 0,
        })
    }

    /// The attempts that all signers accepted, once the accept bits are in.
    pub(crate) fn passed(&self) -> u64 {
        self.passed
    }

    /// The attempts whose summed responses were tried against the format, once the responses are in.
    pub(crate) fn tried(&self) -> u64 {
        self.tried
    }

    /// The members of the signer set.
    pub(crate) fn signers(&self) -> &[Party] {
        &self.signers
    }

    /// Refuses a call out of order, or one that lacks a value for each signer.
    fn ready(&self, stage: u8, values: usize) -> Result<(), Abort> {
        if self.stage == stage && values == self.signers.len() { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The Reveal request, for a context of at most 255 bytes. Each signer learns the message from its application.
    pub(crate) fn reveal(&mut self, g: &Group, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        self.same(g)?;
        self.ready(1, self.signers.len())?;
        (self.mu, self.stage) = (g.mu(ctx, msg)?, 2);
        let mut out = self.set.to_le_bytes().to_vec();
        out.extend_from_slice(&self.digests);
        out.extend_from_slice(&self.sum);
        Ok(out)
    }

    /// Takes the seeds, tests each on its digest, and gives the Flag request.
    pub(crate) fn revealed(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.same(g)?;
        self.ready(2, values.len())?;
        silent(values)?;
        require(misfit(&self.signers, values, 48))?;
        let mut seeds = Vec::new();
        for m in 0..values.len() {
            seeds.extend_from_slice(&values[m]);
        }
        require(padded::unopened(g, &self.signers, &self.digests, &seeds))?;
        (self.seeds, self.stage) = (seeds.clone(), 3);
        Ok(seeds)
    }

    /// Takes the accept bits, and gives the Respond request for the first two attempts that have a challenge and
    /// that all signers accept, or None if there is none. It steers these attempts alone.
    pub(crate) fn flagged(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.same(g)?;
        self.ready(3, values.len())?;
        silent(values)?;
        let (all, false_bits) = common(&self.signers, values, g.row.attempts);
        require(false_bits)?;
        let mut request = Vec::new();
        for k in 0..all.len() {
            self.passed += u64::from(all[k]);
            if all[k] == 1 && self.picks.len() < ANSWERS {
                let w = padded::open(g, &self.signers, &self.sum, &self.seeds, k, 1);
                if let Some(p) = steer::steer(&g.steer, g.row.hidden, &self.mu, &w) {
                    self.picks.push(p);
                    request.extend_from_slice(&(k as u16).to_le_bytes());
                }
            }
        }
        self.stage = 4;
        Ok(if request.is_empty() { None } else { Some(request) })
    }

    /// Takes the responses, and gives the signature of the first attempt whose sum fits the format, if one does. The
    /// sum of the responses carries c times the fraction phi of the sum of the pieces, which it takes off.
    pub(crate) fn responded(&mut self, g: &Group, values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        self.same(g)?;
        self.ready(4, values.len())?;
        silent(values)?;
        require(misfit(&self.signers, values, RESPONSE * self.picks.len()))?;
        let (mut found, mut wide, mut tried) = (None, 0, 0);
        for m in 0..self.picks.len() {
            let p = &self.picks[m];
            let mut z = steer::offset(p.offset);
            let first = add_responses(&self.signers, values, m, &mut z);
            wide = if wide == 0 { first } else { wide };
            less_fraction(g, &p.c, &mut z);
            if found.is_none() {
                tried += 1;
                found = combine(g, p, &z);
            }
        }
        require(wide)?;
        (self.tried, self.stage) = (tried, 5);
        Ok(found)
    }
}
