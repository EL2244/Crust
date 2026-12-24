//! The task by which the coordinator opens a session, and the session's identifier sid.
use moulin_core::dist::{ATTEMPTS, MOST_ATTEMPTS};

use crate::channel::same;
use crate::error::{Abort, check};
use crate::hash::{Digest, digest, encode_owned, hash_owned, spans_most};
use crate::labels;

/// Whether a batch may have this many attempts: a multiple of 4 from 4 to 32, since nonces come in blocks of four.
pub fn batch_size(attempts: usize) -> bool {
    attempts & (ATTEMPTS - 1) == 0 && ATTEMPTS <= attempts && attempts <= MOST_ATTEMPTS
}

/// The kind of a session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Key generation.
    KeyGen,
    /// A batch of preprocessing.
    Batch,
    /// A resharing.
    Reshare,
}

/// What the coordinator asks of the parties.
#[derive(Clone, Debug)]
pub struct Task {
    /// The name of the design, which keeps the sessions of two designs apart.
    pub design: [u8; 8],
    /// The kind of session.
    pub kind: Kind,
    /// The number of attempts of a batch, and 0 in other sessions.
    pub attempts: u8,
    /// The hash of the committee that holds, or will hold, the key.
    pub committee: Digest,
    /// The rising indices of the parties that compute.
    pub signers: Vec<u8>,
    /// The name of the stored shares, in a batch or a resharing.
    pub name: Option<Digest>,
    /// The hashes of the new committee and of the key, in a resharing.
    pub resharing: Option<[Digest; 2]>,
}

impl Task {
    /// The parts that sid and the nonces hash.
    pub fn parts(&self) -> Vec<Vec<u8>> {
        let kind = match self.kind {
            Kind::KeyGen => 1,
            Kind::Batch => 2,
            Kind::Reshare => 3,
        };
        let mut parts = vec![self.design.to_vec(), vec![kind], vec![self.attempts]];
        parts.push(self.committee.to_vec());
        parts.push(widened(&self.signers));
        match &self.name {
            Some(name) => parts.push(name.to_vec()),
            None => parts.push(Vec::new()),
        }
        if let Some(hashes) = &self.resharing {
            parts.push(hashes[0].to_vec());
            parts.push(hashes[1].to_vec());
        }
        parts
    }

    /// The bytes that the coordinator sends.
    pub fn write(&self) -> Vec<u8> {
        encode_owned(&self.parts()).to_vec()
    }

    /// The task of these bytes, if they name this design, have its form and list rising indices.
    pub fn read(design: [u8; 8], bytes: &[u8]) -> Option<Self> {
        let spans = spans_most(bytes, 8)?;
        if spans.len() < 6 || !same(spans[0].of(bytes), &design) {
            return None;
        }
        if spans[1].of(bytes).len() != 1 || spans[2].of(bytes).len() != 1 {
            return None;
        }
        let (kind, attempts, name) = (spans[1].of(bytes)[0], spans[2].of(bytes)[0], spans[5].of(bytes));
        let (committee, signers) = (digest(spans[3].of(bytes))?, rising(&narrowed(spans[4].of(bytes))?)?);
        if kind == 1 && spans.len() == 6 && name.is_empty() {
            Some(Self {
                design,
                kind: Kind::KeyGen,
                attempts,
                committee,
                signers,
                name: None,
                resharing: None,
            })
        } else if kind == 2 && spans.len() == 6 {
            let name = Some(digest(name)?);
            Some(Self { design, kind: Kind::Batch, attempts, committee, signers, name, resharing: None })
        } else if kind == 3 && spans.len() == 8 {
            let name = Some(digest(name)?);
            let resharing = Some([digest(spans[6].of(bytes))?, digest(spans[7].of(bytes))?]);
            Some(Self { design, kind: Kind::Reshare, attempts, committee, signers, name, resharing })
        } else {
            None
        }
    }

    /// C1: the same, as a party's first check.
    pub fn admit(design: [u8; 8], bytes: &[u8]) -> Result<Self, Abort> {
        match Self::read(design, bytes) {
            Some(task) => Ok(task),
            None => Err(Abort::Task),
        }
    }

    /// C1: the bytes are those of this task.
    pub fn is(&self, bytes: &[u8]) -> Result<(), Abort> {
        check(Abort::Task, same(&self.write(), bytes))
    }

    /// C1: the place among the signers of the party with this index.
    pub fn place(&self, index: u8) -> Result<usize, Abort> {
        let mut found = self.signers.len();
        for place in 0..self.signers.len() {
            if self.signers[place] == index {
                found = place;
            }
        }
        check(Abort::Task, found < self.signers.len())?;
        Ok(found)
    }

    /// The hash of the task, which the pair keys of a resharing take as their context.
    pub fn hash(&self) -> Digest {
        hash_owned(labels::TASK, &self.parts())
    }

    /// sid, from the listed nonces of 64 bytes each.
    pub fn sid(&self, nonces: &[u8]) -> Digest {
        let mut parts = self.parts();
        for i in 0..nonces.len() / 64 {
            parts.push(nonces[64 * i..64 * (i + 1)].to_vec());
        }
        hash_owned(labels::SID, &parts)
    }
}

/// S as a task writes it: one byte for the count, and two for each index.
fn widened(signers: &[u8]) -> Vec<u8> {
    let mut out = vec![signers.len() as u8];
    for i in 0..signers.len() {
        out.push(signers[i]);
        out.push(0);
    }
    out
}

/// The same as a counted list, if each index fits one byte.
fn narrowed(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.len() % 2 != 1 {
        return None;
    }
    let (mut out, mut high) = (vec![bytes[0]], 0);
    for i in 0..bytes.len() / 2 {
        out.push(bytes[2 * i + 1]);
        high |= bytes[2 * i + 2];
    }
    if high == 0 { Some(out) } else { None }
}

/// A counted list: one byte for the count, and one for each number.
pub fn counted(numbers: &[u8]) -> Vec<u8> {
    let mut out = vec![numbers.len() as u8];
    out.extend_from_slice(numbers);
    out
}

/// The numbers of a counted list, if they rise.
pub fn rising(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.is_empty() || bytes[0] as usize != bytes.len() - 1 {
        return None;
    }
    let mut rises = true;
    for i in 2..bytes.len() {
        rises &= bytes[i - 1] < bytes[i];
    }
    if rises { Some(bytes[1..].to_vec()) } else { None }
}

#[cfg(test)]
mod tests;
