//! The task that opens a run, and the run identifier rid that hashes it with the nonces of round 1, as in
//! section 2 of specs/moulin-majority.md.
use crate::dist;
use crate::hash::{Digest, Span, digest, encode_owned, hash_owned, spans_most};

/// The tag of the encoding, which tasks, stored shares and reports carry.
pub const VERSION: &[u8] = b"moulin-m-1";

/// Whether a batch may have this many attempts: a multiple of 4 from 4 to 32, since attempts come in blocks
/// of four.
pub fn batch_attempts(attempts: usize) -> bool {
    attempts % dist::ATTEMPTS == 0 && dist::ATTEMPTS <= attempts && attempts <= dist::MOST_ATTEMPTS
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    KeyGeneration = 1,
    Batch = 2,
    Resharing = 3,
    /// A packed batch, as in the packed form.
    Packed = 4,
}

#[derive(Clone, Debug)]
pub struct Task {
    pub kind: Kind,
    /// K, the number of attempts.
    pub attempts: u8,
    /// The hash of the committee.
    pub committee: Digest,
    /// The parties of S, in rising order.
    pub parties: Vec<u8>,
    /// The name of the stored share, in a batch or a resharing.
    pub key_share: Option<Digest>,
    /// The hash of the new committee, in a resharing.
    pub new: Option<Digest>,
    /// The hash of the key, in a batch or a resharing.
    pub key: Option<Digest>,
    /// The packing factor, the number of slots of a packed batch, and 1 in other kinds.
    pub k: u8,
    /// The number of signers of a packed batch, and the size of S in other kinds.
    pub w: u8,
}

impl Kind {
    fn number(self) -> u8 {
        match self {
            Self::KeyGeneration => 1,
            Self::Batch => 2,
            Self::Resharing => 3,
            Self::Packed => 4,
        }
    }

    /// Whether the run is a plain or a packed batch. Both handle End, complaints and the replay.
    pub fn is_batch(self) -> bool {
        matches!(self, Self::Batch | Self::Packed)
    }
}

/// The byte of a part that holds exactly one byte.
fn byte(part: &[u8]) -> Option<u8> {
    if part.len() == 1 { Some(part[0]) } else { None }
}

/// The count of parties and then each party in two bytes, low byte first, as a resharing writes them.
fn widened(parties: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * parties.len() + 1);
    out.push(parties.len() as u8);
    for i in 0..parties.len() {
        out.push(parties[i]);
        out.push(0);
    }
    out
}

/// Undoes `widened`: the count and then each party in one byte, if every party came with a second byte of 0.
fn narrowed(wide: &[u8]) -> Option<Vec<u8>> {
    if wide.len() % 2 == 0 {
        return None;
    }
    let mut out = Vec::with_capacity(wide.len() / 2 + 1);
    out.push(wide[0]);
    for i in 0..wide.len() / 2 {
        if wide[2 * i + 2] != 0 {
            return None;
        }
        out.push(wide[2 * i + 1]);
    }
    Some(out)
}

/// The bytes of a hash, or an empty part if there is none.
fn or_empty(hash: &Option<Digest>) -> Vec<u8> {
    match hash {
        Some(hash) => hash.to_vec(),
        None => Vec::new(),
    }
}

/// Appends a hash as a part, if there is one.
fn push_if(parts: &mut Vec<Vec<u8>>, hash: &Option<Digest>) {
    if let Some(hash) = hash {
        parts.push(hash.to_vec());
    }
}

impl Task {
    fn parties_part(&self) -> Vec<u8> {
        match self.kind {
            Kind::Resharing => widened(&self.parties),
            _ => counted(&self.parties),
        }
    }

    fn parts(&self) -> Vec<Vec<u8>> {
        let mut parts = Vec::new();
        parts.push(VERSION.to_vec());
        parts.push([self.kind.number()].to_vec());
        parts.push([self.attempts].to_vec());
        parts.push(self.committee.to_vec());
        parts.push(self.parties_part());
        parts.push(or_empty(&self.key_share));
        push_if(&mut parts, &self.new);
        if let Kind::Packed = self.kind {
            parts.push([self.k, self.w].to_vec());
        }
        push_if(&mut parts, &self.key);
        parts
    }

    pub fn write(&self) -> Vec<u8> {
        encode_owned(&self.parts()).to_vec()
    }

    /// The task of these bytes, if they have the encoded form of a task, carry `VERSION` and list the parties
    /// in rising order.
    pub fn read(bytes: &[u8]) -> Option<Self> {
        let parts = spans_most(bytes, 8)?;
        if parts.len() < 6 || parts[0].of(bytes) != VERSION {
            return None;
        }
        let (number, attempts) = (byte(parts[1].of(bytes))?, byte(parts[2].of(bytes))?);
        let committee = digest(parts[3].of(bytes))?;
        match number {
            1 => Self::key_generation(attempts, committee, bytes, &parts),
            2 => Self::batch(attempts, committee, bytes, &parts),
            3 => Self::resharing(attempts, committee, bytes, &parts),
            4 => Self::packed(attempts, committee, bytes, &parts),
            _ => None,
        }
    }

    /// Reads the rest of a key generation task, which has no stored share.
    fn key_generation(attempts: u8, committee: Digest, bytes: &[u8], parts: &[Span]) -> Option<Self> {
        if parts.len() != 6 || !parts[5].of(bytes).is_empty() {
            return None;
        }
        let parties = rising(parts[4].of(bytes))?;
        let w = parties.len() as u8;
        Some(Self {
            kind: Kind::KeyGeneration,
            attempts,
            committee,
            parties,
            key_share: None,
            new: None,
            key: None,
            k: 1,
            w,
        })
    }

    /// Reads the rest of a plain batch task: the parties, the name of the stored share and the key's hash.
    fn batch(attempts: u8, committee: Digest, bytes: &[u8], parts: &[Span]) -> Option<Self> {
        if parts.len() != 7 {
            return None;
        }
        let parties = rising(parts[4].of(bytes))?;
        let (key_share, key) = (Some(digest(parts[5].of(bytes))?), Some(digest(parts[6].of(bytes))?));
        let w = parties.len() as u8;
        Some(Self { kind: Kind::Batch, attempts, committee, parties, key_share, new: None, key, k: 1, w })
    }

    /// Reads the rest of a packed batch task, whose part of two bytes before the key's hash holds `k` and
    /// `w`.
    fn packed(attempts: u8, committee: Digest, bytes: &[u8], parts: &[Span]) -> Option<Self> {
        let part = parts.get(6)?.of(bytes);
        if parts.len() != 8 || part.len() != 2 {
            return None;
        }
        let parties = rising(parts[4].of(bytes))?;
        let (key_share, key) = (Some(digest(parts[5].of(bytes))?), Some(digest(parts[7].of(bytes))?));
        Some(Self {
            kind: Kind::Packed,
            attempts,
            committee,
            parties,
            key_share,
            new: None,
            key,
            k: part[0],
            w: part[1],
        })
    }

    /// Reads the rest of a resharing task, whose parties come in two bytes each and whose new committee's
    /// hash precedes the key's hash.
    fn resharing(attempts: u8, committee: Digest, bytes: &[u8], parts: &[Span]) -> Option<Self> {
        if parts.len() != 8 {
            return None;
        }
        let (parties, key_share) =
            (rising(&narrowed(parts[4].of(bytes))?)?, Some(digest(parts[5].of(bytes))?));
        let (new, key) = (Some(digest(parts[6].of(bytes))?), Some(digest(parts[7].of(bytes))?));
        let w = parties.len() as u8;
        Some(Self { kind: Kind::Resharing, attempts, committee, parties, key_share, new, key, k: 1, w })
    }

    /// Whether the task names the key of this hash.
    pub fn names(&self, key: &Digest) -> bool {
        match &self.key {
            Some(named) => named == key,
            None => false,
        }
    }

    /// The hash of the task, which the context of the pairwise keys takes in a resharing.
    pub fn hash(&self) -> Digest {
        hash_owned("task", &self.parts())
    }

    /// The run identifier rid: a hash of the task's parts and the listed nonces, cut into parts of 64 bytes.
    pub fn rid(&self, nonces: &[u8]) -> Digest {
        let (mut parts, mut place) = (self.parts(), 0);
        while place < nonces.len() {
            let end = place + (nonces.len() - place).min(64);
            parts.push(nonces[place..end].to_vec());
            place = end;
        }
        hash_owned("rid", &parts)
    }
}

/// A count byte and then the numbers, the form in which parties and attempts are written.
pub fn counted(numbers: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(numbers.len() + 1);
    out.push(numbers.len() as u8);
    out.extend_from_slice(numbers);
    out
}

/// Whether each number is above the one before it.
fn rises(numbers: &[u8]) -> bool {
    for i in 1..numbers.len() {
        if numbers[i - 1] >= numbers[i] {
            return false;
        }
    }
    true
}

/// The numbers that `counted` wrote, if the count matches and the numbers rise strictly.
pub fn rising(bytes: &[u8]) -> Option<Vec<u8>> {
    if bytes.is_empty() || bytes[0] as usize != bytes.len() - 1 || !rises(&bytes[1..]) {
        return None;
    }
    Some(bytes[1..].to_vec())
}
