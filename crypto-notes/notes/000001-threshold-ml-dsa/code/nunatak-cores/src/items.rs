//! What a batch leaves in memory: items, which may serve again, and attempts.
use crate::Abort;
use crate::profile::MOST_ATTEMPTS;
use crate::profile::Profile;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use zeroize::Zeroize;

/// The name of an item in a request: the last digest of the batch that made it, and its index there. For attempt k
/// and part i (0 for the nonce, and 1 + s for the block of stage s) the index is k (1 + stages) + i.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The last digest.
    pub batch: Digest,
    /// The index.
    pub index: usize,
}

/// A preparer's part of an item. Vectors of bits hold m planes each, as in the engine.
pub struct Item {
    /// The name of the batch that made it.
    pub rid: Digest,
    /// The signers of that batch.
    pub signers: Set,
    /// Its preparers.
    pub preparers: Set,
    /// 0 for a nonce, and 1 + s for a block of stage s.
    pub part: usize,
    /// The points of xi or xi'.
    pub points: Vec<u32>,
    /// A block: the top four digits, the middle digits and the products of their pairs, each lowest first. A nonce of
    /// the exact form: the three bits of u_j, signer by signer. A nonce of the coarse form: none.
    pub bits: Vec<Vec<u64>>,
    /// A nonce: g.
    pub g: Vec<u8>,
    /// A nonce, at a signer: its own u_j.
    pub own: Vec<u8>,
}

impl Drop for Item {
    fn drop(&mut self) {
        self.points.zeroize();
        self.bits.zeroize();
        self.own.zeroize();
    }
}

/// What holds an item.
pub trait Holds {
    /// The item.
    fn item(&self) -> &Item;
}

#[cfg(feature = "lab")]
impl Holds for &Item {
    fn item(&self) -> &Item {
        self
    }
}

/// A signer's part of an attempt.
pub struct Attempt {
    /// Whether a signer has listed it as void.
    pub void: bool,
    /// D (exact form), or J as a multiple of 2^(r - r_2) (coarse form).
    pub difference: Vec<u32>,
    /// The points of the four digits of W.
    pub w: Vec<Vec<u64>>,
    /// The points of the masks of tags over F, signer by signer.
    pub zeta: Vec<F>,
    /// The same over K.
    pub bit_zeta: Vec<K>,
    /// The private replies of the two tags.
    pub shown: (F, K),
    /// Its own m_j.
    pub mask: Vec<i32>,
    /// The points of m_0, or none if I = 1.
    pub joint: Vec<u32>,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.w.zeroize();
        self.zeta.zeroize();
        self.bit_zeta.zeroize();
        self.shown.0.zeroize();
        self.shown.1.zeroize();
        self.mask.zeroize();
        self.joint.zeroize();
    }
}

/// The body of a request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Order {
    /// The signers.
    pub signers: Set,
    /// The approvers.
    pub approvers: Set,
    /// For each attempt its 1 + stages items, None for a new one.
    pub attempts: Vec<Vec<Option<Name>>>,
}

impl Order {
    /// The batches of the carried items, in the order in which they are first named.
    pub fn batches(&self) -> Vec<Digest> {
        let mut out: Vec<Digest> = Vec::new();
        for k in 0..self.attempts.len() {
            for i in 0..self.attempts[k].len() {
                if let Some(name) = self.attempts[k][i]
                    && !out.contains(&name.batch)
                {
                    out.push(name.batch);
                }
            }
        }
        out
    }

    /// The bytes, for at most 255 attempts and batches.
    pub fn encode(&self) -> Vec<u8> {
        let (batches, mut out) = (self.batches(), self.signers.to_le_bytes().to_vec());
        out.extend_from_slice(&[self.attempts.len() as u8, batches.len() as u8]);
        for b in 0..batches.len() {
            out.extend_from_slice(&batches[b]);
        }
        for k in 0..self.attempts.len() {
            for i in 0..self.attempts[k].len() {
                let mut entry = [0u8; 3];
                if let Some(name) = self.attempts[k][i] {
                    for b in 0..batches.len() {
                        if batches[b] == name.batch {
                            entry = [b as u8 + 1, name.index as u8, (name.index >> 8) as u8];
                        }
                    }
                }
                out.extend_from_slice(&entry);
            }
        }
        if self.approvers != 0 {
            out.extend_from_slice(&self.approvers.to_le_bytes());
        }
        out
    }

    /// From the body of a request, with all tests on its form.
    pub fn decode(profile: &Profile, body: &[u8]) -> Result<Order, Abort> {
        if body.len() < 6 {
            return Err(Abort::Malformed);
        }
        let (count, listed, parts) = (body[4] as usize, body[5] as usize, 1 + profile.stages);
        let (end, more) = (6 + 64 * listed + 3 * count * parts, profile.approvers > 0);
        if count == 0 || count > MOST_ATTEMPTS || body.len() != end + 4 * more as usize {
            return Err(Abort::Malformed);
        }
        let signers = Set::from_le_bytes([body[0], body[1], body[2], body[3]]);
        let approvers = if more {
            Set::from_le_bytes([body[end], body[end + 1], body[end + 2], body[end + 3]])
        } else {
            0
        };
        if !profile.admits(signers, approvers) {
            return Err(Abort::Order);
        }
        let (mut order, mut named, mut good) =
            (Order { signers, approvers, attempts: Vec::new() }, Vec::new(), true);
        for k in 0..count {
            let mut names = Vec::new();
            for i in 0..parts {
                let entry = &body[6 + 64 * listed + 3 * (k * parts + i)..][..3];
                let (b, index) = (entry[0] as usize, entry[1] as usize + 256 * entry[2] as usize);
                good &= b <= listed && index < MOST_ATTEMPTS * parts;
                if b == 0 || b > listed {
                    names.push(None);
                } else {
                    let mut name = Name { batch: [0; 64], index };
                    name.batch.copy_from_slice(&body[6 + 64 * (b - 1)..][..64]);
                    good &= !named.contains(&name);
                    named.push(name);
                    names.push(Some(name));
                }
            }
            order.attempts.push(names);
        }
        // Only the one form of an order encodes to these bytes again.
        if good && order.encode() == body { Ok(order) } else { Err(Abort::Malformed) }
    }
}

/// What the parties take from memory for the name of a batch: the name of each listed batch, then g of each carried
/// nonce.
pub fn held(rids: &[Digest], g: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for b in 0..rids.len() {
        out.extend_from_slice(&rids[b]);
    }
    for y in 0..g.len() {
        let mut values = Vec::with_capacity(g[y].len());
        for i in 0..g[y].len() {
            values.push(g[y][i] as u32);
        }
        seed_engine::wire::put_values(&mut out, &values, 3);
    }
    out
}

/// What a preparer holds when a batch passes.
pub struct Made {
    /// The last digest of the batch.
    pub digest: Digest,
    /// The new items, with their indexes, rising.
    pub items: Vec<(usize, Item)>,
    /// The attempts, at a signer.
    pub attempts: Vec<Attempt>,
}

/// What the coordinator holds when a batch ends.
pub struct Seen {
    /// The last digest.
    pub digest: Digest,
    /// g of each new nonce, with its index.
    pub g: Vec<(usize, Vec<u8>)>,
    /// For each attempt, whether it is void, and D or J.
    pub attempts: Vec<(bool, Vec<u32>)>,
}
