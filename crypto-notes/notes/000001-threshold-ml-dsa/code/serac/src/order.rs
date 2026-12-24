//! Names of items and bodies of requests.
use crate::Abort;
use crate::kits;
use crate::nonces;
use crate::profile::MOST_ATTEMPTS;
use crate::profile::Profile;
use seed_engine::Set;
use seed_engine::hash::Digest;

/// The name of an item: the last digest of the batch that made it, and its index there. The block of stage s of attempt
/// k has the index k stages + s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The last digest.
    pub batch: Digest,
    /// The index.
    pub index: usize,
}

/// What a batch makes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Task {
    /// The turn of the dealers, and for each attempt its nonce and then its blocks, with None for a new one.
    Attempts(usize, Vec<Vec<Option<Name>>>),
    /// This many nonces, which name a pool in the first kind.
    Nonces(usize, Option<Digest>),
    /// This many kits.
    Kits(usize),
}

/// The body of a request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Order {
    /// The signers.
    pub signers: Set,
    /// The task.
    pub task: Task,
}

/// The batches of the named items, in the order in which they are first named.
fn batches(attempts: &[Vec<Option<Name>>]) -> Vec<Digest> {
    let mut out: Vec<Digest> = Vec::new();
    for k in 0..attempts.len() {
        for i in 0..attempts[k].len() {
            if let Some(name) = attempts[k][i]
                && !out.contains(&name.batch)
            {
                out.push(name.batch);
            }
        }
    }
    out
}

/// The three bytes of a part: the number of the listed batch and the index, or zeros.
fn entry(listed: &[Digest], part: Option<Name>) -> [u8; 3] {
    let mut out = [0u8; 3];
    if let Some(name) = part {
        for b in 0..listed.len() {
            if listed[b] == name.batch {
                out = [b as u8 + 1, name.index as u8, (name.index >> 8) as u8];
            }
        }
    }
    out
}

/// Appends the turn, the listed batches and the parts of all attempts.
fn put_attempts(out: &mut Vec<u8>, turn: usize, all: &[Vec<Option<Name>>]) {
    let listed = batches(all);
    out.push(turn as u8);
    out.push(listed.len() as u8);
    for b in 0..listed.len() {
        out.extend_from_slice(&listed[b]);
    }
    for k in 0..all.len() {
        for i in 0..all[k].len() {
            out.extend_from_slice(&entry(&listed, all[k][i]));
        }
    }
}

/// The digest that these bytes are, if they number 64.
fn digest_of(b: &[u8]) -> Option<Digest> {
    let mut out = [0; 64];
    if b.len() != 64 {
        return None;
    }
    out.copy_from_slice(b);
    Some(out)
}

impl Order {
    /// The bytes, for at most 255 listed batches.
    pub fn encode(&self) -> Vec<u8> {
        let (kind, count) = match &self.task {
            Task::Attempts(_, all) => (0, all.len()),
            Task::Nonces(count, _) => (1, *count),
            Task::Kits(count) => (2, *count),
        };
        let mut out = vec![kind];
        out.extend_from_slice(&self.signers.to_le_bytes());
        out.extend_from_slice(&(count as u16).to_le_bytes());
        match &self.task {
            Task::Attempts(turn, all) => put_attempts(&mut out, *turn, all),
            Task::Nonces(_, Some(pool)) => out.extend_from_slice(pool),
            _ => {}
        }
        out
    }

    /// From the body of a request. Party::admit tests the signers, the turn and whether nonces name a pool.
    pub fn decode(p: &Profile, body: &[u8]) -> Result<Order, Abort> {
        if body.len() < 7 || body[0] > 2 {
            return Err(Abort::Malformed);
        }
        let signers = Set::from_le_bytes([body[1], body[2], body[3], body[4]]);
        let (count, rest) = (body[5] as usize + 256 * body[6] as usize, &body[7..]);
        let task = if body[0] == 2 {
            Task::Kits(count)
        } else if body[0] == 1 {
            Task::Nonces(count, digest_of(rest))
        } else if rest.is_empty() {
            return Err(Abort::Malformed);
        } else {
            Task::Attempts(rest[0] as usize, attempts(count, 1 + p.cores.stages, &rest[1..])?)
        };
        let (order, most) = (Order { signers, task }, [MOST_ATTEMPTS, nonces::MOST, kits::MOST]);
        // Only the one form of an order encodes to these bytes again.
        let good = count > 0 && count <= most[body[0] as usize] && order.encode() == body;
        if good { Ok(order) } else { Err(Abort::Malformed) }
    }
}

fn attempts(count: usize, parts: usize, b: &[u8]) -> Result<Vec<Vec<Option<Name>>>, Abort> {
    if b.is_empty() || count > MOST_ATTEMPTS || b.len() != 1 + 64 * b[0] as usize + 3 * count * parts {
        return Err(Abort::Malformed);
    }
    let (listed, mut out, mut named, mut good) = (b[0] as usize, Vec::new(), Vec::new(), true);
    for k in 0..count {
        let mut names = Vec::new();
        for i in 0..parts {
            let entry = &b[1 + 64 * listed + 3 * (k * parts + i)..][..3];
            let (at, index) = (entry[0] as usize, entry[1] as usize + 256 * entry[2] as usize);
            good &= at <= listed && at + i > 0;
            if at == 0 || at > listed {
                names.push(None);
            } else {
                let mut name = Name { batch: [0; 64], index };
                name.batch.copy_from_slice(&b[1 + 64 * (at - 1)..][..64]);
                good &= !named.contains(&name);
                named.push(name);
                names.push(Some(name));
            }
        }
        out.push(names);
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}
