//! The coordinator of one set of parties: its record of pools and free attempts, and the steps of a block. It holds no
//! secret. Requests and replies are listed by place.
use crate::Abort;
use crate::Digest;
use crate::Name;
use crate::Parties;
use crate::Party;
use crate::block;
use crate::group::Group;
use crate::halves;
use crate::keeper::NAMES;
use crate::link;
use crate::list::name_of;
use crate::params::BLOCK;
use crate::params::Form;
use crate::params::HALF_W;
use crate::params::SEED;
use crate::seen::Seen;
use crate::wipe::xor;
use mldsa::Poly;

/// A pool with the counters of Commit and of kits.
pub(crate) struct Known {
    pub seen: Seen,
    pub next: u16,
    pub counter: u16,
    /// Two pairs: the link string of 32 bytes that each place was sent in the last block that opened.
    pub taken: Vec<u8>,
}
/// A free attempt.
pub(crate) struct Opened {
    pub pool: Name,
    pub j: u16,
    pub ct: Digest,
    pub w: Vec<Poly>,
}
/// The coordinator of one key and one set.
pub struct Coordinator {
    pub(crate) g: Group,
    pub(crate) set: Parties,
    pub(crate) places: Vec<Party>,
    pub(crate) pools: Vec<Known>,
    pub(crate) free: Vec<Opened>,
    /// The names of all pools that it has recorded, those that have ended too.
    named: Vec<Name>,
}
/// A block in work.
pub struct Stocking {
    pid: Digest,
    first: u16,
    count: usize,
    links: bool,
    cms: Vec<u8>,
    sums: Vec<u8>,
    taken: Vec<u8>,
}

impl Coordinator {
    /// A coordinator for a set that the key serves.
    pub fn new(g: Group, set: Parties) -> Result<Self, Abort> {
        if !g.serves(set) {
            return Err(Abort::Refused);
        }
        let places = link::places(&g.terms, set);
        Ok(Self { g, set, places, pools: Vec::new(), free: Vec::new(), named: Vec::new() })
    }
    /// The group.
    pub fn group(&self) -> &Group {
        &self.g
    }
    /// The parties by place.
    pub fn places(&self) -> &[Party] {
        &self.places
    }
    /// The number of free attempts.
    pub fn free(&self) -> usize {
        self.free.len()
    }
    pub(crate) fn pool(&self, name: &Name) -> Result<usize, Abort> {
        let mut at = 0;
        while at < self.pools.len() && name_of(&self.pools[at].seen.pid) != *name {
            at += 1;
        }
        if at < self.pools.len() { Ok(at) } else { Err(Abort::Refused) }
    }
    /// Records a finished pool of this key and set under a name that no earlier record has borne, and gives the name.
    /// It records at most 65,536 pools, as a Keeper does. It drops a record that it refuses. If no Coordinator keeps
    /// a pool of this name, the host has the parties forget it.
    pub fn keep(&mut self, seen: Seen) -> Result<Name, Abort> {
        let (name, mut new) = (name_of(&seen.pid), true);
        for at in 0..self.named.len() {
            new &= self.named[at] != name;
        }
        if seen.gid != self.g.gid || seen.set != self.set || !new || self.named.len() >= NAMES {
            return Err(Abort::Refused);
        }
        self.named.push(name);
        self.pools.push(Known { seen, next: 0, counter: 0, taken: Vec::new() });
        Ok(name)
    }
    /// Drops a pool with its free attempts.
    pub fn forget(&mut self, name: &Name) {
        let mut at = self.free.len();
        while at > 0 {
            at -= 1;
            if self.free[at].pool == *name {
                self.free.remove(at);
            }
        }
        if let Ok(at) = self.pool(name) {
            self.pools.remove(at);
        }
    }
    /// Whether the pools of all these attempts are kept.
    pub(crate) fn keeps(&self, attempts: &[Opened]) -> bool {
        let mut all = true;
        for k in 0..attempts.len() {
            all &= self.pool(&attempts[k].pool).is_ok();
        }
        all
    }
    /// Puts attempts back at the head of the stock, but for those of a pool that has ended.
    pub(crate) fn put_back(&mut self, mut later: Vec<Opened>) {
        let mut at = later.len();
        while at > 0 {
            at -= 1;
            if self.pool(&later[at].pool).is_err() {
                later.remove(at);
            }
        }
        later.append(&mut self.free);
        self.free = later;
    }
    /// The attempts and the kits that a pool has left.
    pub fn left(&self, name: &Name) -> Result<(usize, usize), Abort> {
        let x = &self.pools[self.pool(name)?];
        Ok((usize::from(x.seen.attempts - x.next), usize::from(x.seen.kits - x.counter)))
    }
    /// The Commit request for the next count attempts of a pool. Each block of two pairs carries the link strings.
    pub fn commit(&mut self, name: &Name, count: usize) -> Result<(Stocking, Vec<u8>), Abort> {
        let at = self.pool(name)?;
        if count < 1 || count > BLOCK || count > self.left(name)?.0 {
            return Err(Abort::Refused);
        }
        let (links, x) = (self.g.form() != Form::Three, &mut self.pools[at]);
        let (pid, first) = (x.seen.pid, x.next);
        x.next += count as u16;
        let request = block::put_head(name, first, count);
        Ok((
            Stocking { pid, first, count, links, cms: Vec::new(), sums: Vec::new(), taken: Vec::new() },
            request,
        ))
    }
    /// Tests that there is one reply of len bytes for each place.
    pub(crate) fn lengths(&self, replies: &[Vec<u8>], len: usize) -> Result<(), Abort> {
        if replies.len() != self.places.len() {
            return Err(Abort::Refused);
        }
        for at in 0..replies.len() {
            if replies[at].len() != len {
                return Err(Abort::Malformed);
            }
        }
        Ok(())
    }
}

/// Part j of the reply of place at.
fn part(c: &Coordinator, replies: &[Vec<u8>], at: usize, j: usize) -> Result<Vec<u16>, Abort> {
    let len = halves::half_len(c.g.row());
    halves::take_half(c.g.row(), &replies[at][64 + len * j..64 + len * (j + 1)])
}
/// Half m % 2 of the sum of attempt m / 2, as bytes.
fn sum(c: &Coordinator, replies: &[Vec<u8>], m: usize) -> Result<Vec<u8>, Abort> {
    let (row, from) = (c.g.row(), halves::sources(c.g.form()));
    let (mut x, y) = (part(c, replies, from[m % 2][0], m / 2)?, part(c, replies, from[m % 2][1], m / 2)?);
    for p in 0..HALF_W {
        x[p] = halves::add(u32::from(x[p]), u32::from(y[p]), row.modulus()) as u16;
    }
    let mut out = Vec::new();
    halves::put_half(row, &x, &mut out);
    Ok(out)
}
/// Both halves of the sums of count attempts.
fn sums(c: &Coordinator, replies: &[Vec<u8>], count: usize) -> Result<Vec<u8>, Abort> {
    let mut out = Vec::new();
    for m in 0..2 * count {
        out.extend_from_slice(&sum(c, replies, m)?);
    }
    Ok(out)
}

impl Stocking {
    /// Refuses a coordinator that does not keep the pool of this block.
    fn known(&self, c: &Coordinator) -> Result<(), Abort> {
        if c.pools[c.pool(&name_of(&self.pid))?].seen.pid == self.pid { Ok(()) } else { Err(Abort::Refused) }
    }
    /// Adds the parts, and gives the Open request of each place.
    pub fn committed(mut self, c: &Coordinator, replies: &[Vec<u8>]) -> Result<(Self, Vec<Vec<u8>>), Abort> {
        self.known(c)?;
        if !self.cms.is_empty() {
            return Err(Abort::Refused);
        }
        let len = 64 + self.count * halves::half_len(c.g.row());
        c.lengths(replies, len + 32 * usize::from(self.links))?;
        self.sums.extend_from_slice(&sums(c, replies, self.count)?);
        let mut all = block::put_head(&name_of(&self.pid), self.first, self.count);
        for at in 0..replies.len() {
            self.cms.extend_from_slice(&replies[at][..64]);
        }
        all.extend_from_slice(&self.cms);
        all.extend_from_slice(&self.sums);
        let mut out = vec![all; replies.len()];
        if self.links {
            for at in 0..replies.len() {
                out[at].extend_from_slice(&replies[at ^ 2][len..]);
                self.taken.extend_from_slice(&replies[at ^ 2][len..]);
            }
        }
        Ok((self, out))
    }
    /// Removes the gates, opens the sums, records the attempts as free, and gives the Take request.
    pub fn opened(self, c: &mut Coordinator, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.known(c)?;
        let form = c.g.form();
        c.lengths(replies, SEED * (1 + link::partners(form, 0).len()))?;
        if self.cms.is_empty() {
            return Err(Abort::Refused);
        }
        let mut sds = vec![0; SEED * replies.len()];
        for at in 0..replies.len() {
            let others = link::partners(form, at);
            xor(&mut sds[SEED * at..SEED * (at + 1)], &replies[at][..SEED]);
            for m in 0..others.len() {
                let l = others[m];
                xor(&mut sds[SEED * l..SEED * (l + 1)], &replies[at][SEED * (m + 1)..SEED * (m + 2)]);
            }
        }
        let (first, count, pool) = (self.first, self.count, name_of(&self.pid));
        let sums = block::read_sums(&c.g, &self.sums, count)?;
        let opened = block::opened_sums(&c.g, &self.pid, &c.places, first, count, &self.cms, &sums, &sds);
        let mut w = match opened {
            Ok(w) => w,
            Err(_) => return Err(Abort::Nobody),
        };
        if self.links {
            let at = c.pool(&pool)?;
            c.pools[at].taken = self.taken;
        }
        let ct = block::content(&c.g, &self.pid, c.set, first, count, &self.cms, &self.sums);
        for m in 0..count {
            c.free.push(Opened { pool, j: first + m as u16, ct, w: w.remove(0) });
        }
        Ok(crate::pack::join(&block::put_head(&pool, first, count), &sds))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lab;

    #[test]
    fn a_coordinator_records_65536_pools_in_its_life() {
        let (g, signers) = lab::deal(&lab::description(Form::Pairs, 13, 4, 4, 3), "life");
        let mut c = Coordinator::new(g, 15).unwrap();
        c.named = vec![[0; 16]; 65_535];
        let seen = ["one", "two"].map(|label| lab::ideal(&signers, 15, 16, 0, label).1);
        assert_eq!(seen.map(|x| c.keep(x).map(drop)), [Ok(()), Err(Abort::Refused)]);
    }
}
