//! The coordinator of a pool. It holds no secret and carries messages between places.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::circuit::Program;
use crate::group::Group;
use crate::link::places;
use crate::making::MAC;
use crate::making::Order;
use crate::pack::join;
use crate::params::Form;
use crate::params::SEED;
use crate::prove::CHAIN;
use crate::prove::PAIR;
use crate::prove::levels_len;
use crate::seen::Seen;

/// The coordinator's run of a pool. Replies and requests go by place.
pub struct PoolRelay {
    order: Order,
    places: Vec<Party>,
    /// For each round, the bytes of a reply that go to the next place, to the place before and to all.
    lens: Vec<[usize; 3]>,
    round: usize,
    digests: Vec<u8>,
    pid: Digest,
}

fn three(g: &Group, kits: usize) -> Vec<[usize; 3]> {
    let program = Program::new(&g.terms.row);
    let mut out = vec![[0, 0, 128], [0, 0, SEED]];
    for layer in 1..program.layers + 1 {
        out.push([program.width(layer) * kits / 8, 0, 0]);
    }
    out.push([levels_len(&program, kits) + MAC, CHAIN + MAC, 0]);
    out.push([PAIR + MAC, PAIR + MAC, 0]);
    out.push([MAC, MAC, SEED]);
    out
}

impl PoolRelay {
    /// A run for the set s with this many attempts and kits (0 among two pairs), and the first request, which all get.
    pub fn begin(g: &Group, s: Parties, attempts: u16, kits: u16) -> Result<(Self, Vec<u8>), Abort> {
        let form = g.terms.form;
        let order = Order { form, gid: g.gid, set: s, attempts, kits };
        if !order.fits(&g.terms) || (form != Form::Three && kits != 0) {
            return Err(Abort::Refused);
        }
        let lens = if form == Form::Three { three(g, usize::from(kits)) } else { vec![[0, 0, SEED]] };
        let (request, places) = (order.bytes(), places(&g.terms, s));
        Ok((Self { order, places, lens, round: 0, digests: Vec::new(), pid: [0; 64] }, request))
    }
    /// The parties of the set by place.
    pub fn places(&self) -> &[Party] {
        &self.places
    }
    /// Whether the last requests have been made. They need no reply.
    pub fn finished(&self) -> bool {
        self.round == self.lens.len()
    }
    /// Keeps the digests, tests the openings and forms pid.
    fn note(&mut self, all: &[u8]) -> Result<(), Abort> {
        if self.order.form != Form::Three {
            self.pid = self.order.pid(&[], all);
            return Ok(());
        }
        if self.round == 0 {
            self.digests = all.to_vec();
        } else if !all.is_empty()
            && !self.order.opens(&self.places, u8::from(self.round > 1), &self.digests, all)
        {
            return Err(Abort::Nobody);
        }
        if self.round == 1 {
            self.pid = self.order.pid(&self.digests, all);
        }
        Ok(())
    }
    /// The parts for all, which follow the first own bytes of each reply, if each reply has its length.
    fn common(replies: &[Vec<u8>], own: usize, wide: usize) -> Result<Vec<u8>, Abort> {
        let mut all = Vec::new();
        for a in 0..replies.len() {
            if replies[a].len() != own + wide {
                return Err(Abort::Malformed);
            }
            all.extend_from_slice(&replies[a][own..]);
        }
        Ok(all)
    }
    /// The next request for each place, from the reply of each place. A refusal changes nothing and shows no place.
    pub fn round(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let n = self.places.len();
        if self.finished() || replies.len() != n {
            return Err(Abort::Refused);
        }
        let [next, before, wide] = self.lens[self.round];
        let all = Self::common(replies, next + before, wide)?;
        self.note(&all)?;
        let mut out = Vec::new();
        for a in 0..n {
            let (x, y) = (&replies[(a + n - 1) % n][..next], &replies[(a + 1) % n][next..next + before]);
            out.push(join(&join(x, y), &all));
        }
        self.round += 1;
        Ok(out)
    }
    /// The public record of the pool, once the last requests have been made.
    pub fn seen(self) -> Result<Seen, Abort> {
        if !self.finished() {
            return Err(Abort::Refused);
        }
        let (set, attempts, kits) = (self.order.set, self.order.attempts, self.order.kits);
        Ok(Seen { gid: self.order.gid, pid: self.pid, set, places: self.places, attempts, kits })
    }
}
