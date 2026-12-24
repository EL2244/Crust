//! The steps of the coordinator. It holds no secret, and nothing rests on its honesty but the end of a session. Lists
//! of replies follow the places of the signer set, or the order of a block's active signers. Each step that forms a
//! request refuses a block of another pool.
pub(crate) mod bound;

use crate::Abort;
use crate::engine::Coins;
use crate::engine::Layout;
use crate::engine::Relay;
use crate::engine::Replies;
use crate::field::Fe;
use crate::hash::Digest;
use crate::hash::number;
use crate::key::Group;
use crate::names;
use crate::names::CELL_BYTES;
use crate::names::HASH;
use crate::names::SD;
use crate::params::MOST_ATTEMPTS;
use crate::params::Q;
use crate::params::Row;
use crate::steer;
use crate::steer::Pick;
use crate::wire;
use crate::wire::Reader;
use mldsa::ring;
use mldsa::ring::Poly;
use std::sync::Arc;

/// The coordinator of one pool.
pub struct Coordinator {
    group: Arc<Group>,
    set: Vec<usize>,
    layout: Layout,
    pid: Digest,
    relay: Option<Relay>,
    coins: Coins,
    lst: Digest,
    tr: Digest,
}

/// A committed block, under the name of its pool.
pub struct Committed {
    pid: Digest,
    b: usize,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

/// A block on a message.
pub struct Session {
    block: Committed,
    mu: Digest,
    ct: Digest,
    sds: Vec<[u8; SD]>,
    /// The pick and the bytes that name the called attempt: its number, commitment hash and scores.
    call: Option<(Box<Pick>, Vec<u8>)>,
    view: Digest,
}

/// What follows a round of the engine.
pub enum After {
    /// One more round of the engine, with this message for all.
    Coins(Vec<u8>),
    /// The engine's last replies, by place, which the signers answer with Roots.
    Roots(Vec<Vec<u8>>),
}

fn lengths(replies: &[Vec<u8>], count: usize, len: usize) -> Result<(), Abort> {
    let mut fine = replies.len() == count;
    for i in 0..replies.len() {
        fine &= replies[i].len() == len;
    }
    if fine { Ok(()) } else { Err(Abort::Malformed) }
}

/// The coefficients, from the lowest, of the polynomial with these values at 1, 2, and so on.
fn coefficients(values: &[Fe]) -> Vec<Fe> {
    let n = values.len();
    let mut out = vec![Fe::ZERO; n];
    for j in 0..n {
        let (mut basis, mut below) = (vec![Fe::ZERO; n], Fe::ONE);
        basis[0] = Fe::ONE;
        for l in 0..n {
            if l != j {
                for i in (1..n).rev() {
                    basis[i] = basis[i - 1] - basis[i] * Fe::small(l as u64 + 1);
                }
                basis[0] = -(basis[0] * Fe::small(l as u64 + 1));
                below = below * Fe::signed(j as i128 - l as i128);
            }
        }
        let weight = values[j] * below.inverse();
        for i in 0..n {
            out[i] = out[i] + weight * basis[i];
        }
    }
    out
}

/// Adds the parts at the start of a reply to the keys.
fn add_parts(r: &mut Reader, keys: &mut [Fe]) -> Result<(), Abort> {
    for m in 0..keys.len() {
        keys[m] = keys[m] + r.field()?;
    }
    Ok(())
}

/// Adds a response to the sum.
fn add_response(values: &[u32], z: &mut [Poly]) -> Result<(), Abort> {
    for x in 0..values.len() {
        if values[x] >= ring::Q {
            return Err(Abort::Malformed);
        }
        z[x / 256][x % 256] = ring::add(z[x / 256][x % 256], values[x]);
    }
    Ok(())
}

/// Adds one reply to Answer.
fn add_reply(reply: &[u8], active: bool, keys: &mut [Fe], z: &mut [Poly]) -> Result<(), Abort> {
    let mut r = Reader::new(reply);
    add_parts(&mut r, keys)?;
    if active {
        add_response(&wire::unpack(r.take(names::RESPONSE)?, 23, 5 * 256)?, z)?;
    }
    r.done()
}

/// Adds all replies to Answer, by place.
fn add_replies(
    row: &Row,
    turn: usize,
    replies: &[Vec<u8>],
    keys: &mut [Fe],
    z: &mut [Poly],
) -> Result<(), Abort> {
    for p in 0..row.t {
        add_reply(&replies[p], names::slot(row, turn, p).is_some(), keys, z)?;
    }
    Ok(())
}

impl Coordinator {
    /// A pool for a signer set, with the request of Name.
    pub fn new(group: Arc<Group>, set: &[usize], layout: Layout) -> Result<(Coordinator, Vec<u8>), Abort> {
        let small = layout.blocks < MOST_ATTEMPTS && layout.attempts < MOST_ATTEMPTS;
        if !group.admits(set) || !small || layout.count() == 0 || layout.count() > MOST_ATTEMPTS {
            return Err(Abort::Refused);
        }
        let coins = Coins { masked: Vec::new(), digest: [0; 64] };
        let (zero, request) = ([0; 64], names::request(set, layout));
        let set = set.to_vec();
        Ok((Coordinator { group, set, layout, pid: zero, relay: None, coins, lst: zero, tr: zero }, request))
    }

    /// The places of the active signers of a block.
    pub fn actives(&self, b: usize) -> Vec<usize> {
        self.group.d.row.actives(b % self.group.d.row.turns())
    }

    /// Takes the fresh bytes, and gives their list for all. A pool takes one name.
    pub fn named(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        if self.pid != [0; 64] {
            return Err(Abort::Refused);
        }
        lengths(replies, self.set.len(), 32)?;
        let list = replies.concat();
        self.pid = names::pool(&self.group.kid, &names::request(&self.set, self.layout), &list);
        Ok(list)
    }

    /// Takes the messages of a round of the engine, once the pool has its name.
    pub fn coins(&mut self, replies: &[Vec<u8>]) -> Result<After, Abort> {
        if self.pid[..] == [0; 64] {
            return Err(Abort::Refused);
        }
        let relay = self.relay.get_or_insert_with(|| Relay::new(&self.group.d, &self.pid, self.layout));
        match relay.round(replies)? {
            Replies::All(message) => Ok(After::Coins(message)),
            Replies::Last(messages, coins) => {
                self.coins = coins;
                Ok(After::Roots(messages))
            }
        }
    }

    /// Takes dealt coins in place of the engine's.
    #[cfg(feature = "dealer")]
    pub fn coins_dealt(&mut self, coins: Coins) {
        self.coins = coins;
    }

    /// Takes the messages of Roots, and gives each signer those of the others.
    pub fn rooted(&mut self, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let t = self.set.len();
        if self.coins.masked.len() != self.layout.count() {
            return Err(Abort::Refused);
        }
        if replies.len() != t {
            return Err(Abort::Malformed);
        }
        let mut all: Vec<&[u8]> = Vec::with_capacity(t);
        for p in 0..t {
            if replies[p].len() != names::roots_len(&self.group.d, self.layout, p) {
                return Err(Abort::Malformed);
            }
            all.push(&replies[p]);
        }
        self.lst = names::list(&self.pid, replies);
        let mut out = vec![Vec::new(); t];
        for p in 0..t {
            for other in 0..t {
                if other != p {
                    out[p].extend_from_slice(all[other]);
                }
            }
        }
        Ok(out)
    }

    /// Takes the points of the toss, and gives the coefficients for all.
    pub fn tossed(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        lengths(replies, self.set.len(), 32)?;
        let mut points = Vec::new();
        for p in 0..self.group.d.row.f + 1 {
            points.push(Reader::new(&replies[p]).field()?);
        }
        let (all, mut out) = (coefficients(&points), Vec::new());
        for i in 0..all.len() {
            out.extend_from_slice(&all[i].encode());
        }
        self.tr = names::turn(&self.lst, &self.coins, &out);
        Ok(out)
    }

    /// The request of Commit, for the active signers of a block.
    pub fn commit(&self, b: usize) -> Vec<u8> {
        number(b).to_vec()
    }

    /// Takes the commitments of the active signers of a named pool, and adds their padded cells.
    pub fn committed(&self, b: usize, replies: &[Vec<u8>]) -> Result<Committed, Abort> {
        if b >= self.layout.blocks || self.coins.masked.len() != self.layout.count() || self.pid == [0; 64] {
            return Err(Abort::Refused);
        }
        let count = self.layout.attempts * names::CELLS;
        lengths(replies, self.group.d.row.active, 64 + self.layout.attempts * CELL_BYTES)?;
        let (mut cms, mut sum) = (Vec::new(), vec![0u32; count]);
        for a in 0..replies.len() {
            cms.extend_from_slice(&replies[a][..64]);
            let cells = wire::unpack(&replies[a][64..], 10, count)?;
            for x in 0..count {
                sum[x] = (sum[x] + cells[x]) & 1023;
            }
        }
        let mut padded = Vec::new();
        wire::pack(&sum, 10, &mut padded);
        Ok(Committed { pid: self.pid, b, cms, padded })
    }

    /// Refuses a block of another pool, and each block while this pool has no coins.
    fn owns(&self, block: &Committed) -> Result<(), Abort> {
        let ready = self.coins.masked.len() == self.layout.count();
        if block.pid == self.pid && ready { Ok(()) } else { Err(Abort::Refused) }
    }

    /// The requests of Reveal on a message, by place.
    pub fn reveal(&self, block: Committed, ctx: &[u8], msg: &[u8]) -> Result<(Session, Vec<Vec<u8>>), Abort> {
        self.owns(&block)?;
        let (row, b) = (&self.group.d.row, block.b);
        let mu = mldsa::hash::mu(&self.group.public.tr, ctx, msg).ok_or(Abort::Refused)?;
        let sum = names::sum(&self.pid, b, &block.padded);
        let mut out = Vec::with_capacity(row.t);
        for p in 0..row.t {
            let last =
                if names::slot(row, b % row.turns(), p).is_some() { &block.padded[..] } else { &sum[..] };
            out.push([&number(b)[..], &block.cms, last].concat());
        }
        let ct = names::content(&self.tr, b, &mu, &block.cms, &sum);
        Ok((Session { block, mu, ct, sds: Vec::new(), call: None, view: [0; 64] }, out))
    }

    /// Takes the replies to Reveal by place, removes the covers, and gives the request of Score.
    pub fn revealed(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.owns(&s.block)?;
        let (row, b) = (&self.group.d.row, s.block.b);
        let actives = self.actives(b);
        if replies.len() != row.t {
            return Err(Abort::Malformed);
        }
        s.sds.clear();
        for a in 0..actives.len() {
            let mut r = Reader::new(&replies[actives[a]]);
            s.sds.push(r.array::<SD>()?);
            r.done()?;
        }
        for p in 0..row.t {
            if names::slot(row, b % row.turns(), p).is_none() {
                let mut r = Reader::new(&replies[p]);
                for a in 0..row.f + 1 {
                    names::cover(&s.ct, self.set[p], self.set[actives[a]], r.take(32)?, &mut s.sds[a]);
                }
                r.done()?;
            }
        }
        Ok([&number(b)[..], &s.sds.concat()].concat())
    }

    /// Takes the scores, and calls the first attempt that passes: its number and the request of Prove.
    pub fn scored(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.scored_from(s, replies, 0)
    }

    /// How many attempts of the block have scores whose sum lies in the window.
    pub fn passing(&self, s: &Session, replies: &[Vec<u8>]) -> Result<usize, Abort> {
        self.owns(&s.block)?;
        let (d, count, mut out) = (&self.group.d, self.layout.attempts, 0);
        lengths(replies, d.row.active, 2 * count)?;
        for k in 0..count {
            let mut scores = Vec::with_capacity(replies.len());
            for a in 0..replies.len() {
                scores.push(Reader::new(&replies[a][2 * k..2 * k + 2]).score()?);
            }
            out += names::passes(d, self.coins.masked[s.block.b * count + k], &scores) as usize;
        }
        Ok(out)
    }

    /// Calls the first attempt that passes from a number on. Any rule that picks among passing attempts serves.
    pub fn scored_from(
        &self,
        s: &mut Session,
        replies: &[Vec<u8>],
        from: usize,
    ) -> Result<Option<(usize, Vec<u8>)>, Abort> {
        self.owns(&s.block)?;
        let (g, b, count) = (&*self.group, s.block.b, self.layout.attempts);
        lengths(replies, g.d.row.active, 2 * count)?;
        if s.sds.len() != g.d.row.active {
            return Err(Abort::Refused);
        }
        let (actives, mut parties) = (self.actives(b), Vec::new());
        for a in 0..actives.len() {
            parties.push(self.set[actives[a]]);
        }
        let cells = names::open(&self.pid, b, &parties, &s.block.cms, &s.block.padded, &s.sds)?;
        for k in from..count {
            let (mut scores, mut bytes) = (Vec::new(), Vec::new());
            for a in 0..replies.len() {
                scores.push(Reader::new(&replies[a][2 * k..2 * k + 2]).score()?);
                bytes.extend_from_slice(&replies[a][2 * k..2 * k + 2]);
            }
            if !names::passes(&g.d, self.coins.masked[b * count + k], &scores) {
                continue;
            }
            if let Some(pick) = steer::steer(&g.steering, &s.mu, &cells[6 * k..6 * k + 6], parties.len()) {
                let call = [&number(k)[..], &pick.c_tilde[..HASH], &bytes].concat();
                s.call = Some((pick, call));
                return Ok(Some((k, [&number(b)[..], &number(k), &bytes].concat())));
            }
        }
        Ok(None)
    }

    /// Takes the proofs, and gives the requests of Answer by place.
    pub fn proved(&self, s: &mut Session, replies: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.owns(&s.block)?;
        let d = &self.group.d;
        lengths(replies, d.row.active, names::proof_len(d, self.layout))?;
        let Some((_, call)) = &s.call else { return Err(Abort::Refused) };
        let actives = self.actives(s.block.b);
        let mut out = vec![[&number(s.block.b)[..], call].concat(); d.row.t];
        for a in 0..actives.len() {
            for p in 0..d.row.t {
                if p != actives[a] {
                    out[p].extend_from_slice(&replies[a]);
                }
            }
        }
        s.view = names::view(&s.ct, call, replies).0;
        Ok(out)
    }

    /// Takes the replies to Answer by place. It sums the keys, removes the locks and gives the signature, or None if
    /// the sum does not fit the format, as it does not after a false score.
    pub fn answered(&self, s: Session, replies: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let (g, b) = (&*self.group, s.block.b);
        let row = &g.d.row;
        let Some((pick, _)) = s.call else { return Err(Abort::Refused) };
        if replies.len() != row.t {
            return Err(Abort::Malformed);
        }
        let (mut keys, mut z) = (vec![Fe::ZERO; row.f + 1], vec![[0u32; 256]; 5]);
        add_replies(row, b % row.turns(), replies, &mut keys, &mut z)?;
        let actives = self.actives(b);
        for m in 0..keys.len() {
            names::shift(&mut names::lock(&s.view, self.set[actives[m]], &keys[m]), false, &mut z);
        }
        let (c, mut sum) = (names::challenge(&pick.c_tilde).0, steer::offset(crate::params::FORMAT, &pick));
        for l in 0..5 {
            ring::sub_assign(&mut z[l], &ring::multiply(&c, &g.fraction[l]));
            for i in 0..256 {
                sum[l][i] = ring::centre((sum[l][i] + z[l][i] as i64).rem_euclid(Q) as u32) as i64;
            }
        }
        Ok(g.public.finish(&pick.c_tilde, &sum, &pick.w1))
    }
}

impl Coordinator {
    /// pid, lst and tr.
    pub fn names(&self) -> [&Digest; 3] {
        [&self.pid, &self.lst, &self.tr]
    }
}

impl Session {
    /// The content of the block.
    pub fn content(&self) -> &Digest {
        &self.ct
    }

    /// The view of the call.
    pub fn view(&self) -> &Digest {
        &self.view
    }
}
