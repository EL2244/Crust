//! Lists: the request that binds a message, the late coin, and the pick of a place.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Name;
use crate::Parties;
use crate::Party;
use crate::chain::Chain;
use crate::chain::across;
use crate::frame::h;
use crate::group::Group;
use crate::group::Pick;
use crate::keeper::Attempt;
use crate::keeper::Keeper;
use crate::link::Link;
use crate::pack::Reader;
use crate::params::Form;
use crate::params::K2;
use crate::params::L1;
use crate::params::PLACES;
use crate::params::SLOTS;
use crate::sets;
use crate::stage::Stage;
use crate::switch::Rule;
use crate::switch::kept;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;

/// What a List request asks for.
pub struct Asked {
    /// The set of parties that take part.
    pub set: Parties,
    /// The approvers among them.
    pub approvers: Parties,
    /// The context string.
    pub ctx: Vec<u8>,
    /// The message.
    pub msg: Vec<u8>,
    pub(crate) pool: Name,
    pub(crate) slots: usize,
    pub(crate) attempts: Vec<(Name, u16)>,
}

impl Asked {
    /// The number of places.
    pub fn places(&self) -> usize {
        self.attempts.len()
    }
}

/// The last step that a list has answered.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    Listed,
    /// Score, Flags or Answer.
    Tested,
    Released,
}

/// An open list.
pub(crate) struct List {
    pub name: Name,
    pub pool: Name,
    pub d1: Digest,
    pub mu: Digest,
    pub slots: usize,
    pub attempts: Vec<Attempt>,
    pub step: Step,
    /// The pieces of the coin, their digest with d1, and the number of places that stages have read.
    pub coin: Vec<u8>,
    pub opened: Digest,
    pub done: usize,
    pub stage: Stage,
    pub chain: Chain,
}
impl List {
    /// Whether the list names a pool or holds one of its attempts.
    pub(crate) fn reads(&self, pool: &Name) -> bool {
        let mut found = self.pool == *pool;
        for k in 0..self.attempts.len() {
            found |= self.attempts[k].pool == *pool;
        }
        found
    }
    /// The pick of place k.
    pub(crate) fn pick(&self, g: &Group, k: usize) -> Option<Pick> {
        Some(pick(g, &self.mu, &self.attempts[k].w, &self.coin, &self.d1, k)?.0)
    }
}

/// The attempts of a request, each as a number in the list of pools and an index.
fn read_attempts(r: &mut Reader, b: &[u8], pools: &[Name]) -> Result<Vec<(Name, u16)>, Abort> {
    let (count, mut out) = (usize::from(r.byte(b)?), Vec::new());
    if count < 1 || count > PLACES {
        return Err(Abort::Malformed);
    }
    let (at, mut fine) = (r.skip(b, 3 * count)?, true);
    for k in 0..count {
        let (p, j) = (usize::from(b[at + 3 * k]), u16::from_le_bytes([b[at + 3 * k + 1], b[at + 3 * k + 2]]));
        if p < pools.len() {
            out.push((pools[p], j));
        } else {
            fine = false;
        }
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}
/// Appends the count names of b from place at on.
fn put_names(b: &[u8], at: usize, count: usize, out: &mut Vec<Name>) {
    for m in 0..count {
        let mut name = [0; 16];
        name.copy_from_slice(&b[at + 16 * m..at + 16 * (m + 1)]);
        out.push(name);
    }
}
/// Reads a List request, so that the application can see what it is asked to approve.
pub fn read_list(b: &[u8]) -> Result<Asked, Abort> {
    let mut r = Reader::new(Abort::Malformed);
    let pool: Name = r.array(b)?;
    let (set, approvers, slots) = (r.word(b)?, r.word(b)?, usize::from(r.byte(b)?));
    let (further, mut pools) = (usize::from(r.byte(b)?), vec![pool]);
    put_names(b, r.skip(b, 16 * further)?, further, &mut pools);
    let attempts = read_attempts(&mut r, b, &pools)?;
    let len = usize::from(r.byte(b)?);
    let ctx = r.take(b, len)?;
    Ok(Asked { set, approvers, ctx, msg: r.rest(b)?, pool, slots, attempts })
}

/// The digest d1 of a list, on the index and the content of each attempt.
pub(crate) fn digest(g: &Group, pid: &Digest, x: &Asked, mu: &Digest, contents: &[Digest]) -> Digest {
    let mut d = h(g.terms.form, b"list").part(&g.gid).part(pid).word(x.set).word(x.approvers);
    d = d.word(x.slots as u16 * u16::from(kept(Rule::Number))).part(mu);
    for k in 0..contents.len() {
        d = d.word(x.attempts[k].1).part(&contents[k]);
    }
    d.public()
}
/// The first 16 bytes of a digest.
pub(crate) fn name_of(d: &Digest) -> Name {
    let mut out = [0; 16];
    out.copy_from_slice(&d[..16]);
    out
}
/// The half of party l in the piece of a group.
pub(crate) fn half(link: &Link, d1: &Digest, l: Party) -> Wiped<Key> {
    link.stream(b"half").part(d1).word(l).secret()
}
/// The digest of a list and its coin.
pub(crate) fn opened(g: &Group, d1: &Digest, coin: &[u8]) -> Digest {
    h(g.terms.form, b"opened").part(d1).part(coin).public()
}
/// The shift of place k: the first 1,280 values that CoeffFromHalfByte accepts in 1,536 bytes, unless they run out.
fn shift(g: &Group, coin: &[u8], d1: &Digest, k: usize) -> Option<Vec<SignedPoly>> {
    let b: [u8; 1536] = h(g.terms.form, b"shift").part(coin).part(d1).word(k as u16).public();
    #[cfg(test)]
    let b = crate::switch::starved(b);
    let (mut y, mut at) = (vec![[0; 256]; L1], 0);
    for m in 0..2 * b.len() {
        let v = (b[m / 2] >> (4 * (m % 2))) & 15;
        if v < 9 && at < 256 * L1 {
            let x = 4 - i32::from(v);
            y[at / 256][at % 256] = x;
            at += 1;
        }
    }
    if at == 256 * L1 { Some(y) } else { None }
}
/// The pick of place k with its shift, from public values alone, or None if the place has no pick.
pub(crate) fn pick(
    g: &Group,
    mu: &Digest,
    w: &[Poly],
    coin: &[u8],
    d1: &Digest,
    k: usize,
) -> Option<(Pick, Vec<SignedPoly>)> {
    let y = shift(g, coin, d1, k)?;
    if !kept(Rule::Picks) && y[0][0] % 3 == 0 {
        return None;
    }
    let (mut lifted, mut sum) = (vec![[0u32; 256]; L1], vec![[0u32; 256]; K2]);
    for l in 0..L1 {
        lifted[l] = ring::lifted(&y[l]);
    }
    g.a.times(&lifted, &mut sum);
    for l in 0..K2 {
        ring::add_assign(&mut sum[l], &w[l]);
    }
    Some((g.steer(mu, &sum)?, y))
}

impl Keeper {
    /// The place of a free attempt of the set s in the stock, or the length of the stock.
    fn find_free(&self, x: &(Name, u16), s: Parties) -> usize {
        let mut at = 0;
        while at < self.free.len()
            && (self.free[at].pool != x.0 || self.free[at].j != x.1 || self.free[at].set != s)
        {
            at += 1;
        }
        at
    }
    /// The contents of the listed attempts, if they are distinct and free (L2).
    fn contents(&self, x: &Asked) -> Result<Vec<Digest>, Abort> {
        let mut out = Vec::new();
        for k in 0..x.attempts.len() {
            let at = self.find_free(&x.attempts[k], x.set);
            let mut fine = at < self.free.len();
            for m in 0..k {
                fine &= x.attempts[m] != x.attempts[k];
            }
            if !fine {
                return Err(Abort::Refused);
            }
            out.push(self.free[at].ct);
        }
        Ok(out)
    }
    /// List, after (L3).
    fn listed(&mut self, x: &Asked) -> Result<Vec<u8>, Abort> {
        let (g, pool) = (&self.s.g, &self.pools[self.pool(&x.pool)?]);
        let form = g.terms.form;
        let slots = if form == Form::Slots { x.slots >= 1 && x.slots <= SLOTS } else { x.slots == 0 };
        let linked = form == Form::Three || pool.link.is_some();
        let approvers = x.approvers & !x.set == 0 && sets::size(x.approvers) == g.approvers();
        if x.set != pool.set || !linked || !approvers || !slots {
            return Err(Abort::Refused);
        }
        let mu = rime::parts::message_hash(&g.tr, &x.ctx, &x.msg).ok_or(Abort::Refused)?;
        let d1 = digest(g, &pool.pid, x, &mu, &self.contents(x)?);
        let name = name_of(&d1);
        if !self.room_for_list(&name) {
            return Err(Abort::Refused);
        }
        let mut out = Vec::with_capacity(64);
        for m in 0..pool.links.len() {
            out.extend_from_slice(&half(&pool.links[m], &d1, self.s.i).0[..]);
        }
        if let Some(link) = &pool.link {
            out.extend_from_slice(&across(form, &link.0, &d1).0[..]);
        }
        let mut attempts = Vec::new();
        for k in 0..x.attempts.len() {
            attempts.push(self.free.remove(self.find_free(&x.attempts[k], x.set)));
        }
        let (stage, chain, coin, step) = (Stage::new(&d1), Chain::new(), Vec::new(), Step::Listed);
        let (pool, slots) = (x.pool, x.slots);
        self.lists.push(List {
            name,
            pool,
            d1,
            mu,
            slots,
            attempts,
            step,
            coin,
            opened: d1,
            done: 0,
            stage,
            chain,
        });
        Ok(out)
    }
    /// List, on the approval of an application for this one list: the set, the context and the message, for a party
    /// of the description did under the key gid. It refuses an approval for another description, key or party, since
    /// another group can publish this gid as its own, and a request that carries other values.
    pub fn list(
        &mut self,
        request: &[u8],
        did: &Digest,
        gid: &Digest,
        party: Party,
        set: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let x = read_list(request)?;
            if *did != self.s.g.did || *gid != self.s.g.gid || party != self.s.i {
                return Err(Abort::Refused);
            }
            if x.set != set || x.ctx != ctx || x.msg != msg {
                return Err(Abort::Refused);
            }
            self.listed(&x)
        })
    }
    /// Spends the free attempts that a List request names. A party that declines a list calls this, since the
    /// coordinator has dropped these attempts.
    pub fn decline(&mut self, request: &[u8]) -> Result<(), Abort> {
        ct::wiped!(crate::wipe::SMALL, {
            let x = read_list(request)?;
            for k in 0..x.attempts.len() {
                let at = self.find_free(&x.attempts[k], x.set);
                if at < self.free.len() {
                    self.free.remove(at);
                }
            }
            Ok(())
        })
    }
    /// List, at a helper, which answers with no approval. It refuses a request that names it as an approver.
    pub fn help(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let x = read_list(request)?;
            if sets::has(x.approvers, self.s.i) {
                return Err(Abort::Refused);
            }
            self.listed(&x)
        })
    }
}
