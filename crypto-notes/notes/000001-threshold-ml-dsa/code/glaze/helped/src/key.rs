//! What all parties share about a key, what a party stores, and what it derives for one signer set.
pub mod dealt;

use crate::Abort;
use crate::STACK;
use crate::names;
use crate::nonce::Samplers;
use crate::pieces;
use crate::pieces::Held;
use crate::pieces::Laws;
use crate::rows::Plan;
use crate::rows::Row;
use glaze::fips::Public;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::key as base;
use pingo::key::FRACTION;
use pingo::key::IMAGE;
use pingo::memory::space;
use pingo::memory::zeros;
use pingo::params;
use pingo::params::Derived;
use pingo::params::K;
use pingo::params::KAPPA;
use pingo::params::L;
use pingo::ramp;
use pingo::ramp::GRID;
use pingo::seeds;
use pingo::seeds::Seeds;
use pingo::shape;
use pingo::shape::Shape;
use pingo::steer;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of the fraction in a contribution or a record. Stock pieces have none.
pub fn fraction_len(row: &Row) -> usize {
    if row.stock { 0 } else { FRACTION }
}

/// Bytes of a record.
pub fn record_len(row: &Row) -> usize {
    288 + fraction_len(row) + IMAGE
}

/// The public key for rho and t.
fn public(rho: [u8; 32], t: &[Poly]) -> Public {
    let (mut t1, mut t0) = (vec![[0i64; 256]; K], vec![[0i64; 256]; K]);
    for j in 0..K {
        let (high, low) = mldsa::round::power2rounds(&t[j]);
        for i in 0..256 {
            t1[j][i] = high[i] as i64;
            t0[j][i] = low[i] as i64;
        }
    }
    Public::from_parts(params::FORMAT, rho, &t1, &t0)
}

/// Values of the fraction.
pub(crate) fn fraction_count(row: &Row) -> usize {
    if row.stock { 0 } else { ramp::SIZE }
}

/// A packed fraction modulo q, in 5 + 6 polynomials. It is zero on stock pieces.
pub(crate) fn fraction(row: &Row, bytes: &[u8]) -> Result<Vec<Poly>, Abort> {
    let (mut out, step) = (vec![[0; 256]; L + K], base::inverse(1 << GRID));
    let steps = wire::unpack(bytes, GRID, fraction_count(row))?;
    for c in 0..steps.len() {
        out[c / 256][c % 256] = ring::mul(steps[c], step);
    }
    Ok(out)
}

/// What all parties and the coordinator share about a key. It comes from keygen::verify, on the kid that its caller gives.
#[non_exhaustive]
pub struct Group {
    /// The head of the description.
    pub plan: Plan,
    /// The numbers of the row.
    pub d: Derived,
    /// The key's identifier, which hashes the record. The record names the description.
    pub kid: Digest,
    /// The public key, with t0.
    pub public: Public,
    /// The fraction of the sum of all pieces, modulo q. The key is that sum less the fraction.
    pub fraction: Vec<Poly>,
    /// The tables of steering.
    pub steering: steer::Table,
    /// The name of the run of key generation, which roots hash.
    pub sid: Digest,
    /// The salt under which pieces and noises expand.
    pub salt: Digest,
    /// The digest of the description, with which the record begins.
    pub did: Digest,
    /// The same numbers as the engine of a signer reads them. If a pool has one named active set, T' stands in the
    /// field for T, so that all blocks take the first T' places. That engine reads this field for its turns only.
    pub(crate) engine: Derived,
    pub(crate) samplers: Samplers,
    laws: Laws,
}

/// The numbers as the engine of a signer reads them.
fn engine(plan: &Plan, d: Derived) -> Derived {
    let mut out = d;
    if plan.named() {
        out.row.t = plan.row().base.active;
    }
    out
}

impl Group {
    /// Reads the record of a key on the description did, which has this head. It tests no certificate.
    pub(crate) fn read(plan: &Plan, did: &Digest, record: &[u8]) -> Result<Group, Abort> {
        let (row, mut r) = (plan.row(), Reader::new(record));
        let (named, sid) = (r.array::<64>()?, r.array::<64>()?);
        r.take(64)?;
        let (salt, rho) = (r.array::<64>()?, r.array::<32>()?);
        let fraction = fraction(row, r.take(fraction_len(row))?)?;
        let t = base::image(r.take(IMAGE)?)?;
        r.done()?;
        if named != *did {
            return Err(Abort::Refused);
        }
        let (public, d) = (public(rho, &t), params::derive(&row.base));
        let engine = engine(plan, d);
        Ok(Group {
            plan: plan.clone(),
            d,
            kid: base::kid(record),
            fraction,
            steering: steer::Table::new(&public, row.base.dev2),
            sid,
            salt,
            did: named,
            public,
            engine,
            samplers: Samplers::of(row),
            laws: Laws::new(row),
        })
    }

    /// Reads a record with no test of a certificate.
    #[cfg(feature = "dealer")]
    pub fn dealt(plan: &Plan, did: &Digest, record: &[u8]) -> Result<Group, Abort> {
        Group::read(plan, did, record)
    }

    /// The parties of a pool by place, if set lists T holders and active lists members of set that can be
    /// active, both rising. On a ramp with helpers online active is empty. Named active signers take the
    /// first places. A key for dealt masks has none.
    pub fn places(&self, set: &[usize], active: &[usize]) -> Result<Vec<usize>, Abort> {
        let (row, inside, named) = (self.plan.row(), rising(set)?, rising(active)?);
        if row.dealt {
            return Err(Abort::Refused);
        }
        let fits = fits(&self.plan, named);
        if set.len() != row.base.t || inside & !self.plan.all() != 0 || named & !inside != 0 || !fits {
            return Err(Abort::Refused);
        }
        let mut out = active.to_vec();
        for p in 0..set.len() {
            if (named >> set[p]) & 1 == 0 {
                out.push(set[p]);
            }
        }
        Ok(out)
    }

    /// The places of the active signers of a block. The first f + 1 are the keepers.
    pub fn actives(&self, b: usize) -> Vec<usize> {
        self.d.row.actives(b % self.plan.turns())
    }

    /// The number of a place among them, if it is active.
    pub fn slot(&self, b: usize, place: usize) -> Option<usize> {
        let turn = b % self.plan.turns();
        if place < self.d.row.t { pingo::names::slot(&self.d.row, turn, place) } else { None }
    }
}

/// Whether a set may be named as active: one that can be active, or none on a key that names none.
fn fits(plan: &Plan, named: u64) -> bool {
    if plan.named() { plan.can_be_active(named) } else { named == 0 }
}

/// A list of parties in rising order, as a set.
fn rising(list: &[usize]) -> Result<u64, Abort> {
    let (mut fine, mut out) = (true, 0u64);
    for i in 0..list.len() {
        fine &= list[i] < 64 && (i == 0 || list[i - 1] < list[i]);
        out |= 1 << (list[i] % 64);
    }
    if fine { Ok(out) } else { Err(Abort::Refused) }
}

/// What a signer holds for one active set.
#[non_exhaustive]
pub struct Turn {
    /// The first part of its share, modulo q.
    pub share: Vec<Poly>,
    /// Its rest, with kappa and what shapes a nonce. With the box, a move of the turn leaves no copy.
    pub shape: Box<Shape>,
}

impl Drop for Turn {
    fn drop(&mut self) {
        self.share.zeroize();
    }
}

impl Turn {
    /// From the share and the rest, both times D. It runs the key check on the rest.
    fn new(g: &Group, share: &[[i64; 256]], rest: &[[i64; 256]]) -> Result<Turn, Abort> {
        ct::wiped!(STACK, {
            let scale = g.plan.row().scale();
            let inverse = base::inverse(scale as u32);
            let shape = shape::shape(&g.plan.row().shaping(), rest, scale).map_err(|_| Abort::Own)?;
            let mut out = Turn { share: vec![[0; 256]; L], shape: Box::new(shape) };
            for j in 0..L {
                for i in 0..256 {
                    out.share[j][i] = ring::mul(ring::reduce_signed(share[j][i]), inverse);
                }
            }
            Ok(out)
        })
    }

    /// The coefficients 0 to 127 of kappa.
    pub(crate) fn kappa_half(&self) -> [i64; KAPPA] {
        let mut out = [0; KAPPA];
        out.copy_from_slice(&self.shape.kappa[..KAPPA]);
        out
    }
}

/// A turn as a key keeps it. With the box, an empty place of the list has no unset byte.
type Kept = Box<Turn>;

/// What one signer holds for one signer set and, on a row that names it, one active set. It comes from Store::key.
pub struct Key {
    pub(crate) group: Arc<Group>,
    pub(crate) set: Vec<usize>,
    pub(crate) active: Vec<usize>,
    /// The parties by place.
    pub(crate) order: Vec<usize>,
    pub(crate) place: usize,
    /// The seeds of the sets of f places.
    pub(crate) seeds: Seeds,
    /// The pair keys, by place. The own entry is the seed of the group that holds this signer alone.
    pub(crate) pairs: Vec<Seed>,
    /// The pair keys with all holders, by party.
    pub(crate) links: Vec<Seed>,
    /// For each turn, share and rest if this signer is active in it.
    pub(crate) turns: Vec<Option<Kept>>,
}

impl Drop for Key {
    fn drop(&mut self) {
        self.pairs.zeroize();
        self.links.zeroize();
    }
}

impl Key {
    /// The group.
    pub fn group(&self) -> &Arc<Group> {
        &self.group
    }

    /// The signer set, rising.
    pub fn set(&self) -> &[usize] {
        &self.set
    }

    /// The named active signers, rising, or none on a ramp with helpers online.
    pub fn active(&self) -> &[usize] {
        &self.active
    }

    /// The parties by place.
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    /// This signer's place.
    pub fn place(&self) -> usize {
        self.place
    }

    /// This signer's number.
    pub fn party(&self) -> usize {
        self.order[self.place]
    }

    /// The pair of this signer and the one at a place, as a group of parties.
    pub(crate) fn pair(&self, place: usize) -> u64 {
        (1 << self.party()) | (1 << self.order[place])
    }

    /// The set seeds, for a dealer of coins.
    #[cfg(feature = "dealer")]
    pub fn seeds(&self) -> &Seeds {
        &self.seeds
    }

    /// The pair keys by party, which a cheater knows.
    #[cfg(feature = "dealer")]
    pub fn links(&self) -> &[Seed] {
        &self.links
    }

    /// Share and rest in each turn.
    #[cfg(feature = "dealer")]
    pub fn turns(&self) -> &[Option<Kept>] {
        &self.turns
    }
}

/// What an application approved for a holder that stands outside the signer set: one message, for one description,
/// key and party. It serves all signer sets and blocks. It comes from the application's own record.
pub struct Outside {
    /// keygen::digest of the trusted description for whose parties the message was approved, never a copy of Group::did.
    pub did: Digest,
    /// The key's identifier.
    pub kid: Digest,
    /// The party for which it was given.
    pub party: usize,
    /// The context string.
    pub ctx: Vec<u8>,
    /// The message.
    pub message: Vec<u8>,
}

/// The seeds that a party holds for a certified key, as keygen::load reads them from the string on disk.
pub struct Store {
    group: Arc<Group>,
    party: usize,
    /// The holders of each seed that it holds, in lexicographic order.
    held: Vec<u64>,
    seeds: Vec<u8>,
    /// The pair keys by party, with the own seed at the own number.
    links: Vec<Seed>,
}

impl Drop for Store {
    fn drop(&mut self) {
        self.seeds.zeroize();
        self.links.zeroize();
    }
}

/// The seed of a group for signing, from its root.
fn seed_of(kid: &Digest, group: u64, root: &Digest) -> Seed {
    Xof::labelled(b"pingo/key-sigma").with(kid).with(&group.to_le_bytes()).with(root).digest32()
}

/// Adds a seed to the root of each group that takes this signer and want others among the places inside.
fn spread(seed: &[u8], inside: u32, me: usize, want: u32, index: &[u32], groups: &mut [Xof]) {
    let mut some = if inside.count_ones() >= want { inside } else { 0 };
    while some != 0 {
        if some.count_ones() == want {
            groups[index[(some | 1 << me) as usize] as usize].absorb(seed);
        }
        some = (some - 1) & inside;
    }
}

impl Store {
    /// For a party from 0 to N - 1, from its seeds in the lexicographic order of their holders.
    pub(crate) fn new(group: Arc<Group>, party: usize, seeds: Vec<u8>) -> Result<Store, Abort> {
        let n = group.d.row.n;
        let mut out = Store { group, party, held: Vec::new(), seeds, links: Vec::with_capacity(n) };
        if party >= n {
            return Err(Abort::Refused);
        }
        let all = out.group.plan.seeded()?;
        out.held = space(out.group.plan.held())?;
        for m in 0..all.len() {
            if (all[m] >> party) & 1 == 1 {
                out.held.push(all[m]);
            }
        }
        if out.seeds.len() != 32 * out.held.len() {
            return Err(Abort::Malformed);
        }
        if !out.group.plan.covered(&out.held)? {
            return Err(Abort::Refused);
        }
        for j in 0..n {
            let pair = (1 << party) | (1 << j);
            let root = pieces::root(&out.group.sid, pair, &out.held, &out.seeds);
            out.links.push(seed_of(&out.group.kid, pair, &root));
        }
        Ok(out)
    }

    /// The same for seeds from a dealer.
    #[cfg(feature = "dealer")]
    pub fn dealt(group: Arc<Group>, party: usize, seeds: Vec<u8>) -> Result<Store, Abort> {
        Store::new(group, party, seeds)
    }

    /// The group.
    pub fn group(&self) -> &Arc<Group> {
        &self.group
    }

    /// The number of the party that holds it.
    pub fn party(&self) -> usize {
        self.party
    }

    /// The holders of each seed, and the seeds.
    #[cfg(feature = "dealer")]
    pub fn held(&self) -> (&[u64], &[u8]) {
        (&self.held, &self.seeds)
    }

    /// The set seeds for the parties by place, in one pass over the seeds.
    fn set_seeds(&self, order: &[usize], me: usize) -> Result<Seeds, Abort> {
        let (row, g) = (&self.group.d.row, &self.group);
        let sets = seeds::sets(row.t, row.f, me);
        let all = (1u32 << row.t) - 1;
        let (mut index, mut groups) = (zeros(1 << row.t, 0u32)?, emptied!(space(sets.len())?));
        for a in 0..sets.len() {
            index[(all ^ sets[a]) as usize] = a as u32;
            groups.push(ramp::root(&g.sid, seeds::group(order, sets[a])));
        }
        for m in 0..self.held.len() {
            let mut inside = 0u32;
            for p in 0..row.t {
                inside |= u32::from(p != me && (self.held[m] >> order[p]) & 1 == 1) << p;
            }
            let seed = &self.seeds[32 * m..32 * m + 32];
            spread(seed, inside, me, (row.t - row.f - 1) as u32, &index, &mut groups);
        }
        let mut out = space(groups.len())?;
        for a in 0..sets.len() {
            let root = Zeroizing::new(groups[a].clone().digest64());
            out.push(seed_of(&g.kid, seeds::group(order, sets[a]), &root));
        }
        Seeds::new(order, row.f, me, out).ok_or(Abort::Refused)
    }

    /// Share and rest in each turn in which the place is active.
    fn turns_of(&self, order: &[usize], me: usize) -> Result<Vec<Option<Kept>>, Abort> {
        let (g, mut sets) = (&self.group, Vec::new());
        for turn in 0..g.plan.turns() {
            if g.slot(turn, me).is_some() {
                sets.push(names::group(order, &g.actives(turn)));
            }
        }
        let held = Held { sid: &g.sid, salt: &g.salt, groups: &self.held, seeds: &self.seeds };
        let drawn = g.laws.draw(&g.plan, held, self.party, &sets)?;
        if !drawn.good {
            return Err(Abort::Own);
        }
        let (mut turns, mut next) = (Vec::with_capacity(g.plan.turns()), 0);
        for turn in 0..g.plan.turns() {
            if g.slot(turn, me).is_some() {
                turns.push(Some(Kept::new(Turn::new(g, &drawn.shares[next].0, &drawn.shares[next].1)?)));
                next += 1;
            } else {
                turns.push(None);
            }
        }
        Ok(turns)
    }

    /// All that the party needs to take part in pools of a signer set. active names the active signers, and
    /// is empty only on a ramp with helpers online.
    pub fn key(&self, set: &[usize], active: &[usize]) -> Result<Key, Abort> {
        ct::wiped!(STACK, {
            let order = self.group.places(set, active)?;
            let place = names::place(&order, self.party).ok_or(Abort::Refused)?;
            let (turns, seeds) = (self.turns_of(&order, place)?, self.set_seeds(&order, place)?);
            let mut pairs = Vec::with_capacity(order.len());
            for p in 0..order.len() {
                pairs.push(self.links[order[p]]);
            }
            let (group, links) = (self.group.clone(), self.links.clone());
            let (set, active) = (set.to_vec(), active.to_vec());
            Ok(Key { group, set, active, order, place, seeds, pairs, links, turns })
        })
    }

    /// Approve from outside. The request names other holders as a group, and the reply holds one approval key for
    /// each, by rising number. The step keeps no state, and a repeat sends the same bytes.
    pub fn approve(&self, request: &[u8], approval: &Outside) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (g, me, mut r) = (&self.group, self.party, Reader::new(request));
            if approval.did[..] != g.did[..] {
                return Err(Abort::Refused);
            }
            if approval.kid[..] != g.kid[..] || approval.party != me || !g.plan.is_open() {
                return Err(Abort::Refused);
            }
            if g.plan.forms() != 0 {
                return Err(Abort::Refused);
            }
            let receivers = names::read_group(&mut r)?;
            r.done()?;
            if receivers == 0 || receivers & !g.plan.all() != 0 || (receivers >> me) & 1 == 1 {
                return Err(Abort::Refused);
            }
            let mu = mldsa::hash::mu(&g.public.tr, &approval.ctx, &approval.message).ok_or(Abort::Refused)?;
            let mut out = Vec::with_capacity(32 * receivers.count_ones() as usize);
            for i in 0..g.d.row.n {
                if (receivers >> i) & 1 == 1 {
                    out.extend_from_slice(&names::approval(&self.links[i], &g.kid, &mu, me, i));
                }
            }
            Ok(out)
        })
    }
}
