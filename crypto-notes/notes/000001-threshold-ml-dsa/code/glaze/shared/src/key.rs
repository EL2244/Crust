//! What all parties share about a key, what a party stores, and what it derives for one signer set.
pub mod bound;

use crate::Abort;
use crate::STACK;
use crate::hash::Digest;
use crate::hash::Seed;
use crate::memory::room;
use crate::memory::space;
use crate::memory::zeros;
use crate::nonce::Samplers;
use crate::params;
use crate::params::Derived;
use crate::params::K;
use crate::params::KAPPA;
use crate::params::L;
use crate::params::Row;
use crate::ramp;
use crate::ramp::GRID;
use crate::ramp::Long;
use crate::ramp::Noises;
use crate::ramp::Ramp;
use crate::seeds;
use crate::seeds::Seeds;
use crate::shape;
use crate::shape::Shape;
use crate::steer;
use crate::wire;
use crate::wire::Reader;
use glaze::fips::Public;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Poly;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a fraction, at 10 bits for each coefficient.
pub const FRACTION: usize = ramp::SIZE * GRID as usize / 8;
/// Bytes of an image, at 23 bits for each coefficient.
pub const IMAGE: usize = 256 * K * 23 / 8;

/// The inverse of a public x modulo q.
pub fn inverse(x: u32) -> u32 {
    let mut out = 1;
    for bit in (0..23).rev() {
        out = ring::mul(out, out);
        if ((ring::Q - 2) >> bit) & 1 == 1 {
            out = ring::mul(out, x);
        }
    }
    out
}

/// Reads an image, whose entries lie below q.
pub fn image(bytes: &[u8]) -> Result<Vec<Poly>, Abort> {
    let values = wire::unpack(bytes, 23, 256 * K)?;
    let mut out = vec![[0; 256]; K];
    for c in 0..256 * K {
        if values[c] >= ring::Q {
            return Err(Abort::Malformed);
        }
        out[c / 256][c % 256] = values[c];
    }
    Ok(out)
}

/// The record of a key: the digests did, sid and lst, the salt, rho, 2^10 times the fraction, and t.
pub fn record(names: [&Digest; 4], rho: &[u8; 32], fraction: &[u32], t: &[Poly]) -> Vec<u8> {
    let mut out = Vec::with_capacity(288 + FRACTION + IMAGE);
    out.extend_from_slice(names[0]);
    out.extend_from_slice(names[1]);
    out.extend_from_slice(names[2]);
    out.extend_from_slice(names[3]);
    rest_of_record(rho, fraction, t, out)
}

/// Appends all that follows the four names.
fn rest_of_record(rho: &[u8; 32], fraction: &[u32], t: &[Poly], mut out: Vec<u8>) -> Vec<u8> {
    out.extend_from_slice(rho);
    wire::pack(fraction, GRID, &mut out);
    for j in 0..K {
        wire::pack(&t[j], 23, &mut out);
    }
    out
}

/// The high and the low part of a polynomial of t.
fn split(t: &Poly, t1: &mut [i64; 256], t0: &mut [i64; 256]) {
    let (high, low) = mldsa::round::power2rounds(t);
    for i in 0..256 {
        t1[i] = high[i] as i64;
        t0[i] = low[i] as i64;
    }
}

/// The public key for rho and t.
fn public(rho: [u8; 32], t: &[Poly]) -> Public {
    let (mut t1, mut t0) = (vec![[0i64; 256]; K], vec![[0i64; 256]; K]);
    for j in 0..K {
        split(&t[j], &mut t1[j], &mut t0[j]);
    }
    Public::from_parts(params::FORMAT, rho, &t1, &t0)
}

/// The first part of a fraction, modulo q.
fn fraction(steps: &[u32]) -> Vec<Poly> {
    let (mut out, step) = (vec![[0; 256]; L], inverse(1 << GRID));
    for c in 0..256 * L {
        out[c / 256][c % 256] = ring::mul(steps[c], step);
    }
    out
}

/// The identifier of a key, which hashes its record.
pub fn kid(record: &[u8]) -> Digest {
    Xof::labelled(b"pingo/key-id").with(record).digest64()
}

/// What all parties and the coordinator share about a key. It comes from keygen::verify, on the kid that its caller gives.
#[non_exhaustive]
pub struct Group {
    /// The row and its numbers.
    pub d: Derived,
    /// The key's identifier, which hashes the record. The record names the description, and so the row.
    pub kid: Digest,
    /// The public key, with t0.
    pub public: Public,
    /// The first part of the fraction of the sum of all pieces, modulo q. The key is that sum less the fraction.
    pub fraction: Vec<Poly>,
    /// The tables of steering.
    pub steering: steer::Table,
    /// The samplers of the nonce.
    pub samplers: Samplers,
    /// The parameters of pieces and estimates.
    pub ramp: Ramp,
    /// The name of the run of key generation, which roots hash.
    pub sid: Digest,
    /// The salt under which pieces and noises expand.
    pub salt: Digest,
    /// The digest of the description, with which the record begins.
    pub did: Digest,
}

impl Group {
    /// Reads the record of a key on the description did, which lists this row. It tests no certificate.
    pub(crate) fn read(row: &Row, did: &Digest, record: &[u8]) -> Result<Group, Abort> {
        let mut r = Reader::new(record);
        let (named, sid) = (r.array::<64>()?, r.array::<64>()?);
        r.take(64)?;
        let (salt, rho) = (r.array::<64>()?, r.array::<32>()?);
        let steps = wire::unpack(r.take(FRACTION)?, GRID, ramp::SIZE)?;
        let t = image(r.take(IMAGE)?)?;
        r.done()?;
        if named != *did || params::row(row.t, row.n, row.active) != Some(*row) {
            return Err(Abort::Refused);
        }
        let (fraction, public) = (fraction(&steps), public(rho, &t));
        Ok(Group {
            d: params::derive(row),
            kid: kid(record),
            fraction,
            steering: steer::Table::new(&public, row.dev2),
            samplers: Samplers::new(row),
            ramp: Ramp::new(row).ok_or(Abort::Refused)?,
            sid,
            salt,
            did: named,
            public,
        })
    }

    /// Reads a record with no test of a certificate: for tests, and for crates that test one of their own.
    #[cfg(feature = "parts")]
    pub fn dealt(row: &Row, did: &Digest, record: &[u8]) -> Result<Group, Abort> {
        Group::read(row, did, record)
    }

    /// Whether the list holds T parties of the key in rising order.
    pub fn admits(&self, set: &[usize]) -> bool {
        let mut fine = set.len() == self.d.row.t;
        for i in 0..set.len() {
            fine &= set[i] < self.d.row.n && (i == 0 || set[i - 1] < set[i]);
        }
        fine
    }

    /// The parties that are active in a turn of a signer set, one bit for each.
    pub fn active(&self, set: &[usize], turn: usize) -> u64 {
        let places = self.d.row.actives(turn);
        let mut out = 0;
        for a in 0..places.len() {
            out |= 1 << set[places[a]];
        }
        out
    }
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
    /// From the share and the rest, both times the scale of the ramp. It runs the key check on the rest.
    pub(crate) fn new(g: &Group, share: &[[i64; 256]], rest: &[[i64; 256]]) -> Result<Turn, Abort> {
        ct::wiped!(STACK, {
            if share.len() != L + K || rest.len() != L + K {
                return Err(Abort::Malformed);
            }
            let scale = g.ramp.scale();
            let inverse = inverse(scale as u32);
            let shape = shape::shape(&g.d, rest, scale).map_err(|_| Abort::Own)?;
            let mut out = Turn { share: vec![[0; 256]; L], shape: Box::new(shape) };
            for j in 0..L {
                for i in 0..256 {
                    out.share[j][i] = ring::mul(ring::reduce_signed(share[j][i]), inverse);
                }
            }
            Ok(out)
        })
    }

    /// The same for a share and a rest from a dealer.
    #[cfg(feature = "parts")]
    pub fn dealt(g: &Group, share: &[[i64; 256]], rest: &[[i64; 256]]) -> Result<Turn, Abort> {
        Turn::new(g, share, rest)
    }

    /// The coefficients 0 to 127 of kappa.
    pub fn kappa_half(&self) -> [i64; KAPPA] {
        let mut out = [0; KAPPA];
        out.copy_from_slice(&self.shape.kappa[..KAPPA]);
        out
    }
}

/// What one signer holds for one signer set. It comes from Store::key.
#[non_exhaustive]
pub struct Key {
    pub(crate) group: Arc<Group>,
    pub(crate) set: Vec<usize>,
    pub(crate) place: usize,
    /// The seeds of the sets of f places.
    #[cfg(feature = "dealer")]
    pub seeds: Seeds,
    #[cfg(not(feature = "dealer"))]
    pub(crate) seeds: Seeds,
    /// The pair keys, by place. The own entry is the seed of the group that holds this signer alone.
    #[cfg(feature = "dealer")]
    pub pairs: Vec<Seed>,
    #[cfg(not(feature = "dealer"))]
    pub(crate) pairs: Vec<Seed>,
    /// For each turn, share and rest if this signer is active in it. With the box, an empty turn has no unset byte.
    #[cfg(feature = "dealer")]
    pub turns: Vec<Option<Box<Turn>>>,
    #[cfg(not(feature = "dealer"))]
    pub(crate) turns: Vec<Option<Box<Turn>>>,
}

impl Drop for Key {
    fn drop(&mut self) {
        self.pairs.zeroize();
    }
}

impl Key {
    /// From parts that a dealer made.
    #[cfg(feature = "dealer")]
    pub fn dealt(
        group: Arc<Group>,
        set: &[usize],
        place: usize,
        mut seeds: (Seeds, Zeroizing<Vec<Seed>>),
        mut dealt: Vec<Option<Turn>>,
    ) -> Key {
        let turns = dealt.drain(..).map(|turn| turn.map(Box::new)).collect();
        dealt.spare_capacity_mut().zeroize();
        let pairs = core::mem::take(&mut *seeds.1);
        Key { group, set: set.to_vec(), place, seeds: seeds.0, pairs, turns }
    }

    /// The group.
    pub fn group(&self) -> &Arc<Group> {
        &self.group
    }

    /// The signer set: T parties from 0 to N - 1, rising.
    pub fn set(&self) -> &[usize] {
        &self.set
    }

    /// This signer's place in it.
    pub fn place(&self) -> usize {
        self.place
    }

    /// The pair of this signer and the one at a place, as a group of parties.
    pub fn pair(&self, place: usize) -> u64 {
        (1 << self.set[self.place]) | (1 << self.set[place])
    }
}

/// The seeds that a party holds for a certified key, as keygen::load reads them from the string on disk.
pub struct Store {
    group: Arc<Group>,
    party: usize,
    /// The holders of each seed that it holds, in lexicographic order.
    held: Vec<u64>,
    seeds: Vec<u8>,
}

impl Drop for Store {
    fn drop(&mut self) {
        self.seeds.zeroize();
    }
}

/// The holder sets that include a party, in lexicographic order.
pub(crate) fn held(ramp: &Ramp, party: usize) -> Result<Vec<u64>, Abort> {
    let (all, mut out) = (ramp.holders()?, space(ramp.held())?);
    for m in 0..all.len() {
        if (all[m] >> party) & 1 == 1 {
            out.push(all[m]);
        }
    }
    Ok(out)
}

/// The root of a group, from the seeds that one of its members holds.
pub(crate) fn root(sid: &Digest, group: u64, held: &[u64], seeds: &[u8]) -> Zeroizing<Digest> {
    let mut x = ramp::root(sid, group);
    for m in 0..held.len() {
        if held[m] & group == group {
            x.absorb(&seeds[32 * m..32 * m + 32]);
        }
    }
    Zeroizing::new(x.digest64())
}

/// The noises of a party's groups, and whether all draws are good.
pub(crate) fn noises(
    ramp: &Ramp,
    names: [&Digest; 2],
    party: usize,
    held: &[u64],
    seeds: &[u8],
) -> Result<(Zeroizing<Noises>, bool), Abort> {
    noises_under(ramp, names[0], names[1], party, held, seeds)
}

fn noises_under(
    ramp: &Ramp,
    sid: &Digest,
    salt: &Digest,
    party: usize,
    held: &[u64],
    seeds: &[u8],
) -> Result<(Zeroizing<Noises>, bool), Abort> {
    let (groups, mut good) = (ramp.groups()?, true);
    let mut out: Zeroizing<Noises> = Zeroizing::new(space(groups.len())?);
    for m in 0..groups.len() {
        if (groups[m] >> party) & 1 == 1 {
            out.push((groups[m], zeros(L + K, [0; 256])?));
            let last = out.len() - 1;
            good &= ramp.noise(salt, groups[m], &root(sid, groups[m], held, seeds), &mut out[last].1);
        }
    }
    Ok((out, good))
}

/// The same, for crates that build on this one.
#[cfg(feature = "parts")]
pub fn noises_of(
    ramp: &Ramp,
    names: [&Digest; 2],
    party: usize,
    held: &[u64],
    seeds: &[u8],
) -> Result<(Zeroizing<Noises>, bool), Abort> {
    noises(ramp, names, party, held, seeds)
}

/// The seed of a group for signing, from the hash behind its root.
fn seed_of(kid: &Digest, group: u64, root: Xof) -> Seed {
    let root = Zeroizing::new(root.digest64());
    Xof::labelled(b"pingo/key-sigma").with(kid).with(&group.to_le_bytes()).with(&root[..]).digest32()
}

/// Pieces that one pass holds at a time.
const CHUNK: usize = 32;

impl Store {
    /// For a party from 0 to N - 1, from its seeds, 32 bytes each in lexicographic order of their holders, as key generation left them.
    pub(crate) fn new(group: Arc<Group>, party: usize, seeds: Vec<u8>) -> Result<Store, Abort> {
        let mut out = Store { group, party, held: Vec::new(), seeds };
        if party >= out.group.d.row.n {
            return Err(Abort::Refused);
        }
        out.held = held(&out.group.ramp, party)?;
        if out.seeds.len() == 32 * out.held.len() { Ok(out) } else { Err(Abort::Malformed) }
    }

    /// The same for seeds from a dealer.
    #[cfg(feature = "parts")]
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

    /// The seeds.
    #[cfg(feature = "parts")]
    pub fn bytes(&self) -> &[u8] {
        &self.seeds
    }

    /// The holders of each seed.
    #[cfg(feature = "parts")]
    pub fn held(&self) -> &[u64] {
        &self.held
    }

    fn place(&self, set: &[usize]) -> Result<usize, Abort> {
        for p in 0..set.len() {
            if set[p] == self.party && self.group.admits(set) {
                return Ok(p);
            }
        }
        Err(Abort::Refused)
    }

    /// The set seeds and the pair keys for a signer set, with the party's own seed at its place, in one pass over the
    /// seeds.
    fn seeds_of(&self, set: &[usize]) -> Result<(Seeds, Zeroizing<Vec<Seed>>), Abort> {
        ct::wiped!(STACK, {
            let (me, row, kid, sid) = (self.place(set)?, &self.group.d.row, &self.group.kid, &self.group.sid);
            let sets = seeds::sets(row.t, row.f, me);
            let all = (1u32 << row.t) - 1;
            let mut index = zeros(1 << row.t, 0u32)?;
            let (mut groups, mut pairs) = (space(sets.len())?, space(row.t)?);
            for a in 0..sets.len() {
                index[(all ^ sets[a]) as usize] = a as u32;
                groups.push(ramp::root(sid, seeds::group(set, sets[a])));
            }
            for p in 0..row.t {
                pairs.push(ramp::root(sid, (1 << self.party) | (1 << set[p])));
            }
            for m in 0..self.held.len() {
                let seed = &self.seeds[32 * m..32 * m + 32];
                let mut inside = 0u32;
                for p in 0..row.t {
                    if (self.held[m] >> set[p]) & 1 == 1 {
                        inside |= u32::from(p != me) << p;
                        pairs[p].absorb(seed);
                    }
                }
                // Each choice of T - f - 1 other holders among the signers names a group.
                let want = (row.t - row.f - 1) as u32;
                let mut some = if inside.count_ones() >= want { inside } else { 0 };
                while some != 0 {
                    if some.count_ones() == want {
                        groups[index[(some | 1 << me) as usize] as usize].absorb(seed);
                    }
                    some = (some - 1) & inside;
                }
            }
            let mut of_sets = space(groups.len())?;
            let mut of_pairs = Zeroizing::new(Vec::with_capacity(row.t));
            for a in 0..sets.len() {
                of_sets.push(seed_of(kid, seeds::group(set, sets[a]), groups[a].clone()));
            }
            for p in 0..row.t {
                of_pairs.push(seed_of(kid, (1 << self.party) | (1 << set[p]), pairs[p].clone()));
            }
            Ok((Seeds::new(set, row.f, me, of_sets).ok_or(Abort::Refused)?, of_pairs))
        })
    }

    /// The share and the rest times D in each listed set of T' parties, in one pass over the pieces, which it does not
    /// keep.
    fn shares_in(&self, list: &[u64]) -> Result<Vec<Zeroizing<(Long, Long)>>, Abort> {
        ct::wiped!(STACK, {
            let g = &self.group;
            for a in 0..list.len() {
                let inside = list[a] >> g.d.row.n == 0 && (list[a] >> self.party) & 1 == 1;
                if !inside || list[a].count_ones() as usize != g.d.row.active {
                    return Err(Abort::Refused);
                }
            }
            let width = g.ramp.width();
            let mut sums = room(list.len() * width, 0i64)?;
            let (mut pieces, mut lanes) = (room(CHUNK * (L + K), [0i32; 256])?, g.ramp.lanes()?);
            let (noises, mut good) = noises(&g.ramp, [&g.sid, &g.salt], self.party, &self.held, &self.seeds)?;
            for from in (0..self.held.len()).step_by(CHUNK) {
                let to = self.held.len().min(from + CHUNK);
                good &= g.ramp.pieces(
                    &g.sid,
                    &g.salt,
                    &self.held[from..to],
                    &self.seeds[32 * from..32 * to],
                    &mut lanes,
                    &mut pieces,
                );
                g.ramp.add_pieces(list, &self.held[from..to], &pieces, &mut sums);
            }
            if !good {
                return Err(Abort::Own);
            }
            let mut out = Vec::with_capacity(list.len());
            for a in 0..list.len() {
                out.push(g.ramp.finish(self.party, list[a], &sums[a * width..(a + 1) * width], &noises));
            }
            Ok(out)
        })
    }

    /// The set seeds, the pair keys and the own seed, for tests.
    #[cfg(feature = "dealer")]
    pub fn group_seeds(&self, set: &[usize]) -> Result<(Seeds, Zeroizing<Vec<Seed>>), Abort> {
        self.seeds_of(set)
    }

    /// The shares and rests in the listed sets.
    #[cfg(feature = "parts")]
    pub fn shares(&self, list: &[u64]) -> Result<Vec<Zeroizing<(Long, Long)>>, Abort> {
        self.shares_in(list)
    }

    /// The active sets that hold this party, by turn.
    fn own_sets(&self, set: &[usize]) -> Vec<u64> {
        let (g, mut list) = (&self.group, Vec::new());
        for turn in 0..g.d.row.turns() {
            if (g.active(set, turn) >> self.party) & 1 == 1 {
                list.push(g.active(set, turn));
            }
        }
        list
    }

    /// What the party holds in each turn, from its shares in these sets.
    fn turns_of(
        &self,
        set: &[usize],
        shares: &[Zeroizing<(Long, Long)>],
    ) -> Result<Vec<Option<Box<Turn>>>, Abort> {
        let g = &self.group;
        let (mut turns, mut next) = (Vec::with_capacity(g.d.row.turns()), 0);
        for turn in 0..g.d.row.turns() {
            if (g.active(set, turn) >> self.party) & 1 == 1 {
                turns.push(Some(Box::new(Turn::new(g, &shares[next].0, &shares[next].1)?)));
                next += 1;
            } else {
                turns.push(None);
            }
        }
        Ok(turns)
    }

    /// All that the party needs to sign in a signer set.
    pub fn key(&self, set: &[usize]) -> Result<Key, Abort> {
        ct::wiped!(STACK, {
            let (place, g) = (self.place(set)?, &self.group);
            let shares = self.shares_in(&self.own_sets(set))?;
            let turns = self.turns_of(set, &shares)?;
            let (seeds, mut pairs) = self.seeds_of(set)?;
            let pairs = core::mem::take(&mut *pairs);
            Ok(Key { group: g.clone(), set: set.to_vec(), place, seeds, pairs, turns })
        })
    }
}
