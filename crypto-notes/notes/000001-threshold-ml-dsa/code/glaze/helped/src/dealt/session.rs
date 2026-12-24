//! A signer's steps on dealt masks. A pool makes a name, coins, roots, a toss and a link, then serves its blocks. A step
//! of the pool uses the pool's state up, and a step of a block that of the block, whatever the result. A request for
//! no block of a ready pool, or an approval for another description, key, set or party, changes nothing.
mod block;

use super::attempt;
use super::attempt::Fixed;
use super::deal::Deal;
use super::deal::Drafts;
use super::deal::Made;
use super::deal::Points;
use super::engine::Engine;
use super::engine::Next;
use super::engine::Parts;
use super::engine::Passed;
use super::fp;
use super::fp::Ext;
use super::fp::Fp;
use super::gf::Big;
use super::link;
use super::names as own;
use super::relation;
use crate::Abort;
use crate::Layout;
use crate::STACK;
use crate::key::dealt::Key;
use block::Block;
use block::Early;
use core::mem::replace;
use glaze::draw::Draw;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::hash::number;
use pingo::memory::Wiped;
use pingo::names;
use pingo::params::KAPPA;
use pingo::params::MOST_ATTEMPTS;
use pingo::params::SCORE_BITS;
use pingo::tree;
use pingo::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What a pool holds from its roots on.
struct Rooted {
    pid: Digest,
    /// Coins, own bits and the points of all owned bits.
    passed: Passed,
    blocks: Vec<Block>,
    /// What all read of the messages of Roots, by place. Before the toss it holds the own one alone.
    common: Vec<Vec<u8>>,
    /// This signer's points of kappa and of the twins, by place. Before the toss it holds the own ones alone.
    pooled: Vec<Vec<Fp>>,
    /// For each block, its drafts in the deals of the other signers, if they were formed ahead.
    ahead: Vec<Vec<Drafts>>,
}

/// It drops its parts, which wipe their secrets. Only a list that is emptied first wipes its unused bytes too.
impl Zeroize for Block {
    fn zeroize(&mut self) {
        *self = Block::Used;
    }
}

impl Drop for Rooted {
    fn drop(&mut self) {
        self.pooled.zeroize();
        self.blocks.clear();
        self.blocks.zeroize();
    }
}

/// What a ready pool adds.
struct Ready {
    tr: Digest,
    linked: Digest,
    /// Its points of the two pool values.
    values: Zeroizing<(Ext, Big)>,
}

/// The same as a pool holds it. Its padding keeps old bytes of the stack, so the whole box is wiped.
type Kept = Wiped<Ready>;

/// What a signer keeps of its link.
struct Linked {
    tr: Digest,
    message: Vec<u8>,
    points: Zeroizing<Vec<Fp>>,
}

#[allow(clippy::large_enum_variant)]
enum Stage {
    Named {
        request: Vec<u8>,
        fresh: Seed,
    },
    #[cfg(feature = "dealer")]
    Listed(Digest),
    Coins(Digest, Engine),
    Rooted(Rooted, Box<Zeroizing<Seed>>),
    Tossed(Rooted, Digest),
    Linked(Rooted, Box<Linked>),
    Ready(Rooted, Kept),
    Ended,
}

/// The box of the stage. The smaller stages leave unset bytes, which a move of the pool would copy, so it is wiped whole.
type Room = Wiped<Stage>;

/// One signer's pool.
pub struct Pool {
    key: Arc<Key>,
    layout: Layout,
    stage: Room,
    #[cfg(feature = "lab")]
    cheat: super::lab::Cheat,
}

/// The private draws of a step of a block. They read the signer's own seed.
fn draws(key: &Key, pid: &Digest, b: usize, step: u8, fresh: &Seed) -> Draw {
    let (own, party) = (key.groups.pair(key.party()).0, key.party());
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], fresh])
}

/// The private draws of a step of the pool, which name no block.
fn pool_draws(key: &Key, pid: &Digest, step: u8, fresh: &Seed) -> Draw {
    let (own, party) = (key.groups.pair(key.party()).0, key.party());
    Draw::new("pingo/draw", &[own, pid, &number(party), &[step], fresh])
}

/// The direction, its rounding, the limbs and the salt of each attempt of a block, from the block's seed.
fn fix(key: &Key, pid: &Digest, b: usize, seed: &Seed, count: usize) -> (Vec<Fixed>, Zeroizing<Vec<Seed>>) {
    let mut r = draws(key, pid, b, 4, seed);
    let (mut fixed, mut salts) = (Vec::with_capacity(count), Zeroizing::new(Vec::with_capacity(count)));
    for _ in 0..count {
        fixed.push(attempt::fix(&mut r));
        salts.push(r.key());
    }
    (fixed, salts)
}

fn parts(key: &Key) -> Parts<'_> {
    Parts { d: &key.group.d, keys: &key.groups }
}

/// The place of the first twin among the owned bits.
fn first_twin(layout: Layout) -> usize {
    SCORE_BITS * layout.count()
}

/// Wipes the masks and twins of a block that is used up, with the points of those of all signers.
fn forget(pool: &mut Rooted, layout: Layout, b: usize) {
    let (each, twins) = (SCORE_BITS * layout.attempts, first_twin(layout) + SCORE_BITS * b);
    pool.passed.own[each * b..each * (b + 1)].zeroize();
    pool.passed.own[twins..twins + SCORE_BITS].zeroize();
    for p in 0..pool.pooled.len() {
        pool.passed.points[p][each * b..each * (b + 1)].zeroize();
        pool.passed.points[p][twins..twins + SCORE_BITS].zeroize();
        pool.pooled[p][KAPPA + SCORE_BITS * b..KAPPA + SCORE_BITS * (b + 1)].zeroize();
    }
}

/// Reads what all read of the message of another signer, and the part of its deal for this one.
fn read_dealt(deal: &Deal, len: usize, me: usize, r: &mut Reader) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    let common = r.take(len)?.to_vec();
    Ok((common, r.take(deal.part_len(me))?.to_vec()))
}

/// The digest at a place of a message.
fn digest_at(bytes: &[u8], at: usize) -> Digest {
    let mut out = [0u8; 64];
    out.copy_from_slice(&bytes[at..at + 64]);
    out
}

/// The masked kappa and twins in a message of Roots.
fn pooled_bytes(layout: Layout, common: &[u8]) -> &[u8] {
    &common[64 * layout.blocks + 64..common.len() - 64]
}

/// Adds masked values to the points of their masks.
fn unmask(masked: &[Fp], masks: &[Fp]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(masked.len());
    for i in 0..masked.len() {
        out.push(masked[i] + masks[i]);
    }
    out
}

/// The points of this signer in a deal of another one, after test (T1).
fn points(key: &Key, deal: &Deal, root: &Digest, part: &[u8]) -> Result<Points, Abort> {
    deal.points(deal.drafts(&key.groups), root, part)
}

impl Pool {
    /// Name, with test (C1). The request names all holders, the blocks and the attempts of a block. The reply is a hash of 64 fresh
    /// secret bytes. The caller names the most blocks, and the most attempts of a block, that it allows.
    pub fn name(
        key: Arc<Key>,
        request: &[u8],
        most: Layout,
        fresh: &[u8; 64],
    ) -> Result<(Pool, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let mut r = Reader::new(request);
            r.take(2 * key.group.d.row.t)?;
            let layout = Layout { blocks: r.number()?, attempts: r.number()? };
            r.done()?;
            let count = layout.blocks * layout.attempts;
            if request != own::request(&key.group, layout)
                || count == 0
                || count > MOST_ATTEMPTS
                || layout.blocks > most.blocks
                || layout.attempts > most.attempts
            {
                return Err(Abort::Refused);
            }
            let fresh = ct::open(pingo::hash::bytes::<32>("pingo/fresh", &[fresh]));
            let pool = Pool {
                key,
                layout,
                stage: Room::new(Stage::Named { request: request.to_vec(), fresh }),
                #[cfg(feature = "lab")]
                cheat: Default::default(),
            };
            Ok((pool, fresh.to_vec()))
        })
    }

    /// The name of the pool, from the list of fresh bytes, which must hold this signer's at its place (C2).
    fn listed(&mut self, list: &[u8]) -> Result<Digest, Abort> {
        let Stage::Named { request, fresh } = replace(&mut *self.stage, Stage::Ended) else {
            return Err(Abort::Refused);
        };
        let at = 32 * self.key.party();
        if list.len() != 32 * self.key.group.d.row.t {
            return Err(Abort::Malformed);
        }
        if list[at..at + 32] != fresh[..] {
            return Err(Abort::Refused);
        }
        Ok(names::pool(&self.key.group.kid, &request, list))
    }

    /// Coins begins. The request is the list of all fresh bytes, and the reply the engine's first message.
    pub fn start(&mut self, list: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let pid = self.listed(list)?;
            let (engine, out) = Engine::start(parts(&self.key), &pid, self.layout);
            *self.stage = Stage::Coins(pid, engine);
            Ok(out)
        })
    }

    /// Whether the engine has sent its last message, so that the next reply goes to roots and not to coins.
    pub fn roots_due(&self) -> bool {
        matches!(&*self.stage, Stage::Coins(_, engine) if engine.at_last())
    }

    /// Coins goes on with a reply of the engine, any but the last. The first call draws its note on the 32
    /// fresh bytes, and later calls do not use theirs.
    pub fn coins(&mut self, reply: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Coins(pid, engine) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if engine.at_last() {
                return Err(Abort::Refused);
            }
            let note = Zeroizing::new(pool_draws(&self.key, &pid, 11, fresh).key());
            let Next::Send(engine, out) = engine.step(parts(&self.key), reply, &note)? else {
                return Err(Abort::Refused);
            };
            *self.stage = Stage::Coins(pid, engine);
            Ok(out)
        })
    }

    /// Roots. The request is the engine's last reply, on which the signer must pass. fresh holds the bytes behind the
    /// seeds of blocks, and opening those behind its part of the toss.
    pub fn roots(&mut self, reply: &[u8], fresh: &Seed, opening: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Coins(pid, engine) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if !engine.at_last() {
                return Err(Abort::Refused);
            }
            let Next::Pass(passed) = engine.step(parts(&self.key), reply, &[0; 32])? else {
                return Err(Abort::Refused);
            };
            Ok(self.plant(pid, passed, fresh, opening))
        })
    }

    /// The message of Roots: roots of blocks, root of the pool's deal, masked values, digest and listing.
    fn plant(&mut self, pid: Digest, passed: Passed, fresh: &Seed, opening: &Seed) -> Vec<u8> {
        let (key, layout, me) = (&*self.key, self.layout, self.key.party());
        let opening = Box::new(Zeroizing::new(pool_draws(key, &pid, 10, opening).key()));
        let (mut out, mut blocks) = (Vec::new(), Vec::with_capacity(layout.blocks));
        for b in 0..layout.blocks {
            blocks.push(self.root(&pid, b, fresh, &mut out));
        }
        let made = own::pool_deal(&key.group, &pid, layout, me).make(&key.groups);
        let masked = self.mask_pool(&passed, &made);
        out.extend_from_slice(&made.root);
        for i in 0..masked.len() {
            masked[i].encode(&mut out);
        }
        out.extend_from_slice(&ct::open(own::sealed(&pid, me, &opening[..])));
        ct::open_slice(&out);
        let (common, pooled) = (vec![out.clone()], vec![unmask(&masked, &made.own)]);
        out.extend_from_slice(&made.listing);
        let mut ahead = Vec::with_capacity(layout.blocks);
        for _ in 0..layout.blocks {
            ahead.push(Vec::new());
        }
        let pool = Rooted { pid, passed, blocks, common, pooled, ahead };
        *self.stage = Stage::Rooted(pool, opening);
        out
    }

    /// kappa and all twins, less their masks.
    fn mask_pool(&self, passed: &Passed, made: &Made) -> Vec<Fp> {
        let (kappa, from) = (Zeroizing::new(self.key.turn.kappa_half()), first_twin(self.layout));
        let bits = self.twins(&passed.own[from..]);
        let mut out = Vec::with_capacity(made.zero.len());
        for i in 0..KAPPA {
            out.push(Fp::signed(kappa[i] as i128) - made.zero[i]);
        }
        for i in 0..bits.len() {
            out.push(Fp::small(bits[i] as u64) - made.zero[KAPPA + i]);
        }
        ct::open_slice(&out);
        out
    }

    /// The twins as this signer deals them modulo p.
    fn twins(&self, bits: &[u8]) -> Zeroizing<Vec<u8>> {
        #[cfg(feature = "lab")]
        return self.cheat.twins(bits);
        #[cfg(not(feature = "lab"))]
        Zeroizing::new(bits.to_vec())
    }

    /// The state of a block at Roots. It appends the root of the block.
    fn root(&self, pid: &Digest, b: usize, fresh: &Seed, out: &mut Vec<u8>) -> Block {
        let (key, layout, me) = (&*self.key, self.layout, self.key.party());
        let name = names::input(pid, &[b, me]);
        let made = own::block_deal(&key.group, pid, b, me).make(&key.groups);
        let seed = Box::new(Zeroizing::new(draws(key, pid, b, 3, fresh).key()));
        let (fixed, salts) = fix(key, pid, b, &seed, layout.attempts);
        #[cfg(feature = "lab")]
        let mut fixed = fixed;
        #[cfg(feature = "lab")]
        self.cheat.before_toss(&mut fixed);
        let mut leaves = Vec::with_capacity(layout.attempts);
        for k in 0..layout.attempts {
            let masked = relation::masked_leaf(&fixed[k], &made.zero);
            leaves.push(own::leaf(&name, k, &salts[k], &masked));
        }
        // A leaf is a salted digest, which a path may show.
        ct::open_slice(&leaves);
        let nodes = tree::build(&name, &leaves);
        out.extend_from_slice(&ct::open(own::block_root(&name, &nodes[1], &made.root)));
        Block::Rooted(Box::new(Early { seed, made, nodes }))
    }

    /// Toss, with (D1) and (T1). The request holds, for each other signer by place, what all read of its message of Roots and the part of
    /// its deal for this signer. The reply is the opening.
    pub fn toss(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Rooted(mut pool, opening) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let mut r = Reader::new(request);
            read_roots(&self.key, self.layout, &mut pool, &mut r)?;
            r.done()?;
            let lst = names::list(&pool.pid, &pool.common);
            *self.stage = Stage::Tossed(pool, lst);
            Ok(opening.to_vec())
        })
    }

    /// Link, with (D2) and (D3). The request lists all openings. The reply is the root of the link's deal, the proof and the listing.
    pub fn link(&mut self, openings: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Tossed(pool, lst) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let (key, layout, me) = (&*self.key, self.layout, self.key.party());
            if openings.len() != 32 * pool.common.len() {
                return Err(Abort::Malformed);
            }
            if !opened(&pool, openings) {
                return Err(Abort::Test);
            }
            let tr = own::turn(&lst, &pool.passed.coins, openings);
            let made = own::link_deal(&key.group, &pool.pid, layout, me).make(&key.groups);
            let mut draw = pool_draws(key, &pool.pid, 9, fresh);
            let kappa = Zeroizing::new(key.turn.kappa_half());
            let (sent, bits) =
                (pooled_bytes(layout, &pool.common[me]), self.twins(&pool.passed.own[first_twin(layout)..]));
            let st = link::Statement { tr: &tr, party: me, root: &made.root, pool: sent };
            let body = link::prove(st, &kappa, &bits, &made.zero, &mut draw)?;
            #[cfg(feature = "lab")]
            let own = (&*kappa, &pool.passed.own[first_twin(layout)..]);
            #[cfg(feature = "lab")]
            let body = self.cheat.link(st, own, &made.zero, &mut draw, body)?;
            let mut out = made.root.to_vec();
            out.extend_from_slice(&body);
            ct::open_slice(&out);
            let kept = Linked { tr, message: out.clone(), points: Zeroizing::new(made.own.clone()) };
            out.extend_from_slice(&made.listing);
            *self.stage = Stage::Linked(pool, Box::new(kept));
            Ok(out)
        })
    }

    /// Ready, with (D4) and (T1). The message holds, for each other signer by place, root and proof of its link and the part of its deal
    /// for this signer.
    pub fn ready(&mut self, message: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Stage::Linked(mut pool, kept) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let mut r = Reader::new(message);
            let (links, parts) = read_links(&self.key, self.layout, &pool, &kept, &mut r)?;
            r.done()?;
            let (linked, mut weights) = own::linked(&kept.tr, &links);
            let mut values = Zeroizing::new((Ext::ZERO, Big::ZERO));
            let mut bodies = Vec::with_capacity(links.len());
            weigh_links(self, &pool, &kept, (&links, &parts), &mut weights, &mut values.0, &mut bodies)?;
            let from = first_twin(self.layout);
            for p in 0..bodies.len() {
                let points = &pool.passed.points[p][from..];
                values.1 = values.1.plus(&link::small(&kept.tr, p, &bodies[p], points, &mut weights));
            }
            let spent = own::twins(self.layout);
            pool.passed.own[from + spent..].zeroize();
            for p in 0..pool.common.len() {
                pool.passed.points[p][from + spent..].zeroize();
                pool.pooled[p][KAPPA + spent..].zeroize();
                pool.common[p].truncate(64 * self.layout.blocks);
            }
            *self.stage = Stage::Ready(pool, Kept::new(Ready { tr: kept.tr, linked, values }));
            Ok(())
        })
    }
}

/// Reads the messages of Roots by place, with the own one among them, and takes the points of kappa and twins.
fn read_roots(key: &Key, layout: Layout, pool: &mut Rooted, r: &mut Reader) -> Result<(), Abort> {
    let (mine, mut points) = (pool.common.remove(0), Zeroizing::new(pool.pooled.remove(0)));
    for p in 0..key.group.d.row.t {
        if p == key.party() {
            pool.common.push(mine.clone());
            pool.pooled.push(core::mem::take(&mut *points));
        } else {
            read_root(key, layout, pool, p, r)?;
        }
    }
    Ok(())
}

/// The same for one other signer.
fn read_root(key: &Key, layout: Layout, pool: &mut Rooted, p: usize, r: &mut Reader) -> Result<(), Abort> {
    let deal = own::pool_deal(&key.group, &pool.pid, layout, p);
    let (common, part) = read_dealt(&deal, own::rooted_len(layout), key.party(), r)?;
    let masked = own::residues(pooled_bytes(layout, &common), own::pooled(layout))?;
    let masks = points(key, &deal, &digest_at(&common, 64 * layout.blocks), &part)?;
    pool.pooled.push(unmask(&masked, &masks.residues));
    pool.common.push(common);
    Ok(())
}

/// Whether each opening, the own one too, gives the digest at its place.
fn opened(pool: &Rooted, openings: &[u8]) -> bool {
    let mut fine = true;
    for p in 0..pool.common.len() {
        let listed = &pool.common[p][pool.common[p].len() - 64..];
        fine &= own::sealed(&pool.pid, p, &openings[32 * p..32 * p + 32])[..] == listed[..];
    }
    fine
}

/// The messages of Link by place, with the own one among them, and the parts.
fn read_links(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    kept: &Linked,
    r: &mut Reader,
) -> Result<(own::Each, own::Each), Abort> {
    let (mut links, mut parts) = (Vec::new(), Vec::new());
    for p in 0..key.group.d.row.t {
        let (link, part) = read_link(key, layout, pool, kept, p, r)?;
        links.push(link);
        parts.push(part);
    }
    Ok((links, parts))
}

fn read_link(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    kept: &Linked,
    p: usize,
    r: &mut Reader,
) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    if p == key.party() {
        return Ok((kept.message.clone(), Vec::new()));
    }
    read_dealt(&own::link_deal(&key.group, &pool.pid, layout, p), own::linked_len(layout), key.party(), r)
}

/// Adds the weighted points of the check values of all links.
fn weigh_links(
    s: &Pool,
    pool: &Rooted,
    kept: &Linked,
    (links, parts): (&[Vec<u8>], &[Vec<u8>]),
    weights: &mut mldsa::keccak::Stream,
    value: &mut Ext,
    bodies: &mut Vec<link::Body>,
) -> Result<(), Abort> {
    for p in 0..links.len() {
        let body = link::read(own::twins(s.layout), &links[p][64..])?;
        *value = *value + Ext::draw(weights) * link_point(s, pool, kept, p, &links[p], &parts[p], &body)?;
        bodies.push(body);
    }
    Ok(())
}

/// This signer's point of the check value of one link.
fn link_point(
    s: &Pool,
    pool: &Rooted,
    kept: &Linked,
    p: usize,
    link: &[u8],
    part: &[u8],
    body: &link::Body,
) -> Result<Ext, Abort> {
    let (key, root, sent) = (&*s.key, digest_at(link, 0), pooled_bytes(s.layout, &pool.common[p]));
    let (kappa, bits) = (&pool.pooled[p][..KAPPA], &pool.pooled[p][KAPPA..]);
    let st = link::Statement { tr: &kept.tr, party: p, root: &root, pool: sent };
    if p == key.party() {
        return Ok(link::point(st, body, &kept.points, kappa, bits));
    }
    let masks = points(key, &own::link_deal(&key.group, &pool.pid, s.layout, p), &root, part)?;
    Ok(link::point(st, body, &masks.residues, kappa, bits))
}

impl Pool {
    /// Work that a signer may do alone on a block before the message: its drafts in the deals of the other signers,
    /// which Answer then takes. It changes no message.
    pub fn ahead(&mut self, b: usize) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let key = &*self.key;
            let Stage::Ready(pool, _) = &mut *self.stage else { return Err(Abort::Refused) };
            if b >= pool.blocks.len() || matches!(pool.blocks[b], Block::Used) || !pool.ahead[b].is_empty() {
                return Err(Abort::Refused);
            }
            for p in 0..key.group.d.row.t {
                if p != key.party() {
                    let drafts = own::block_deal(&key.group, &pool.pid, b, p).drafts(&key.groups);
                    pool.ahead[b].push(drafts);
                }
            }
            Ok(())
        })
    }

    /// Uses a block up and wipes what it holds. The caller does so for each block that does not reach the end of
    /// Answer.
    pub fn close(&mut self, b: usize) {
        if let Stage::Ready(pool, _) = &mut *self.stage
            && b < pool.blocks.len()
        {
            pool.blocks[b] = Block::Used;
            pool.ahead[b].clear();
            forget(pool, self.layout, b);
        }
    }

    /// The bytes that a ready pool keeps before ahead and Commit, without the key.
    pub fn stored(&self) -> usize {
        let Stage::Ready(pool, _) = &*self.stage else { return 0 };
        // The boxes of the stage and of Ready each hold the head of a list too.
        let heads = 2 + pool.common.capacity() + pool.pooled.capacity() + pool.passed.points.capacity();
        let mut out = size_of::<Pool>() + size_of::<Stage>() + size_of::<Ready>();
        out += 2 * pool.passed.coins.masked.len() + pool.passed.own.len() + size_of::<Vec<u8>>() * heads;
        out += size_of::<Block>() * pool.blocks.capacity() + size_of::<Vec<Drafts>>() * pool.ahead.capacity();
        for p in 0..pool.common.len() {
            out += pool.common[p].capacity() + 16 * pool.pooled[p].len() + pool.passed.points[p].len();
        }
        for b in 0..pool.blocks.len() {
            if let Block::Rooted(e) = &pool.blocks[b] {
                let values = 16 * (e.made.zero.len() + e.made.own.len()) + e.made.own_small.capacity();
                out += size_of::<Early>() + 32 + values + e.made.listing.len() + 64 * e.nodes.len();
            }
        }
        out
    }
}

#[cfg(feature = "dealer")]
impl Pool {
    /// For coins from a dealer: takes the list of Name and gives the name of the pool.
    pub fn start_dealt(&mut self, list: &[u8]) -> Result<Digest, Abort> {
        let pid = self.listed(list)?;
        *self.stage = Stage::Listed(pid);
        Ok(pid)
    }

    /// What a ready pool holds: bits and points, the points modulo p, and the count of drafts of each block.
    #[allow(clippy::type_complexity)]
    pub fn living(&self) -> Option<(&Passed, &[Vec<Fp>], Vec<usize>)> {
        let Stage::Ready(pool, _) = &*self.stage else { return None };
        Some((&pool.passed, &pool.pooled, pool.ahead.iter().map(Vec::len).collect()))
    }

    /// Takes dealt coins, bits and points in place of the engine's, and gives the reply of Roots.
    pub fn coins_dealt(&mut self, passed: Passed, fresh: &Seed, opening: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            match replace(&mut *self.stage, Stage::Ended) {
                Stage::Listed(pid) => Ok(self.plant(pid, passed, fresh, opening)),
                _ => Err(Abort::Refused),
            }
        })
    }
}

#[cfg(feature = "lab")]
impl Pool {
    /// Makes this signer cheat.
    pub fn cheat(&mut self, cheat: super::lab::Cheat) {
        self.cheat = cheat;
    }

    /// For each attempt that was not void, the score that it sent less its true one.
    pub fn gains(&self) -> &[i64] {
        &self.cheat.gains
    }
}

/// Bytes of the two values toward one keeper.
const TOWARD: usize = fp::EXT_BYTES + super::gf::BYTES;
