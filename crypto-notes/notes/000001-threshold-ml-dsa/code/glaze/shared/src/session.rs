//! A signer's steps. A pool for one signer set makes a name, coins, roots and a toss, then serves its blocks.
//! A step of the pool uses the pool's state up, and a step of a block that of the block, whatever the result.
//! A request for no block of a ready pool, or an approval for another description, key, set or party, changes nothing.
pub(crate) mod bound;

use crate::Abort;
use crate::STACK;
use crate::engine::Coins;
use crate::engine::Engine;
use crate::engine::Layout;
use crate::engine::Next;
use crate::field::Fe;
use crate::hash::Digest;
use crate::hash::Seed;
use crate::hash::number;
use crate::key::Key;
use crate::key::Turn;
use crate::latent;
use crate::latent::Fixed;
use crate::memory::Wiped;
use crate::names;
use crate::names::CELL_BYTES;
use crate::names::HASH;
use crate::names::KAPPA_SIZES;
use crate::names::SD;
use crate::nonce;
use crate::params::DIM;
use crate::params::Derived;
use crate::params::FOLD;
use crate::params::KAPPA;
use crate::params::LEAF;
use crate::params::MOST_ATTEMPTS;
use crate::params::SCORE_BITS;
use crate::params::SIZES;
use crate::params::at;
use crate::params::centre;
use crate::relation;
use crate::relation::Statement;
use crate::relation::Witness;
use crate::score;
use crate::seeds;
use crate::seeds::Known;
use crate::seeds::Points;
use crate::steer;
use crate::steer::Pick;
use crate::stream;
use crate::tree;
use crate::wire;
use crate::wire::Reader;
use core::mem::replace;
use glaze::draw::Draw;
use glaze::latent::Latent;
use mldsa::ring;
use mldsa::ring::Poly;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

const KAPPA_MASK: &str = "pingo/kappa";
const EARLY: &str = "pingo/early";
const LATE: &str = "pingo/late";
const TOSS: &str = "pingo/toss";

/// What an active signer fixes for a block before the toss.
struct Early {
    /// The seed of the block, from which Commit draws directions and salts again.
    seed: Box<Zeroizing<Seed>>,
    mask: Known,
    nodes: Vec<Digest>,
}

/// What it draws at Commit.
struct Drawn {
    fixed: Vec<Fixed>,
    salts: Zeroizing<Vec<[u8; 32]>>,
    void: Vec<bool>,
    latents: Vec<Latent>,
    /// The first part of each nonce, modulo q.
    nonces: Vec<Zeroizing<Vec<Poly>>>,
    sums: Zeroizing<Vec<[u16; SCORE_BITS]>>,
    sd: Box<Zeroizing<[u8; SD]>>,
    cm: Digest,
}

/// What it binds at Reveal.
struct Bound {
    ct: Digest,
    mu: Digest,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

/// Its scores: for each attempt that is not void the pick and the score, and for each attempt the value sent.
struct Scored {
    picks: Vec<Option<Kept>>,
    scores: Zeroizing<Vec<i64>>,
    sent: Vec<u16>,
}

/// What it keeps from Prove to Answer.
struct Proved {
    ct: Digest,
    k: usize,
    pick: Kept,
    sent: u16,
    proof: Vec<u8>,
    shift: u64,
    matrix: Vec<i32>,
    early: Known,
    late: Known,
    nonce: Zeroizing<Vec<Poly>>,
}

/// The same as a block holds it. Its padding keeps old bytes of the stack, so the whole box is wiped.
type Held = Wiped<Proved>;

/// Each part has a box, so a slot takes at most 32 unused stack bytes to the heap, where the pool wipes them.
enum Block {
    Idle,
    Approved(Box<Digest>),
    Rooted(Box<Early>),
    Committed(Box<Early>, Box<Drawn>),
    Bound(Box<Early>, Box<Drawn>, Box<Bound>),
    Scored(Box<Early>, Box<Drawn>, Box<Digest>, Box<Scored>),
    Proved(Held),
    Used,
}

/// It drops its parts, which wipe their secrets. Only a list that is emptied first wipes its unused bytes too.
impl Zeroize for Block {
    fn zeroize(&mut self) {
        *self = Block::Used;
    }
}

/// What a pool holds from its roots on.
struct Rooted {
    pid: Digest,
    coins: Coins,
    /// This signer's points of kappa, by turn and by number among the active signers.
    kappa: Vec<Vec<Vec<Fe>>>,
    blocks: Vec<Block>,
    /// For each block, its points of the leaf masks of the other active signers, if they were computed ahead.
    ahead: Vec<Vec<Vec<Fe>>>,
}

impl Drop for Rooted {
    fn drop(&mut self) {
        self.ahead.zeroize();
        self.kappa.zeroize();
        self.blocks.clear();
        self.blocks.zeroize();
    }
}

/// What a ready pool adds.
struct Ready {
    tr: Digest,
    /// The root of each signer's blocks, by place.
    roots: Vec<Vec<Digest>>,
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
    Rooted(Rooted, Vec<u8>),
    Tossed {
        pool: Rooted,
        lst: Digest,
        point: Fe,
        roots: Vec<Vec<Digest>>,
    },
    Ready(Rooted, Ready),
    Ended,
}

/// What an application approved: one message, for one description, key, signer set and party. It comes from the
/// application's own record, and never from the pool that is to serve it.
pub struct Approval {
    /// The digest of the trusted description for whose parties the message was approved, and never that of a group,
    /// since a group can name the key of another.
    pub did: Digest,
    /// The key's identifier.
    pub kid: Digest,
    /// The signer set.
    pub set: Vec<usize>,
    /// The party for which it was given.
    pub party: usize,
    /// The context string.
    pub ctx: Vec<u8>,
    /// The message.
    pub message: Vec<u8>,
}

/// One signer's pool.
pub struct Pool {
    key: Arc<Key>,
    layout: Layout,
    /// The smaller stages leave unset bytes, which a move of the pool would copy, so the stage has a wiped box.
    stage: Wiped<Stage>,
    #[cfg(feature = "lab")]
    cheat: crate::lab::Cheat,
}

/// The private draws of a step. They read the signer's own seed, so bytes that can be guessed do not show them.
fn draws(key: &Key, pid: &Digest, b: usize, step: u8, fresh: &Seed) -> Draw {
    let (own, party) = (&key.pairs[key.place], key.set[key.place]);
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], fresh])
}

/// The direction, its rounding, u and the salt of each attempt of a block, from the block's seed.
fn fix(key: &Key, pid: &Digest, b: usize, seed: &Seed, count: usize) -> (Vec<Fixed>, Zeroizing<Vec<Seed>>) {
    let mut r = draws(key, pid, b, 4, seed);
    let (mut fixed, mut salts) = (Vec::with_capacity(count), Zeroizing::new(Vec::with_capacity(count)));
    for _ in 0..count {
        fixed.push(latent::fix(&mut r));
        salts.push(r.key());
    }
    (fixed, salts)
}

/// The masked direction and u of an attempt.
fn masked_leaf(f: &Fixed, mask: &Known) -> Zeroizing<Vec<i128>> {
    let mut out = Zeroizing::new(Vec::with_capacity(SIZES.len()));
    for i in 0..DIM {
        out.push(f.a[i] as i128 + mask.ints[i]);
    }
    out.push(f.u as i128 - centre(at::U) + mask.ints[at::U]);
    out
}

/// All masked entries of a proof.
fn masked_all(f: &Fixed, early: &Known, entries: &[i128], late: &Known) -> Zeroizing<Vec<i128>> {
    let mut masked = masked_leaf(f, early);
    for i in LEAF..SIZES.len() {
        masked.push(entries[i] - centre(i) + late.ints[i - LEAF]);
    }
    masked
}

/// The parties at a list of places.
fn parties(key: &Key, places: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(places.len());
    for a in 0..places.len() {
        out.push(key.set[places[a]]);
    }
    out
}

/// A pick as a block keeps it. With the box, an empty place of a list has no unset byte.
type Kept = Box<Pick>;

/// The pick of each attempt, and none for a void one.
fn steer_all(key: &Key, mu: &Digest, cells: &[[u16; 256]], void: &[bool]) -> Vec<Option<Kept>> {
    let mut out = Vec::with_capacity(void.len());
    for k in 0..void.len() {
        let mut pick =
            steer::steer(&key.group.steering, mu, &cells[6 * k..6 * k + 6], key.group.d.row.active);
        if void[k] {
            pick = None;
        }
        out.push(pick);
    }
    out
}

/// The masks of this signer's kappa in a turn.
fn kappa_known(key: &Key, pid: &Digest, turn: usize) -> Known {
    key.seeds.known(KAPPA_MASK, &names::input(pid, &[turn, key.set[key.place]]), &KAPPA_SIZES, 0)
}

/// The kappa itself.
fn own_kappa(key: &Key, turn: usize) -> Result<[i64; KAPPA], Abort> {
    Ok(turn_of(key, turn)?.kappa_half())
}

/// Its points of the masks of the signer at place p.
fn kappa_points(key: &Key, pid: &Digest, turn: usize, p: usize) -> Points {
    key.seeds.points(p, KAPPA_MASK, &names::input(pid, &[turn, key.set[p]]), &KAPPA_SIZES, 0)
}

/// The masks of its leaves in the block of this name.
fn early_known(key: &Key, name: &[u8]) -> Known {
    key.seeds.known(EARLY, name, &SIZES[..LEAF], 0)
}

/// Its point of the toss.
fn toss_point(key: &Key, lst: &Digest) -> Fe {
    key.seeds.common(TOSS, lst)
}

/// The gate of one signer for an active one, under their pair key. other is the place of the other end.
fn gate(key: &Key, other: usize, ct: &Digest, idle: usize, keeper: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    let input = names::input(ct, &[idle, keeper]);
    stream::one("pingo/gate", &key.pairs[other], key.pair(other), &input).squeeze(&mut out);
    out
}

fn turn_of(key: &Key, b: usize) -> Result<&Turn, Abort> {
    match &key.turns[b % key.group.d.row.turns()] {
        Some(turn) => Ok(turn),
        None => Err(Abort::Refused),
    }
}

impl Pool {
    /// Name. The request names the signer set, the blocks and the attempts of a block. The reply is a hash of 64
    /// fresh secret bytes. The caller names the most blocks, and the most attempts of a block, that it allows.
    /// Their product bounds the memory of the engine. Only its check refuses a shortfall, which else ends the process.
    pub fn name(
        key: Arc<Key>,
        request: &[u8],
        most: Layout,
        fresh: &[u8; 64],
    ) -> Result<(Pool, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let mut r = Reader::new(request);
            r.take(2 * key.set.len())?;
            let layout = Layout { blocks: r.number()?, attempts: r.number()? };
            r.done()?;
            let count = layout.blocks * layout.attempts;
            if request != names::request(&key.set, layout)
                || count == 0
                || count > MOST_ATTEMPTS
                || layout.blocks > most.blocks
                || layout.attempts > most.attempts
            {
                return Err(Abort::Refused);
            }
            let fresh = ct::open(crate::hash::bytes::<32>("pingo/fresh", &[fresh]));
            let pool = Pool {
                key,
                layout,
                stage: Wiped::new(Stage::Named { request: request.to_vec(), fresh }),
                #[cfg(feature = "lab")]
                cheat: Default::default(),
            };
            Ok((pool, fresh.to_vec()))
        })
    }

    /// The name of the pool, from the list of fresh bytes, which must hold this signer's at its place.
    fn listed(&mut self, list: &[u8]) -> Result<Digest, Abort> {
        let Stage::Named { request, fresh } = replace(&mut *self.stage, Stage::Ended) else {
            return Err(Abort::Refused);
        };
        let at = 32 * self.key.place;
        if list.len() != 32 * self.key.set.len() {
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
            let (engine, out) = Engine::start(&self.key, &pid, self.layout);
            *self.stage = Stage::Coins(pid, engine);
            Ok(out)
        })
    }

    /// Whether the engine has sent its last message, so that the next reply goes to roots and not to coins.
    pub fn roots_due(&self) -> bool {
        matches!(&*self.stage, Stage::Coins(_, engine) if engine.at_verdict())
    }

    /// Coins goes on with a reply of the engine, any but the last.
    pub fn coins(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Coins(pid, engine) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if engine.at_verdict() {
                return Err(Abort::Refused);
            }
            let Next::Send(engine, out) = engine.step(&self.key, reply)? else { return Err(Abort::Refused) };
            *self.stage = Stage::Coins(pid, engine);
            Ok(out)
        })
    }

    /// Roots. The request is the engine's last reply, on which the signer must pass. The reply is the masked kappa of
    /// each turn and the root of each block in which this signer is active.
    pub fn roots(&mut self, reply: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Coins(pid, engine) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if !engine.at_verdict() {
                return Err(Abort::Refused);
            }
            let Next::Pass(coins) = engine.step(&self.key, reply)? else { return Err(Abort::Refused) };
            self.plant(pid, coins, fresh)
        })
    }

    /// The message of Roots, on the coins of the pool.
    fn plant(&mut self, pid: Digest, coins: Coins, fresh: &Seed) -> Result<Vec<u8>, Abort> {
        let (key, layout) = (&*self.key, self.layout);
        let d = &key.group.d;
        let mut out = Vec::with_capacity(names::roots_len(d, layout, key.place));
        let mut kappa = Zeroizing::new(vec![vec![Vec::new(); d.row.active]; names::turns(&d.row, layout)]);
        self.mask_all(&pid, &mut kappa, &mut out)?;
        let mut blocks = Vec::with_capacity(layout.blocks);
        for b in 0..layout.blocks {
            blocks.push(self.root(&pid, b, fresh, &mut out));
        }
        let (kappa, ahead) = (core::mem::take(&mut *kappa), vec![Vec::new(); layout.blocks]);
        *self.stage = Stage::Rooted(Rooted { pid, coins, kappa, blocks, ahead }, out.clone());
        Ok(out)
    }

    /// Appends the masked kappa of each turn in which this signer is active, and keeps its points.
    fn mask_all(&self, pid: &Digest, kappa: &mut [Vec<Vec<Fe>>], out: &mut Vec<u8>) -> Result<(), Abort> {
        for turn in 0..kappa.len() {
            if let Some(slot) = names::slot(&self.key.group.d.row, turn, self.key.place) {
                kappa[turn][slot] = self.mask_kappa(pid, turn, out)?;
            }
        }
        Ok(())
    }

    /// The same for one turn.
    fn mask_kappa(&self, pid: &Digest, turn: usize, out: &mut Vec<u8>) -> Result<Vec<Fe>, Abort> {
        let key = &*self.key;
        let d = &key.group.d;
        let mask = kappa_known(key, pid, turn);
        let own = Zeroizing::new(own_kappa(key, turn)?);
        let mut masked = Zeroizing::new(Vec::with_capacity(own.len()));
        for i in 0..own.len() {
            masked.push(own[i] as i128 + mask.ints[i]);
        }
        #[cfg(feature = "lab")]
        self.cheat.lengthen(&mut masked);
        if !ct::open(wire::masked_fit(&masked, &KAPPA_SIZES, d.extra)) {
            return Err(Abort::Own);
        }
        ct::open_slice(&masked);
        wire::pack_masked(&masked, &KAPPA_SIZES, d.extra, out);
        let mut points = Vec::with_capacity(own.len());
        for i in 0..own.len() {
            points.push(Fe::signed(masked[i]) - mask.points.ints[i]);
        }
        Ok(points)
    }

    /// The state of a block at Roots. An active signer appends the root of its tree.
    fn root(&self, pid: &Digest, b: usize, fresh: &Seed, out: &mut Vec<u8>) -> Block {
        let (key, layout) = (&*self.key, self.layout);
        let (d, party) = (&key.group.d, key.set[key.place]);
        if names::slot(&d.row, b % d.row.turns(), key.place).is_none() {
            return Block::Idle;
        }
        let name = names::input(pid, &[b, party]);
        let mask = early_known(key, &name);
        let seed = Box::new(Zeroizing::new(draws(key, pid, b, 3, fresh).key()));
        let (fixed, salts) = fix(key, pid, b, &seed, layout.attempts);
        #[cfg(feature = "lab")]
        let fixed = self.cheat.before_toss(fixed);
        let mut leaves = Vec::with_capacity(layout.attempts);
        for k in 0..layout.attempts {
            leaves.push(names::leaf(&name, k, &salts[k], &masked_leaf(&fixed[k], &mask)));
        }
        // A leaf is a salted digest, which a path may show.
        ct::open_slice(&leaves);
        let nodes = tree::build(&name, &leaves);
        out.extend_from_slice(&nodes[1]);
        Block::Rooted(Box::new(Early { seed, mask, nodes }))
    }

    /// Toss. The request holds the messages of Roots of the other signers, by place. The reply is this signer's
    /// point of the toss.
    pub fn toss(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Rooted(mut pool, own) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let (key, layout) = (&*self.key, self.layout);
            let d = &key.group.d;
            let mut r = Reader::new(request);
            let (messages, mut roots) = read_all(key, layout, &own, &mut r)?;
            r.done()?;
            let lst = names::list(&pool.pid, &messages);
            for turn in 0..pool.kappa.len() {
                let actives = d.row.actives(turn);
                for a in 0..actives.len() {
                    let p = actives[a];
                    if p != key.place {
                        pool.kappa[turn][a] = unmask_kappa(key, &pool.pid, turn, p, &roots[p].kappa[turn]);
                    }
                }
            }
            let point = ct::open(toss_point(key, &lst));
            let mut kept = Vec::with_capacity(d.row.t);
            for p in 0..d.row.t {
                kept.push(core::mem::take(&mut roots[p].roots));
            }
            *self.stage = Stage::Tossed { pool, lst, point, roots: kept };
            Ok(point.encode().to_vec())
        })
    }

    /// Ready. The message holds the f + 1 coefficients of a polynomial, from the lowest, which must pass through
    /// this signer's point.
    pub fn ready(&mut self, coefficients: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Stage::Tossed { pool, lst, point, roots } = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let mut r = Reader::new(coefficients);
            let value = read_value(&self.key, &mut r)?;
            r.done()?;
            if value != point {
                return Err(Abort::Test);
            }
            let tr = names::turn(&lst, &pool.coins, coefficients);
            *self.stage = Stage::Ready(pool, Ready { tr, roots });
            Ok(())
        })
    }
}

/// The messages of Roots by place, with the own one among them, and what each holds.
fn read_all(
    key: &Key,
    layout: Layout,
    own: &[u8],
    r: &mut Reader,
) -> Result<(Vec<Vec<u8>>, Vec<names::Roots>), Abort> {
    let d = &key.group.d;
    let (mut messages, mut roots) = (Vec::with_capacity(d.row.t), Vec::with_capacity(d.row.t));
    for p in 0..d.row.t {
        messages.push(read_other(p == key.place, own, r, names::roots_len(d, layout, p))?);
        roots.push(names::read_roots(d, layout, p, &messages[p])?);
    }
    Ok((messages, roots))
}

/// The own bytes, or the next len bytes of a request.
fn read_other(mine: bool, own: &[u8], r: &mut Reader, len: usize) -> Result<Vec<u8>, Abort> {
    if mine { Ok(own.to_vec()) } else { Ok(r.take(len)?.to_vec()) }
}

/// This signer's points of the kappa of the signer at place p, from its masked values.
fn unmask_kappa(key: &Key, pid: &Digest, turn: usize, p: usize, masked: &[i128]) -> Vec<Fe> {
    let mask = kappa_points(key, pid, turn, p);
    let mut out = Vec::with_capacity(mask.ints.len());
    for i in 0..mask.ints.len() {
        out.push(Fe::signed(masked[i]) - mask.ints[i]);
    }
    out
}

/// Reads f + 1 coefficients, and gives the value of their polynomial at this signer's point.
fn read_value(key: &Key, r: &mut Reader) -> Result<Fe, Abort> {
    let (x, mut power, mut value) = (Fe::small(key.place as u64 + 1), Fe::ONE, Fe::ZERO);
    for _ in 0..key.group.d.row.f + 1 {
        value = value + r.field()? * power;
        power = power * x;
    }
    Ok(value)
}

/// This signer's points of the leaf masks of the signer at place p, or none for its own place.
fn early_points(key: &Key, pid: &Digest, b: usize, p: usize) -> Vec<Fe> {
    let mut points = Vec::new();
    if p != key.place {
        let name = names::input(pid, &[b, key.set[p]]);
        let mut mask = key.seeds.points(p, EARLY, &name, &SIZES[..LEAF], 0);
        core::mem::swap(&mut points, &mut mask.ints);
    }
    points
}

impl Pool {
    /// Work that a signer may do alone on a block before the message: its points of the leaf masks of the other active
    /// signers, which Answer then takes. It changes no message.
    pub fn ahead(&mut self, b: usize) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let key = &*self.key;
            let Stage::Ready(pool, _) = &mut *self.stage else { return Err(Abort::Refused) };
            if b >= pool.blocks.len() || matches!(pool.blocks[b], Block::Used) || !pool.ahead[b].is_empty() {
                return Err(Abort::Refused);
            }
            let actives = key.group.d.row.actives(b % key.group.d.row.turns());
            for a in 0..actives.len() {
                let points = early_points(key, &pool.pid, b, actives[a]);
                pool.ahead[b].push(points);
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
            pool.ahead[b].zeroize();
        }
    }

    /// The bytes that a ready pool keeps before ahead and Commit, without the key: names, coins, points of kappa, roots
    /// and the slot of each block, and for each own block its seed, masks and tree.
    pub fn stored(&self) -> usize {
        let Stage::Ready(pool, ready) = &*self.stage else { return 0 };
        let mut out = size_of::<Pool>() + size_of::<(Vec<Stage>, Stage)>() + 2 * pool.coins.masked.len();
        for turn in 0..pool.kappa.len() {
            out += size_of::<Vec<Vec<Fe>>>();
            for a in 0..pool.kappa[turn].len() {
                out += size_of::<Vec<Fe>>() + 32 * pool.kappa[turn][a].len();
            }
        }
        for p in 0..ready.roots.len() {
            out += size_of::<Vec<Digest>>() + 64 * ready.roots[p].len();
        }
        for b in 0..pool.blocks.len() {
            out += size_of::<Block>() + size_of::<Vec<Vec<Fe>>>();
            if let Block::Rooted(e) = &pool.blocks[b] {
                out += size_of::<Early>() + 32 + LEAF * (16 + 32) + 64 * e.nodes.len();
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

    /// Takes dealt coins in place of the engine's, and gives the reply of Roots.
    pub fn coins_dealt(&mut self, coins: Coins, fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            match replace(&mut *self.stage, Stage::Ended) {
                Stage::Listed(pid) if coins.masked.len() == self.layout.blocks * self.layout.attempts => {
                    self.plant(pid, coins, fresh)
                }
                _ => Err(Abort::Refused),
            }
        })
    }
}

#[cfg(feature = "lab")]
impl Pool {
    /// Makes this signer cheat.
    pub fn cheat(&mut self, cheat: crate::lab::Cheat) {
        self.cheat = cheat;
    }

    /// For each attempt of the last block that was not void, the score that it sent less its true one.
    pub fn gains(&self) -> &[i64] {
        &self.cheat.gains
    }
}

/// Reads the number of a block of a ready pool, and takes the block's state.
fn take(pool: &mut Rooted, r: &mut Reader) -> Result<(usize, Block), Abort> {
    let b = r.number()?;
    if b >= pool.blocks.len() {
        return Err(Abort::Refused);
    }
    // Points that were computed ahead for a block that failed go at the next step.
    for old in 0..pool.blocks.len() {
        if let Block::Used = pool.blocks[old] {
            pool.ahead[old].zeroize();
        }
    }
    let block = replace(&mut pool.blocks[b], Block::Used);
    Ok((b, block))
}

/// Reads the number of an attempt.
fn attempt(r: &mut Reader, layout: Layout) -> Result<usize, Abort> {
    let k = r.number()?;
    if k < layout.attempts { Ok(k) } else { Err(Abort::Refused) }
}

/// Reads one score for each active signer.
fn scores(r: &mut Reader, active: usize) -> Result<Vec<u16>, Abort> {
    let mut out = Vec::with_capacity(active);
    for _ in 0..active {
        out.push(r.score()?);
    }
    Ok(out)
}

/// Reads count strings of N bytes.
fn arrays<const N: usize>(r: &mut Reader, count: usize) -> Result<Vec<[u8; N]>, Abort> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(r.array::<N>()?);
    }
    Ok(out)
}

/// Reads the values of a folding.
fn read_folding(r: &mut Reader) -> Result<[Fe; FOLD], Abort> {
    let mut folding = [Fe::ZERO; FOLD];
    for i in 0..FOLD {
        folding[i] = r.field()?;
    }
    Ok(folding)
}

/// A proof as it travels.
struct Proof {
    salt: [u8; 32],
    path: Vec<Digest>,
    masked: Vec<i128>,
    folding: [Fe; FOLD],
}

fn write_proof(
    key: &Key,
    layout: Layout,
    salt: &[u8; 32],
    path: &[Digest],
    masked: &[i128],
    folding: &[Fe; FOLD],
) -> Vec<u8> {
    let d = &key.group.d;
    let mut proof = Vec::with_capacity(names::proof_len(d, layout));
    proof.extend_from_slice(salt);
    for i in 0..path.len() {
        proof.extend_from_slice(&path[i]);
    }
    wire::pack_masked(masked, &SIZES, d.extra, &mut proof);
    for i in 0..FOLD {
        proof.extend_from_slice(&folding[i].encode());
    }
    proof
}

fn read_proof(key: &Key, layout: Layout, bytes: &[u8]) -> Result<Proof, Abort> {
    let extra = key.group.d.extra;
    let mut r = Reader::new(bytes);
    let salt = r.array::<32>()?;
    let path = arrays::<64>(&mut r, tree::depth(layout.attempts))?;
    let masked = wire::unpack_masked(r.take(wire::masked_len(&SIZES, extra))?, &SIZES, extra)?;
    let folding = read_folding(&mut r)?;
    r.done()?;
    Ok(Proof { salt, path, masked, folding })
}

impl Pool {
    /// Commit, for an active signer, ahead of the message. The request names a block. The reply is cm and the padded
    /// cells of each attempt.
    pub fn commit(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Rooted(early) = block else { return Err(Abort::Refused) };
            r.done()?;
            let (row, party, turn) = (&key.group.d.row, key.set[key.place], turn_of(key, b)?);
            let slot = names::slot(row, b % row.turns(), key.place).ok_or(Abort::Refused)?;
            let (fixed, salts) = fix(key, &pool.pid, b, &early.seed, layout.attempts);
            #[cfg(feature = "lab")]
            let fixed = self.cheat.before_toss(fixed);
            let mut draw = draws(key, &pool.pid, b, 5, fresh);
            let mut sd = Box::new(Zeroizing::new([0u8; SD]));
            draw.fill(&mut sd[..]);
            let (cm, cells) = names::commit(&names::input(&pool.pid, &[b, party]), &sd, layout.attempts);
            let (cm, mut cells) = (ct::open(cm), Zeroizing::new(cells));
            let (mut void, mut nonces) = (Vec::new(), Vec::new());
            let mut latents = Vec::with_capacity(layout.attempts);
            for k in 0..layout.attempts {
                let twist = latent::twist(&ready.tr, b, k, party);
                #[cfg(feature = "lab")]
                let twist = self.cheat.twist(twist, b, k, party);
                let latent = latent::draw(&mut draw, &fixed[k], &twist);
                let nonce = nonce::build(&mut draw, &key.group, turn, &latent.g[..256]);
                for x in 0..names::CELLS {
                    let at = k * names::CELLS + x;
                    cells[at] = (cells[at] + nonce.cells[x / 256][x % 256] as u32) & 1023;
                }
                let mut first = Zeroizing::new(Vec::with_capacity(5));
                for l in 0..5 {
                    first.push(glaze::fips::reduce(&nonce.y[l]));
                }
                void.push(twist.void());
                latents.push(latent);
                nonces.push(first);
            }
            let input = names::input(&pool.pid, &[b]);
            let sums = Zeroizing::new(key.seeds.bit_sums(&input, row.active, slot, layout.attempts));
            let mut out = Vec::with_capacity(64 + layout.attempts * CELL_BYTES);
            out.extend_from_slice(&cm);
            wire::pack(&cells, 10, &mut out);
            let drawn = Drawn { fixed, salts, void, latents, nonces, sums, sd, cm };
            pool.blocks[b] = Block::Committed(early, Box::new(drawn));
            Ok(out)
        })
    }

    /// Reveal, on an approval for the description, key, set and party of this pool. Any other is refused, and nothing
    /// changes.
    pub fn reveal_for(&mut self, request: &[u8], approval: &Approval) -> Result<Vec<u8>, Abort> {
        let key = &*self.key;
        if approval.did[..] != key.group.did[..]
            || approval.kid[..] != key.group.kid[..]
            || approval.set[..] != key.set[..]
            || approval.party != key.set[key.place]
        {
            return Err(Abort::Refused);
        }
        self.reveal(request, &approval.ctx, &approval.message)
    }

    /// Reveal, on an approved context and message. The request names a block and lists the cm of its active signers,
    /// then the padded sum for an active signer or its digest for an idle one. An active signer replies with sd, under
    /// covers if it is a keeper, and an idle one with a gate for each keeper.
    fn reveal(&mut self, request: &[u8], ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let (row, party) = (&key.group.d.row, key.set[key.place]);
            let mu = mldsa::hash::mu(&key.group.public.tr, ctx, message).ok_or(Abort::Refused)?;
            let (turn, cms) = (b % row.turns(), r.take(64 * row.active)?);
            match block {
                Block::Idle => {
                    let sum = r.array::<64>()?;
                    r.done()?;
                    let (ct, actives) = (names::content(&ready.tr, b, &mu, cms, &sum), row.actives(turn));
                    let mut out = Vec::with_capacity(32 * (row.f + 1));
                    for a in 0..row.f + 1 {
                        out.extend_from_slice(&gate(key, actives[a], &ct, party, key.set[actives[a]]));
                    }
                    pool.blocks[b] = Block::Approved(Box::new(ct));
                    Ok(out)
                }
                Block::Committed(early, drawn) => {
                    let padded = r.take(layout.attempts * CELL_BYTES)?;
                    r.done()?;
                    let slot = names::slot(row, turn, key.place).ok_or(Abort::Refused)?;
                    if cms[64 * slot..64 * slot + 64] != drawn.cm[..] {
                        return Err(Abort::Refused);
                    }
                    let ct = names::content(&ready.tr, b, &mu, cms, &names::sum(&pool.pid, b, padded));
                    let mut out = **drawn.sd;
                    for p in 0..row.t {
                        if slot <= row.f && names::slot(row, turn, p).is_none() {
                            let mut g = gate(key, p, &ct, key.set[p], party);
                            names::cover(&ct, key.set[p], party, &g, &mut out);
                            g.zeroize();
                        }
                    }
                    let bound = Bound { ct, mu, cms: cms.to_vec(), padded: padded.to_vec() };
                    pool.blocks[b] = Block::Bound(early, drawn, Box::new(bound));
                    Ok(out.to_vec())
                }
                _ => Err(Abort::Refused),
            }
        })
    }

    /// Score, for an active signer. The request names a block and lists the sd of its active signers. The reply holds
    /// the masked score of each attempt in two bytes, and zero for a void one.
    pub fn score(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, _ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Bound(early, drawn, bound) = block else { return Err(Abort::Refused) };
            #[cfg(feature = "lab")]
            let mut drawn = drawn;
            #[cfg(feature = "lab")]
            self.cheat.gains.clear();
            let (d, turn) = (&key.group.d, turn_of(key, b)?);
            let sds = arrays::<SD>(&mut r, d.row.active)?;
            r.done()?;
            let active = parties(key, &d.row.actives(b % d.row.turns()));
            let cells = names::open(&pool.pid, b, &active, &bound.cms, &bound.padded, &sds)?;
            let picks = steer_all(key, &bound.mu, &cells, &drawn.void);
            let mut draw = draws(key, &pool.pid, b, 7, fresh);
            let scores = Zeroizing::new(Vec::with_capacity(layout.attempts));
            let mut s = Scored { picks, scores, sent: Vec::new() };
            let mut out = Vec::with_capacity(2 * layout.attempts);
            for k in 0..layout.attempts {
                let (mut n, mut o) = (0, 0);
                if let Some(p) = &s.picks[k] {
                    n = score::rounded(&mut draw, d, &turn.shape.kappa, &p.c, &drawn.latents[k])
                        .ok_or(Abort::Own)?;
                    #[cfg(feature = "lab")]
                    {
                        let twist = || latent::twist(&_ready.tr, b, k, key.set[key.place]);
                        let (kappa, latent) = (&turn.shape.kappa, &drawn.latents[k]);
                        n = self.cheat.score(d, kappa, &p.c, &twist, &mut drawn.fixed[k], latent, n);
                    }
                    let mask = seeds::mask_of(&drawn.sums[k]);
                    o = ct::open((n as u16).wrapping_sub(mask) & ((1 << SCORE_BITS) - 1));
                }
                out.extend_from_slice(&o.to_le_bytes());
                s.scores.push(n);
                s.sent.push(o);
            }
            pool.blocks[b] = Block::Scored(early, drawn, Box::new(bound.ct), Box::new(s));
            Ok(out)
        })
    }

    /// Prove, for an active signer. The request names a block and an attempt, and lists the scores of the active
    /// signers. The reply is the proof: salt, path, masked entries and folding.
    pub fn prove(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Scored(early, mut drawn, ct, mut scored) = block else { return Err(Abort::Refused) };
            let (d, party, turn) = (&key.group.d, key.set[key.place], turn_of(key, b)?);
            let k = attempt(&mut r, layout)?;
            let listed = scores(&mut r, d.row.active)?;
            r.done()?;
            let slot = names::slot(&d.row, b % d.row.turns(), key.place).ok_or(Abort::Refused)?;
            let pick = scored.picks.swap_remove(k).ok_or(Abort::Refused)?;
            let sent = scored.sent[k];
            if listed[slot] != sent || !names::passes(d, pool.coins.masked[b * layout.attempts + k], &listed)
            {
                return Err(Abort::Refused);
            }
            let twist = latent::twist(&ready.tr, b, k, party);
            let matrix = twist.matrix();
            let name = names::statement(&names::input(&pool.pid, &[b, party]), &ct, k, &pick.c_tilde[..HASH]);
            let st = Statement { name: &name, c: &pick.c, rotation: &matrix, shift: twist.shift, sent };
            let kappa = Zeroizing::new(turn.kappa_half());
            let (fixed, latent, sums) = (&drawn.fixed[k], &drawn.latents[k], &drawn.sums[k]);
            let witness = Witness {
                a: &fixed.a,
                u: fixed.u,
                shell: latent.shell,
                radius: latent::radius(latent),
                kappa: &kappa,
                score: scored.scores[k],
                sums,
            };
            let (entries, holds) = relation::entries(d, st, witness);
            #[cfg(feature = "lab")]
            let (entries, holds) = match self.cheat.entries(d, &st, &witness, &turn.shape.kappa) {
                Some(false_entries) => (false_entries, true),
                None => (entries, holds),
            };
            let entries = Zeroizing::new(entries);
            if !holds {
                return Err(Abort::Own);
            }
            let late = key.seeds.known(LATE, &names::input(&ct, &[k, party]), &SIZES[LEAF..], FOLD);
            let masked = masked_all(fixed, &early.mask, &entries, &late);
            if !ct::open(wire::masked_fit(&masked, &SIZES, d.extra)) {
                return Err(Abort::Own);
            }
            ct::open_slice(&masked);
            let folding = relation::prove(d, st, &entries, &kappa, sums, &masked, &late.fields);
            #[cfg(feature = "lab")]
            let folding =
                self.cheat.prove(d, &st, &entries, &witness, &masked, &late.fields).unwrap_or(folding);
            let path = tree::path(&early.nodes, k);
            let proof = write_proof(key, layout, &drawn.salts[k], &path, &masked, &folding);
            ct::open_slice(&proof);
            let nonce = drawn.nonces.swap_remove(k);
            let (shift, early) = (twist.shift, early.mask);
            let kept =
                Proved { ct: *ct, k, pick, sent, proof: proof.clone(), shift, matrix, early, late, nonce };
            pool.blocks[b] = Block::Proved(Held::new(kept));
            Ok(proof)
        })
    }
}

/// This signer's point of the check value of the proof of the active signer number a, after the tests on its path and
/// rotation. sums holds its points of that signer's sums of bits.
fn check(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    ready: &Ready,
    call: &Call,
    a: usize,
    bytes: &[u8],
    sums: &[Fe; SCORE_BITS],
    own: &Option<Held>,
) -> Result<Fe, Abort> {
    let (d, b, k) = (&key.group.d, call.b, call.k);
    let turn = b % d.row.turns();
    let place = d.row.actives(turn)[a];
    let proof = read_proof(key, layout, bytes)?;
    let block = names::input(&pool.pid, &[b, key.set[place]]);
    let leaf = names::leaf(&block, k, &proof.salt, &proof.masked[..LEAF]);
    let rooted = tree::root(&block, &leaf, k, &proof.path) == ready.roots[place][b];
    #[cfg(feature = "lab")]
    let rooted = rooted || call.cheat.no_paths;
    if !rooted {
        return Err(Abort::Test);
    }
    let mut masks = Zeroizing::new(Vec::with_capacity(SIZES.len()));
    let (name, kappa) = (names::statement(&block, &call.ct, k, &call.hash), &pool.kappa[turn][a]);
    match own {
        Some(p) if place == key.place => {
            masks.extend_from_slice(&p.early.points.ints);
            masks.extend_from_slice(&p.late.points.ints);
            let st = Statement {
                name: &name,
                c: &call.c,
                rotation: &p.matrix,
                shift: p.shift,
                sent: call.scores[a],
            };
            Ok(point(d, call, st, &proof, &masks, &p.late.points.fields, kappa, sums))
        }
        _ => {
            let twist = latent::twist(&ready.tr, b, k, key.set[place]);
            #[cfg(feature = "lab")]
            let twist = call.cheat.twist(twist, b, k, key.set[place]);
            if twist.void() {
                return Err(Abort::Test);
            }
            let theirs = twist.matrix();
            early_masks(key, call, a, place, &block, &mut masks);
            let input = names::input(&call.ct, &[k, key.set[place]]);
            let late = key.seeds.points(place, LATE, &input, &SIZES[LEAF..], FOLD);
            masks.extend_from_slice(&late.ints);
            let st = Statement {
                name: &name,
                c: &call.c,
                rotation: &theirs,
                shift: twist.shift,
                sent: call.scores[a],
            };
            Ok(point(d, call, st, &proof, &masks, &late.fields, kappa, sums))
        }
    }
}

/// Appends this signer's points of the leaf masks of another active signer.
fn early_masks(key: &Key, call: &Call, a: usize, place: usize, block: &[u8], masks: &mut Vec<Fe>) {
    if call.ahead.is_empty() {
        masks.extend_from_slice(&key.seeds.points(place, EARLY, block, &SIZES[..LEAF], 0).ints);
    } else {
        masks.extend_from_slice(&call.ahead[a]);
    }
}

/// The point itself.
fn point(
    d: &Derived,
    _call: &Call,
    st: Statement,
    proof: &Proof,
    masks: &[Fe],
    fold: &[Fe],
    kappa: &[Fe],
    sums: &[Fe; SCORE_BITS],
) -> Fe {
    #[cfg(feature = "lab")]
    if let Some(x) = _call.cheat.point(d, &st, &proof.masked, &proof.folding, masks, fold, kappa, sums) {
        return x;
    }
    relation::point(d, st, &proof.masked, &proof.folding, masks, fold, kappa, sums)
}

/// The proofs of the active signers. The own one must be that of the called attempt.
fn read_proofs(
    key: &Key,
    layout: Layout,
    call: &Call,
    actives: &[usize],
    own: &Option<Held>,
    r: &mut Reader,
) -> Result<Vec<Vec<u8>>, Abort> {
    let mut proofs = Vec::with_capacity(actives.len());
    for a in 0..actives.len() {
        proofs.push(listed_proof(key, layout, call, a, actives[a], own, r)?);
    }
    Ok(proofs)
}

/// The proof of the active signer number a, at this place.
fn listed_proof(
    key: &Key,
    layout: Layout,
    call: &Call,
    a: usize,
    place: usize,
    own: &Option<Held>,
    r: &mut Reader,
) -> Result<Vec<u8>, Abort> {
    match own {
        Some(p) if place == key.place => {
            if call.k != p.k || call.hash[..] != p.pick.c_tilde[..HASH] || call.scores[a] != p.sent {
                return Err(Abort::Refused);
            }
            Ok(p.proof.clone())
        }
        _ => Ok(r.take(names::proof_len(&key.group.d, layout))?.to_vec()),
    }
}

/// Adds this signer's point of the check value of the view to delta.
fn check_all(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    ready: &Ready,
    call: &Call,
    proofs: &[Vec<u8>],
    weights: &[Fe],
    sums: &[[Fe; SCORE_BITS]],
    own: &Option<Held>,
    delta: &mut Fe,
) -> Result<(), Abort> {
    for a in 0..proofs.len() {
        *delta = *delta + weights[a] * check(key, layout, pool, ready, call, a, &proofs[a], &sums[a], own)?;
    }
    Ok(())
}

/// The values of a called attempt.
struct Call {
    b: usize,
    k: usize,
    ct: Digest,
    hash: [u8; HASH],
    c: [i64; 256],
    scores: Vec<u16>,
    /// The points that Pool::ahead computed, or none.
    ahead: Zeroizing<Vec<Vec<Fe>>>,
    #[cfg(feature = "lab")]
    cheat: crate::lab::Cheat,
}

/// Appends the response of an active signer: nonce plus c times share, under the masks of its pairs among the
/// active signers, and under its lock if it is a keeper.
fn respond(
    key: &Key,
    call: &Call,
    p: &Proved,
    vw: &Digest,
    lock: Option<Fe>,
    out: &mut Vec<u8>,
) -> Result<(), Abort> {
    let row = &key.group.d.row;
    let (turn, actives) = (turn_of(key, call.b)?, row.actives(call.b % row.turns()));
    let c = names::challenge(&call.hash).0;
    let mut z = Zeroizing::new(Vec::with_capacity(5));
    for l in 0..5 {
        z.push(ring::multiply(&c, &turn.share[l]));
        ring::add_assign(&mut z[l], &p.nonce[l]);
    }
    for a in 0..actives.len() {
        let other = actives[a];
        if other != key.place {
            let mut s = stream::one("pingo/mask", &key.pairs[other], key.pair(other), vw);
            names::shift(&mut s, other > key.place, &mut z);
        }
    }
    if let Some(value) = lock {
        names::shift(&mut names::lock(vw, key.set[key.place], &value), true, &mut z);
    }
    for l in 0..5 {
        wire::pack(&z[l], 23, out);
    }
    Ok(())
}

impl Pool {
    /// Answer. The request names a block and an attempt, and holds the commitment hash, the scores of the active
    /// signers and their proofs, without this signer's own. The reply holds one field value toward the key of each
    /// keeper, and the response of an active signer.
    pub fn answer(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let (ct, own) = match block {
                Block::Approved(ct) => (*ct, None),
                Block::Proved(p) => (p.ct, Some(p)),
                _ => return Err(Abort::Refused),
            };
            let d = &key.group.d;
            let (k, hash) = (attempt(&mut r, layout)?, r.array::<HASH>()?);
            let call = Call {
                b,
                k,
                ct,
                hash,
                c: names::challenge(&hash).1,
                scores: scores(&mut r, d.row.active)?,
                ahead: Zeroizing::new(core::mem::take(&mut pool.ahead[b])),
                #[cfg(feature = "lab")]
                cheat: self.cheat.clone(),
            };
            let actives = d.row.actives(b % d.row.turns());
            let proofs = read_proofs(key, layout, &call, &actives, &own, &mut r)?;
            r.done()?;
            if !names::passes(d, pool.coins.masked[b * layout.attempts + k], &call.scores) {
                return Err(Abort::Refused);
            }
            let (vw, weights) = names::view(&ct, &request[2..4 + HASH + 2 * actives.len()], &proofs);
            let sums = Zeroizing::new(key.seeds.bit_points(&names::input(&pool.pid, &[b]), &actives, k));
            let mut delta = Fe::ZERO;
            check_all(key, layout, pool, ready, &call, &proofs, &weights, &sums, &own, &mut delta)?;
            let keepers = &actives[..d.row.f + 1];
            let locks = key.seeds.locks(&vw, keepers);
            let weight = seeds::lagrange(d.row.t)[key.place];
            let mut parts = Zeroizing::new(Vec::with_capacity(keepers.len()));
            for m in 0..keepers.len() {
                parts.push(weight * (locks.keys[m] + locks.blinds[m] * delta));
            }
            delta.zeroize();
            for other in 0..d.row.t {
                if other != key.place {
                    let mut s = stream::one("pingo/pad", &key.pairs[other], key.pair(other), &vw);
                    for m in 0..keepers.len() {
                        let pad = crate::hash::field(&mut s);
                        parts[m] = if other > key.place { parts[m] + pad } else { parts[m] - pad };
                    }
                }
            }
            let mut out = Vec::with_capacity(32 * keepers.len() + names::RESPONSE);
            for m in 0..keepers.len() {
                out.extend_from_slice(&parts[m].encode());
            }
            if let Some(p) = &own {
                respond(key, &call, p, &vw, locks.own, &mut out)?;
            }
            Ok(out)
        })
    }
}
