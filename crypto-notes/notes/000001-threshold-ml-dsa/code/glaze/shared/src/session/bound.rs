//! The steps of a signer in the bound form. The draws of Roots and Score follow from the own seed, the pool's name and
//! the view, and those of Commit from bytes that cm binds, so copies on one content send equal bytes. A nonce, a score and a proof show only under gates or passes from all other
//! signers. Steps that the form leaves as they are run on a plain pool, which no caller can reach.
mod late;

use super::Approval;
use super::Bound;
use super::Drawn;
use super::EARLY;
use super::Held;
use super::Kept;
use super::LATE;
use super::Proved;
use super::Rooted;
use super::Scored;
use super::Stage;
use super::Wiped;
use crate::Abort;
use crate::STACK;
use crate::bound::Form;
use crate::engine::Coins;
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
use crate::latent::late::Radii;
use crate::names;
use crate::names::CELL_BYTES;
use crate::names::HASH;
use crate::names::SD;
use crate::nonce;
use crate::params::Derived;
use crate::params::FOLD;
use crate::params::SCORE_BITS;
use crate::params::SHELLS;
use crate::relation;
use crate::relation::Statement;
use crate::relation::Witness;
use crate::score;
use crate::seeds;
use crate::seeds::Known;
use crate::stream;
use crate::tree;
use crate::wire;
use crate::wire::Reader;
use core::hint::black_box;
use core::mem::replace;
use glaze::draw::Draw;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What an active signer fixes for a block before the toss.
struct Early {
    mask: Known,
    nodes: Vec<Digest>,
    /// Under late binding, from Commit on, the rounded radii of each attempt.
    radii: Zeroizing<Vec<[i64; SHELLS]>>,
}

/// What it keeps from Prove to Answer. It does not keep its salt.
struct Sealed {
    /// All that Answer reads, apart from the proof.
    kept: Held,
    /// The proof after its salt, or zeros.
    rest: Zeroizing<Vec<u8>>,
    /// The masked entries of the leaf, and its digest.
    masked: Zeroizing<Vec<i128>>,
    leaf: Digest,
    /// All ones if the proof was sealed, and zero if zeros were.
    good: Box<Zeroizing<u8>>,
    #[cfg(feature = "lab")]
    salt: [u8; 32],
}

enum Block {
    Idle,
    Approved(Box<Digest>),
    Passed(Box<Digest>, usize),
    Rooted(Box<Early>),
    Committed(Box<Early>, Box<Drawn>),
    Bound(Box<Early>, Box<Drawn>, Box<Bound>),
    Scored(Box<Early>, Box<Drawn>, Box<Digest>, Box<Scored>),
    Sealed(Box<Sealed>),
    Used,
}

/// It drops its parts, which wipe their secrets. Only a list that is emptied first wipes its unused bytes too.
impl Zeroize for Block {
    fn zeroize(&mut self) {
        *self = Block::Used;
    }
}

/// One signer's pool.
pub struct Pool {
    /// Its blocks are Idle while those below are in use, and Used afterwards.
    plain: super::Pool,
    blocks: Vec<Block>,
    /// Whether the key takes late binding.
    late: bool,
    /// Under late binding, the ready stage while it waits for the echo.
    waiting: Option<Wiped<Stage>>,
}

/// Wipes the list of blocks, whose unused words can hold old bytes of the stack.
impl Drop for Pool {
    fn drop(&mut self) {
        self.blocks.clear();
        self.blocks.zeroize();
    }
}

/// The private draws of a step, from the own seed and the view.
fn draws(key: &Key, pid: &Digest, b: usize, step: u8, view: &[u8]) -> Draw {
    let (own, party) = (&key.pairs[key.place], key.set[key.place]);
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], view])
}

/// What Roots draws for each attempt of a block.
type Fixes = (Vec<Fixed>, Zeroizing<Vec<Radii>>, Zeroizing<Vec<Seed>>);

/// The direction, its rounding and u, then under late binding the radii, and the salt.
fn fix(key: &Key, pid: &Digest, b: usize, count: usize, late: bool) -> Fixes {
    let mut r = draws(key, pid, b, 4, &[]);
    let (mut fixed, mut salts) = (Vec::with_capacity(count), Zeroizing::new(Vec::with_capacity(count)));
    let mut radii = Zeroizing::new(vec![[0; SHELLS]; if late { count } else { 0 }]);
    for k in 0..count {
        fixed.push(latent::fix(&mut r));
        if late {
            latent::late::radii(&mut r, &mut radii[k]);
        }
        salts.push(r.key());
    }
    (fixed, radii, salts)
}

/// The masks of the own leaves.
fn early_known(key: &Key, name: &[u8], late: bool) -> Known {
    let (sizes, leaf) = names::bound::sizes(late);
    key.seeds.known(EARLY, name, &sizes[..leaf], 0)
}

/// The masks of the own later entries and of the folding.
fn late_known(key: &Key, name: &[u8], late: bool) -> Known {
    let (sizes, leaf) = names::bound::sizes(late);
    key.seeds.known(LATE, name, &sizes[leaf..], FOLD)
}

/// The scores of all attempts on their picks. The masked scores go to out.
fn scored(
    key: &Key,
    turn: &Turn,
    picks: Vec<Option<Kept>>,
    drawn: &mut Drawn,
    draw: &mut Draw,
    out: &mut Vec<u8>,
    #[cfg(feature = "lab")] (cheat, tr, b): (&mut crate::lab::Cheat, &Digest, usize),
) -> Result<Scored, Abort> {
    let (d, count) = (&key.group.d, drawn.void.len());
    let mut s = Scored { picks, scores: Zeroizing::new(Vec::with_capacity(count)), sent: Vec::new() };
    for k in 0..count {
        let (mut n, mut o) = (0, 0);
        if let Some(p) = &s.picks[k] {
            n = score::rounded(draw, d, &turn.shape.kappa, &p.c, &drawn.latents[k]).ok_or(Abort::Own)?;
            #[cfg(feature = "lab")]
            {
                let twist = || latent::twist(tr, b, k, key.set[key.place]);
                let (kappa, latent) = (&turn.shape.kappa, &drawn.latents[k]);
                n = cheat.score(d, kappa, &p.c, &twist, &mut drawn.fixed[k], latent, n);
            }
            let mask = seeds::mask_of(&drawn.sums[k]);
            o = ct::open((n as u16).wrapping_sub(mask) & ((1 << SCORE_BITS) - 1));
        }
        out.extend_from_slice(&o.to_le_bytes());
        s.scores.push(n);
        s.sent.push(o);
    }
    Ok(s)
}

/// The masked entries and the folding of attempt k, and whether the entries meet the equations. The plain form opens
/// this verdict, and here it stays secret.
fn formed(
    d: &Derived,
    st: Statement,
    witness: Witness,
    fixed: &Fixed,
    early: &Early,
    late: &Known,
    k: usize,
    radii: bool,
    #[cfg(feature = "lab")] (cheat, kappa): (&crate::lab::Cheat, &[i64; 256]),
) -> (Zeroizing<Vec<i128>>, Zeroizing<[Fe; FOLD]>, bool) {
    if !radii {
        let (entries, good) = relation::entries(d, st, witness);
        #[cfg(feature = "lab")]
        let (entries, good) = match cheat.entries(d, &st, &witness, kappa) {
            Some(false_entries) => (false_entries, true),
            None => (entries, good),
        };
        let (entries, good) = (Zeroizing::new(entries), ct::secret(good));
        let masked = super::masked_all(fixed, &early.mask, &entries, late);
        let folding = relation::sealed::prove(d, st, witness, &entries, &masked, &late.fields);
        #[cfg(feature = "lab")]
        let folding = match cheat.prove(d, &st, &entries, &witness, &masked, &late.fields) {
            Some(other) => Zeroizing::new(other),
            None => folding,
        };
        (masked, folding, good)
    } else {
        let (entries, good) = relation::late::entries(d, st, witness, &early.radii[k]);
        #[cfg(feature = "lab")]
        let (entries, good) = cheat.late(d, &st, &witness, kappa, entries, good);
        let masked = late::masked_all(&entries, &early.mask, late);
        let folding = relation::late::prove(d, st, witness, &entries, &masked, &late.fields);
        (masked, folding, good)
    }
}

/// The pass of one party for another on attempt k, under their pair key. other is the place of the other end.
fn pass(key: &Key, other: usize, ct: &Digest, k: usize, from: usize, to: usize) -> Zeroizing<[u8; 32]> {
    let mut out = Zeroizing::new([0u8; 32]);
    let input = names::input(ct, &[k, from, to]);
    stream::one("pingo/pass", &key.pairs[other], key.pair(other), &input).squeeze(&mut out[..]);
    out
}

/// The gates of this signer for the other active signers of a block, by slot.
fn gates(key: &Key, b: usize, ct: &Digest, out: &mut Vec<u8>) {
    let row = &key.group.d.row;
    let actives = row.actives(b % row.turns());
    for a in 0..actives.len() {
        if actives[a] != key.place {
            out.extend_from_slice(&super::gate(key, actives[a], ct, key.set[key.place], key.set[actives[a]]));
        }
    }
}

/// The same for passes.
fn passes(key: &Key, b: usize, ct: &Digest, k: usize, out: &mut Vec<u8>) {
    let row = &key.group.d.row;
    let actives = row.actives(b % row.turns());
    for a in 0..actives.len() {
        if actives[a] != key.place {
            out.extend_from_slice(&pass(key, actives[a], ct, k, key.set[key.place], key.set[actives[a]])[..]);
        }
    }
}

/// All ones if two strings of one length are equal, else zero, with no early exit.
fn equal(a: &[u8], b: &[u8]) -> u8 {
    let mut d = 0u8;
    for i in 0..a.len() {
        d |= a[i] ^ b[i];
    }
    (black_box(d as u32).wrapping_sub(1) >> 8) as u8
}

/// Whether 32 bytes are the exclusive or of the gates of all other signers toward this one. The answer is opened.
fn gated(key: &Key, ct: &Digest, sum: &[u8]) -> bool {
    let mut want = Zeroizing::new([0u8; 32]);
    for p in 0..key.set.len() {
        if p != key.place {
            let g = Zeroizing::new(super::gate(key, p, ct, key.set[p], key.set[key.place]));
            for i in 0..32 {
                want[i] ^= g[i];
            }
        }
    }
    ct::open(equal(&want[..], sum)) != 0
}

/// Reads the number of a block of a ready pool, and takes the block's state.
fn take(pool: &mut Rooted, blocks: &mut [Block], r: &mut Reader) -> Result<(usize, Block), Abort> {
    let (b, _) = super::take(pool, r)?;
    Ok((b, replace(&mut blocks[b], Block::Used)))
}

/// The rest of Answer, on the inner pool.
fn answered(plain: &mut super::Pool, late: bool, request: &[u8]) -> Result<Vec<u8>, Abort> {
    if late { late::answer(plain, request) } else { plain.answer(request) }
}

/// Puts the next state of a block back.
fn put(pool: &mut Rooted, blocks: &mut [Block], b: usize, block: Block) {
    pool.blocks[b] = super::Block::Idle;
    blocks[b] = block;
}

impl Pool {
    /// Name. The request is that of the plain form and 32 bytes of the coordinator, which the name of the pool reads. The
    /// reply hashes 64 fresh secret bytes with the own seed and the digest of the build.
    pub fn name(
        key: &crate::bound::Key,
        request: &[u8],
        most: Layout,
        fresh: &[u8; 64],
    ) -> Result<(Pool, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (head, _) = request.split_last_chunk::<32>().ok_or(Abort::Malformed)?;
            let (mut plain, _) = super::Pool::name(key.inner.clone(), head, most, &[0; 64])?;
            let (own, party) = (&key.inner.pairs[key.inner.place], key.inner.set[key.inner.place]);
            let name = crate::hash::bytes::<32>("pingo/fresh", &[own, &number(party), &key.build, fresh]);
            let name = ct::open(name);
            *plain.stage = Stage::Named { request: request.to_vec(), fresh: name };
            let late = key.form == Form::Late;
            Ok((Pool { plain, blocks: Vec::new(), late, waiting: None }, name.to_vec()))
        })
    }

    /// Drops all blocks once the pool has ended. Their list is wiped with the pool.
    fn after<T>(&mut self, out: Result<T, Abort>) -> Result<T, Abort> {
        if let Stage::Ended = *self.plain.stage {
            self.blocks.clear();
            self.waiting = None;
        }
        out
    }

    /// Coins begins, as in the plain form.
    pub fn start(&mut self, list: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = self.plain.start(list);
        self.after(out)
    }

    /// Whether the next reply goes to roots and not to coins.
    pub fn roots_due(&self) -> bool {
        self.plain.roots_due()
    }

    /// Coins goes on, as in the plain form.
    pub fn coins(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = self.plain.coins(reply);
        self.after(out)
    }

    /// Roots, with draws that read the own seed and the name of the block alone.
    pub fn roots(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.blocks.clear();
            self.waiting = None;
            let Stage::Coins(pid, engine) = replace(&mut *self.plain.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if !engine.at_verdict() {
                return Err(Abort::Refused);
            }
            let Next::Pass(coins) = engine.step(&self.plain.key, reply)? else { return Err(Abort::Refused) };
            self.plant(pid, coins)
        })
    }

    fn plant(&mut self, pid: Digest, coins: Coins) -> Result<Vec<u8>, Abort> {
        let (key, layout) = (&*self.plain.key, self.plain.layout);
        let d = &key.group.d;
        let mut out = Vec::with_capacity(names::roots_len(d, layout, key.place));
        let mut kappa = Zeroizing::new(vec![vec![Vec::new(); d.row.active]; names::turns(&d.row, layout)]);
        self.plain.mask_all(&pid, &mut kappa, &mut out)?;
        let (mut own, mut blocks) = (Vec::with_capacity(layout.blocks), Vec::with_capacity(layout.blocks));
        for b in 0..layout.blocks {
            own.push(self.root(&pid, b, &mut out));
            blocks.push(super::Block::Idle);
        }
        let (kappa, ahead) = (core::mem::take(&mut *kappa), vec![Vec::new(); layout.blocks]);
        *self.plain.stage = Stage::Rooted(Rooted { pid, coins, kappa, blocks, ahead }, out.clone());
        self.blocks = own;
        Ok(out)
    }

    /// The state of a block at Roots. An active signer appends the root of its tree.
    fn root(&self, pid: &Digest, b: usize, out: &mut Vec<u8>) -> Block {
        let (key, layout) = (&*self.plain.key, self.plain.layout);
        let (row, party) = (&key.group.d.row, key.set[key.place]);
        if names::slot(row, b % row.turns(), key.place).is_none() {
            return Block::Idle;
        }
        let name = names::input(pid, &[b, party]);
        let mask = early_known(key, &name, self.late);
        let (fixed, radii, salts) = fix(key, pid, b, layout.attempts, self.late);
        #[cfg(feature = "lab")]
        let fixed = self.plain.cheat.before_toss(fixed);
        let mut leaves = Vec::with_capacity(layout.attempts);
        for k in 0..layout.attempts {
            let masked = match self.late {
                true => late::masked_leaf(&fixed[k], &latent::late::rounded(&radii[k]), &mask),
                false => super::masked_leaf(&fixed[k], &mask),
            };
            leaves.push(names::leaf(&name, k, &salts[k], &masked));
        }
        // A leaf is a salted digest, which a path may show.
        ct::open_slice(&leaves);
        let nodes = tree::build(&name, &leaves);
        out.extend_from_slice(&nodes[1]);
        Block::Rooted(Box::new(Early { mask, nodes, radii: Zeroizing::new(Vec::new()) }))
    }

    /// Toss, as in the plain form.
    pub fn toss(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = self.plain.toss(request);
        self.after(out)
    }

    /// Ready, as in the plain form, with an empty reply. Under late binding the reply holds a tag on tr for each other
    /// signer, and the pool waits for echo.
    pub fn ready(&mut self, coefficients: &[u8]) -> Result<Vec<u8>, Abort> {
        let out = self.plain.ready(coefficients);
        self.after(out)?;
        Ok(if self.late { self.tags() } else { Vec::new() })
    }

    /// Work ahead of the message, as in the plain form.
    pub fn ahead(&mut self, b: usize) -> Result<(), Abort> {
        if self.late { late::ahead(&mut self.plain, b) } else { self.plain.ahead(b) }
    }

    /// Uses a block of a ready pool up and wipes what it holds. The caller does so for each block that does not reach the end of
    /// Answer.
    pub fn close(&mut self, b: usize) {
        if let Stage::Ready(..) = *self.plain.stage
            && b < self.blocks.len()
        {
            self.blocks[b] = Block::Used;
        }
        self.plain.close(b);
    }

    /// The bytes that a ready pool keeps before ahead and Commit, without the key.
    pub fn stored(&self) -> usize {
        let Stage::Ready(..) = *self.plain.stage else { return 0 };
        let mut out = self.plain.stored() + size_of::<Pool>() - size_of::<super::Pool>();
        for b in 0..self.blocks.len() {
            out += size_of::<Block>();
            if let Block::Rooted(e) = &self.blocks[b] {
                out += size_of::<Early>() + e.mask.ints.len() * (16 + 32) + 64 * e.nodes.len();
            }
        }
        out
    }
}

#[cfg(feature = "dealer")]
impl Pool {
    /// For coins from a dealer: takes the list of Name and gives the name of the pool.
    pub fn start_dealt(&mut self, list: &[u8]) -> Result<Digest, Abort> {
        let out = self.plain.start_dealt(list);
        self.after(out)
    }

    /// Takes dealt coins in place of the engine's, and gives the reply of Roots.
    pub fn coins_dealt(&mut self, coins: Coins) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.blocks.clear();
            self.waiting = None;
            match replace(&mut *self.plain.stage, Stage::Ended) {
                Stage::Listed(pid) if coins.masked.len() == self.plain.layout.count() => {
                    self.plant(pid, coins)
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
        self.plain.cheat = cheat;
    }
}

impl Pool {
    /// Commit, for an active signer. Its draws read tr and 32 fresh secret bytes, and its commitment reads tr.
    pub fn commit(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.plain.key, self.plain.layout);
            let Stage::Ready(pool, ready) = &mut *self.plain.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut self.blocks, &mut r)?;
            let Block::Rooted(mut early) = block else { return Err(Abort::Refused) };
            r.done()?;
            let (row, party, turn) = (&key.group.d.row, key.set[key.place], super::turn_of(key, b)?);
            let slot = names::slot(row, b % row.turns(), key.place).ok_or(Abort::Refused)?;
            let (fixed, radii, salts) = fix(key, &pool.pid, b, layout.attempts, self.late);
            #[cfg(feature = "lab")]
            let fixed = self.plain.cheat.before_toss(fixed);
            let mut view = Zeroizing::new([0u8; 96]);
            view[..64].copy_from_slice(&ready.tr);
            view[64..].copy_from_slice(fresh);
            let mut draw = draws(key, &pool.pid, b, 5, &view[..]);
            let mut sd = Box::new(Zeroizing::new([0u8; SD]));
            draw.fill(&mut sd[..]);
            let (cm, cells) = names::bound::commit(&pool.pid, &ready.tr, b, party, &sd, layout.attempts);
            let (cm, mut cells) = (ct::open(cm), Zeroizing::new(cells));
            let (mut void, mut nonces) = (Vec::new(), Vec::new());
            let mut latents = Vec::with_capacity(layout.attempts);
            let (label, actives) = (nonce::late::label(), row.actives(b % row.turns()));
            early.radii.reserve_exact(radii.len());
            for k in 0..layout.attempts {
                let twist = latent::twist(&ready.tr, b, k, party);
                #[cfg(feature = "lab")]
                let twist = self.plain.cheat.twist(twist, b, k, party);
                let (latent, nonce);
                if self.late {
                    latent = latent::late::draw(&fixed[k], &radii[k], &twist);
                    early.radii.push(*latent::late::rounded(&radii[k]));
                    let veil = nonce::late::veil(key, &label, &actives, &names::input(&pool.pid, &[b, k]));
                    nonce = nonce::late::build(&mut draw, &key.group, turn, &latent.g[..256], &veil);
                } else {
                    latent = latent::draw(&mut draw, &fixed[k], &twist);
                    nonce = nonce::build(&mut draw, &key.group, turn, &latent.g[..256]);
                }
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
            put(pool, &mut self.blocks, b, Block::Committed(early, Box::new(drawn)));
            Ok(out)
        })
    }

    /// Reveal, on an approval for the description, key, set and party of this pool. Any other is refused, and nothing
    /// changes. The request is that of the plain form. The reply holds a gate for each other active signer, and then at
    /// an active signer its sd under the covers of all other signers.
    pub fn reveal_for(&mut self, request: &[u8], approval: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.plain.key, self.plain.layout);
            let (row, party) = (&key.group.d.row, key.set[key.place]);
            if approval.did[..] != key.group.did[..]
                || approval.kid[..] != key.group.kid[..]
                || approval.set[..] != key.set[..]
                || approval.party != party
            {
                return Err(Abort::Refused);
            }
            let Stage::Ready(pool, ready) = &mut *self.plain.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut self.blocks, &mut r)?;
            let mu = mldsa::hash::mu(&key.group.public.tr, &approval.ctx, &approval.message)
                .ok_or(Abort::Refused)?;
            let cms = r.take(64 * row.active)?;
            let mut out = Vec::with_capacity(32 * row.active + SD);
            let next = match block {
                Block::Idle => {
                    let sum = r.array::<64>()?;
                    r.done()?;
                    let ct = names::content(&ready.tr, b, &mu, cms, &sum);
                    gates(key, b, &ct, &mut out);
                    Block::Approved(Box::new(ct))
                }
                Block::Committed(early, drawn) => {
                    let padded = r.take(layout.attempts * CELL_BYTES)?;
                    r.done()?;
                    let slot = names::slot(row, b % row.turns(), key.place).ok_or(Abort::Refused)?;
                    // A state that Commit made on other bytes ends here on a list with another commitment at its slot, and else at the gates of Score.
                    let listed = cms[64 * slot..64 * slot + 64] == drawn.cm[..];
                    #[cfg(feature = "lab")]
                    let listed = listed || self.plain.cheat.any_cm;
                    if !listed {
                        return Err(Abort::Refused);
                    }
                    let ct = names::content(&ready.tr, b, &mu, cms, &names::sum(&pool.pid, b, padded));
                    gates(key, b, &ct, &mut out);
                    let mut sd = Zeroizing::new(**drawn.sd);
                    for p in 0..row.t {
                        if p != key.place {
                            let g = Zeroizing::new(super::gate(key, p, &ct, key.set[p], party));
                            names::cover(&ct, key.set[p], party, &g[..], &mut sd);
                        }
                    }
                    out.extend_from_slice(&sd[..]);
                    let bound = Bound { ct, mu, cms: cms.to_vec(), padded: padded.to_vec() };
                    Block::Bound(early, drawn, Box::new(bound))
                }
                _ => return Err(Abort::Refused),
            };
            put(pool, &mut self.blocks, b, next);
            Ok(out)
        })
    }

    /// Score, for an active signer. The request ends in the exclusive or of the gates toward this signer, and the draws
    /// read the content.
    pub fn score(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.plain.key, self.plain.layout);
            let Stage::Ready(pool, ready) = &mut *self.plain.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut self.blocks, &mut r)?;
            let Block::Bound(early, mut drawn, bound) = block else { return Err(Abort::Refused) };
            let (d, turn) = (&key.group.d, super::turn_of(key, b)?);
            let sds = super::arrays::<SD>(&mut r, d.row.active)?;
            let allowed = gated(key, &bound.ct, r.take(32)?);
            r.done()?;
            #[cfg(feature = "lab")]
            let allowed = allowed || self.plain.cheat.no_gates;
            if !allowed {
                return Err(Abort::Test);
            }
            let active = super::parties(key, &d.row.actives(b % d.row.turns()));
            let cells =
                names::bound::open(&pool.pid, &ready.tr, b, &active, &bound.cms, &bound.padded, &sds)?;
            let picks = super::steer_all(key, &bound.mu, &cells, &drawn.void);
            let mut draw = draws(key, &pool.pid, b, 7, &bound.ct);
            #[cfg(feature = "lab")]
            if let Some(bytes) = &self.plain.cheat.bytes {
                draw = draws(key, &pool.pid, b, 7, bytes);
            }
            let mut out = Vec::with_capacity(2 * layout.attempts);
            let s = scored(
                key,
                turn,
                picks,
                &mut drawn,
                &mut draw,
                &mut out,
                #[cfg(feature = "lab")]
                (&mut self.plain.cheat, &ready.tr, b),
            )?;
            put(pool, &mut self.blocks, b, Block::Scored(early, drawn, Box::new(bound.ct), Box::new(s)));
            Ok(out)
        })
    }

    /// Prove, for all signers. An idle one gets a block and an attempt, and an active one also the scores. The reply
    /// holds a pass for each other active signer, and then at an active signer its proof, or zeros if a test on its
    /// entries fails, under the seal. After the tests on the request nothing shows.
    pub fn prove(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.plain.key, self.plain.layout);
            let Stage::Ready(pool, ready) = &mut *self.plain.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut self.blocks, &mut r)?;
            let (d, party) = (&key.group.d, key.set[key.place]);
            let mut out =
                Vec::with_capacity(32 * d.row.active + names::bound::proof_len(d, layout, self.late));
            let (early, mut drawn, ct, mut scored) = match block {
                Block::Approved(ct) => {
                    let k = super::attempt(&mut r, layout)?;
                    r.done()?;
                    passes(key, b, &ct, k, &mut out);
                    put(pool, &mut self.blocks, b, Block::Passed(ct, k));
                    return Ok(out);
                }
                Block::Scored(early, drawn, ct, scored) => (early, drawn, ct, scored),
                _ => return Err(Abort::Refused),
            };
            let (turn, k) = (super::turn_of(key, b)?, super::attempt(&mut r, layout)?);
            let listed = super::scores(&mut r, d.row.active)?;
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
            let (fixed, latent) = (&drawn.fixed[k], &drawn.latents[k]);
            let witness = Witness {
                a: &fixed.a,
                u: fixed.u,
                shell: latent.shell,
                radius: latent::radius(latent),
                kappa: &kappa,
                score: scored.scores[k],
                sums: &drawn.sums[k],
            };
            let (sizes, leaf) = names::bound::sizes(self.late);
            let late = late_known(key, &names::input(&ct, &[k, party]), self.late);
            let (mut masked, folding, holds) = formed(
                d,
                st,
                witness,
                fixed,
                &early,
                &late,
                k,
                self.late,
                #[cfg(feature = "lab")]
                (&self.plain.cheat, &turn.shape.kappa),
            );
            let fits = wire::masked_fit(&masked, &sizes, d.extra);
            let good = Box::new(Zeroizing::new(black_box((holds & fits) as u8).wrapping_neg()));
            let mut proof = Zeroizing::new(Vec::with_capacity(names::bound::proof_len(d, layout, self.late)));
            proof.extend_from_slice(&drawn.salts[k]);
            proof.extend_from_slice(&tree::path(&early.nodes, k).concat());
            wire::pack_masked(&masked, &sizes, d.extra, &mut proof);
            for i in 0..FOLD {
                proof.extend_from_slice(&folding[i].encode());
            }
            let mut toward = Zeroizing::new(Vec::with_capacity(32 * d.row.t));
            for p in 0..d.row.t {
                if p != key.place {
                    toward.extend_from_slice(&pass(key, p, &ct, k, key.set[p], party)[..]);
                }
            }
            passes(key, b, &ct, k, &mut out);
            let mut seal = names::bound::seal(&ct, k, party, &sent.to_le_bytes(), **good, &toward);
            for i in 0..proof.len() {
                proof[i] &= **good;
                out.push(proof[i] ^ seal.byte());
            }
            let rest = Zeroizing::new(proof[32..].to_vec());
            masked[leaf..].zeroize();
            masked.truncate(leaf);
            let leaf = early.nodes[early.nodes.len() / 2 + k];
            let (nonce, shift, early) = (drawn.nonces.swap_remove(k), twist.shift, early.mask);
            let proof = Vec::new();
            let kept = Held::new(Proved { ct: *ct, k, pick, sent, proof, shift, matrix, early, late, nonce });
            let sealed = Sealed {
                kept,
                rest,
                masked,
                leaf,
                good,
                #[cfg(feature = "lab")]
                salt: drawn.salts[k],
            };
            put(pool, &mut self.blocks, b, Block::Sealed(Box::new(sealed)));
            Ok(out)
        })
    }

    /// Answer. The request is that of the plain form, and for an active signer it ends in the salt of the own proof,
    /// which shows that the seal has opened. The attempt must be the one that this signer passed.
    pub fn answer(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let key = &*self.plain.key;
            let Stage::Ready(pool, _) = &mut *self.plain.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut self.blocks, &mut r)?;
            let k = r.number()?;
            let mut plain = request;
            pool.blocks[b] = match block {
                Block::Passed(ct, passed) if k == passed => super::Block::Approved(ct),
                Block::Sealed(s) => {
                    let salt;
                    (plain, salt) = request.split_last_chunk::<32>().ok_or(Abort::Malformed)?;
                    #[cfg(feature = "lab")]
                    let salt = &if self.plain.cheat.own_salt { s.salt } else { *salt };
                    let Sealed { mut kept, rest, masked, leaf, good, .. } = *s;
                    let name = names::input(&pool.pid, &[b, key.set[key.place]]);
                    let opened = equal(&names::leaf(&name, kept.k, salt, &masked), &leaf);
                    #[cfg(feature = "lab")]
                    let opened = opened | (self.plain.cheat.relist as u8).wrapping_neg();
                    if ct::open(opened & **good) == 0 {
                        return Err(Abort::Test);
                    }
                    ct::open_slice(&rest);
                    kept.proof = [&salt[..], &rest].concat();
                    super::Block::Proved(kept)
                }
                _ => return Err(Abort::Refused),
            };
            let out = answered(&mut self.plain, self.late, plain);
            self.plain.close(b);
            out
        })
    }
}

#[cfg(test)]
mod tests {
    use super::equal;

    #[test]
    fn equal_reads_each_bit_of_each_byte() {
        assert_eq!(equal(&[7; 64], &[7; 64]), 255);
        for (i, j, bit) in [(0, 0, 1), (63, 63, 128), (0, 63, 1), (5, 6, 16), (31, 32, 128)] {
            let mut other = [7; 64];
            other[i] ^= bit;
            other[j] ^= if i == j { 0 } else { bit };
            assert_eq!(equal(&[7; 64], &other), 0);
        }
        for bit in 0..512 {
            let mut other = [7; 64];
            other[bit / 8] ^= 1 << (bit % 8);
            assert_eq!(equal(&[7; 64], &other), 0);
        }
    }
}
