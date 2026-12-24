//! The steps List, Toss and Link of a pool, after Roots and the early toss in the tossed form, apart from the engine that carries them: a party pads its shares, commits
//! to its blocks and leaves, opens its secret of the toss, sends its shares of the links with the proof on its key
//! block, and tests the proofs of the members that it verifies.
use crate::blocks;
use crate::form::Layout;
use crate::keyblock;
use crate::keys::Name;
use crate::pool::Ready;
use crate::relation;
use crate::relation::{Block, Short};
use crate::toss;
use crate::tossed;
use crate::tossed::{SECRET, SHORT};
use glaze::draw::Draw;
use glaze::params::P;
use glaze_proof::Fp;
use glaze_proof::pack::Reader;
use moulin_mpc::channel::same;
use moulin_mpc::error::{Abort, check};
use zeroize::Zeroize;

/// Bytes of four packed values.
pub const FOUR: usize = 22;
/// The number of the key block, which no block takes.
pub const KEY_BLOCK: u32 = u32::MAX;

/// What the request fixes of a pool.
#[derive(Clone, PartialEq, Eq)]
pub struct Setting {
    /// The signer set, rising.
    pub set: Vec<usize>,
    /// The digest of the public key.
    pub group: [u8; 64],
    /// The steering name.
    pub name: Name,
    /// The count of blocks.
    pub blocks: usize,
    /// Attempts in a block.
    pub per_block: usize,
    /// The threshold T of the key: a member verifies the T - 1 members before it.
    pub threshold: usize,
    /// The layout of the argument.
    pub layout: Layout,
    /// Bytes of a secret of the toss.
    pub secret: usize,
    /// Whether Roots and the early toss come before List.
    pub tossed: bool,
}

impl Setting {
    /// The quartets of the pool.
    pub fn quartets(&self) -> usize {
        (self.blocks * self.per_block).div_ceil(4)
    }

    /// Bytes of a party's entry in List: a node for each block, the digest of the key block and a commitment.
    pub fn entry(&self) -> usize {
        self.layout.block.digest * self.blocks + self.layout.key.digest + 64
    }

    /// Bytes of a party's entry in Roots: a root for each block and a commitment.
    pub fn rooted(&self) -> usize {
        SHORT * self.blocks + 64
    }

    /// Bytes of a party's listed entry in Link: its tie and the proof on its key block.
    pub fn tied(&self) -> usize {
        FOUR + self.layout.key_proof()
    }
}

fn long(label: &str, parts: &[&[u8]]) -> [u8; 64] {
    let mut out = [0u8; 64];
    Draw::new(label, parts).fill(&mut out);
    out
}

/// The share of a link, mu + the sum over the places p of lambda'_p E_p.
pub fn link(e: &[Fp], mu: &[Fp; 4], lambda: &[[Fp; 4]; 4]) -> [Fp; 4] {
    let mut out = *mu;
    for p in 0..4 {
        for j in 0..4 {
            out[j] += lambda[p][j] * e[p];
        }
    }
    out
}

/// Four values as bytes.
pub fn write_four(x: &[Fp; 4]) -> Vec<u8> {
    crate::wire::put_fps(x)
}

/// Four values from bytes, if each is below P.
pub fn read_four(b: &[u8]) -> Option<[Fp; 4]> {
    let mut r = Reader::new(b);
    let x = [r.fp(), r.fp(), r.fp(), r.fp()];
    if r.end() { Some(x) } else { None }
}

fn commitment(sid: &[u8; 64], party: usize, secret: &[u8]) -> [u8; 64] {
    long("glaze-joined/toss-commit", &[sid, &(party as u16).to_le_bytes(), secret])
}

/// The toss seed, once each secret opens its listed commitment. The digest is that of the session after List.
pub fn toss_seed(
    s: &Setting,
    sid: &[u8; 64],
    digest: &[u8; 64],
    list: &[u8],
    secrets: &[u8],
) -> Result<[u8; 64], Abort> {
    let (members, size) = (s.set.len(), s.entry());
    check(Abort::Form, list.len() == members * size && secrets.len() == members * s.secret)?;
    let mut opens = true;
    for p in 0..members {
        let due = commitment(sid, s.set[p], &secrets[s.secret * p..s.secret * (p + 1)]);
        opens &= same(&due, &list[size * (p + 1) - 64..size * (p + 1)]);
    }
    check(Abort::Opening, opens)?;
    Ok(long("glaze-joined/toss", &[&s.group, &s.name, digest, secrets]))
}

/// What the proof on a key block hashes first.
fn key_binding(toss: &[u8; 64], party: usize, tie: &[Fp; 4]) -> [u8; 64] {
    long("glaze-joined/key-statement", &[toss, &(party as u16).to_le_bytes(), &write_four(tie)])
}

/// A party's shares of the coins of a pool: of E by attempt, and of mu by quartet. They are wiped when dropped.
pub struct Shares {
    /// The shares of E, four for each quartet.
    pub e: Vec<Fp>,
    /// The shares of mu.
    pub mu: Vec<[Fp; 4]>,
}

impl Drop for Shares {
    fn drop(&mut self) {
        self.e.zeroize();
        self.mu.zeroize();
    }
}

/// Adds the party's share of zero: one stream for each other member under their pair key and sid, eight values for
/// each quartet, added toward a higher number and taken away toward a lower one. The keys come by place.
pub fn pad(shares: &mut Shares, pairs: &[u8], own: usize, set: &[usize], sid: &[u8; 64]) {
    for place in 0..set.len() {
        if place == own {
            continue;
        }
        let (me, other) = (set[own], set[place]);
        let (low, high) = if me < other { (me, other) } else { (other, me) };
        let (low, high) = ((low as u16).to_le_bytes(), (high as u16).to_le_bytes());
        let mut d = Draw::new("glaze-joined/pads", &[&pairs[32 * place..32 * (place + 1)], sid, &low, &high]);
        let sign = if me < other { Fp::ONE } else { -Fp::ONE };
        for g in 0..shares.mu.len() {
            for p in 0..4 {
                shares.e[4 * g + p] += sign * Fp::new(d.below(P));
            }
            for j in 0..4 {
                shares.mu[g][j] += sign * Fp::new(d.below(P));
            }
        }
    }
}

/// The step that a party takes next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Turn {
    Roots,
    Early,
    Seed,
    List,
    Toss,
    Link,
    Settle,
    Ready,
    Over,
}

fn first_turn(tossed: bool) -> Turn {
    if tossed { Turn::Roots } else { Turn::List }
}

/// One party's state through these steps. Each step runs once and in order, and a failure ends the state.
pub struct Lister {
    setting: Setting,
    place: usize,
    turn: Turn,
    /// kappa, and the bytes behind all draws: those of the run, the secret of the toss and the seed of the key block.
    kappa: Box<[i32; 128]>,
    coins: Box<[u8; 64]>,
    secret: Vec<u8>,
    key_seed: Box<[u8; 32]>,
    /// The early secret of the tossed form, and all entries of Roots.
    early: Box<[u8; SECRET]>,
    roots: Vec<u8>,
    entry: Vec<u8>,
    list: Vec<u8>,
    digest: [u8; 64],
    pool: Box<Ready>,
}

impl Drop for Lister {
    fn drop(&mut self) {
        self.kappa.zeroize();
        self.coins.zeroize();
        self.secret.zeroize();
        self.key_seed.zeroize();
        self.early.zeroize();
    }
}

impl Lister {
    /// The member at this place, with its kappa and 64 secret bytes that serve this run alone.
    pub fn new(setting: &Setting, place: usize, kappa: &[i32; 128], coins: &[u8; 64]) -> Lister {
        let (mut k, mut c) = (Box::new([0i32; 128]), Box::new([0u8; 64]));
        k.copy_from_slice(kappa);
        c.copy_from_slice(coins);
        Lister {
            setting: setting.clone(),
            place,
            turn: first_turn(setting.tossed),
            kappa: k,
            coins: c,
            secret: vec![0; setting.secret],
            key_seed: Box::new([0; 32]),
            early: Box::new([0; SECRET]),
            roots: Vec::new(),
            entry: Vec::new(),
            list: Vec::new(),
            digest: [0; 64],
            pool: Box::new(Ready::empty(setting, place)),
        }
    }

    /// Takes the turn, which stays over unless the step ends well.
    fn take(&mut self, turn: Turn) -> Result<(), Abort> {
        let due = self.turn == turn;
        self.turn = Turn::Over;
        check(Abort::OutOfTurn, due)
    }

    /// The node of one block. Its leaves are kept, with its cap or its half.
    fn block(&mut self, b: usize) -> Short {
        let (pool, k, layout) = (&mut *self.pool, self.setting.per_block, &self.setting.layout);
        let (context, size) = (toss::context(&pool.sid, pool.party, b as u32), layout.block.digest);
        let block = Block { layout: *layout, context, seed: pool.seeds[b], kappa: *self.kappa, nu: pool.nu };
        let mut pre = Vec::with_capacity(k);
        for attempt in b * k..(b + 1) * k {
            pre.push(blocks::pre(&blocks::fixed(&context, &block.seed, attempt), &pool.e, &pool.mu, attempt));
        }
        let leaves = relation::leaves(&block, (b * k) as u64, &pre);
        #[cfg(not(lean))]
        let leaves = zeroize::Zeroizing::new(leaves);
        let over = blocks::root_and_path(size, &context, &leaves, 0).0;
        pool.leaves.push(blocks::packed(size, &leaves));
        if self.setting.tossed {
            let at = self.setting.rooted() * self.place + SHORT * b;
            let (root, gamma) = (
                blocks::shorts(SHORT, &self.roots[at..at + SHORT]),
                tossed::coefficients(&pool.early, &context),
            );
            let half = tossed::half(&context, &relation::tossed::digest(&block, &root[0], &gamma), &over);
            pool.halves.extend_from_slice(&half[..SHORT]);
            return tossed::node(&context, &half[..SHORT], &tossed::call_secret(&context, &block.seed)[..]);
        }
        let (digest, cap) = relation::commit(&block);
        pool.caps.push(cap);
        blocks::node(size, &context, &digest, &over)
    }

    /// The draws of a pool, from this stream. The bytes behind it are wiped.
    fn draw(&mut self, sid: &[u8; 64], mut d: Draw) {
        self.coins.zeroize();
        d.fill(&mut self.secret[..]);
        d.fill(&mut self.key_seed[..]);
        self.pool.sid = *sid;
        for j in 0..4 {
            self.pool.nu[j] = Fp::new(d.below(P));
        }
        for b in 0..self.setting.blocks {
            d.fill(&mut self.pool.seeds[b]);
        }
    }

    /// Roots, in the tossed form: the root of each block and the commitment to the early secret.
    pub fn roots(&mut self, sid: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        self.take(Turn::Roots)?;
        let party = self.pool.party;
        let mut d = Draw::new("glaze-tossed/roots", &[&self.coins[..], sid, &(party as u16).to_le_bytes()]);
        d.fill(&mut self.early[..]);
        self.draw(sid, d);
        let (pool, layout, size) = (&mut *self.pool, &self.setting.layout, self.setting.rooted());
        // The halves get their room at once, since a vector that grows leaves copies behind.
        let mut entry = Vec::with_capacity(size);
        pool.halves = Vec::with_capacity(size);
        for b in 0..self.setting.blocks {
            let context = toss::context(sid, party, b as u32);
            let block =
                Block { layout: *layout, context, seed: pool.seeds[b], kappa: *self.kappa, nu: pool.nu };
            let (root, cap) = relation::tossed::root(&block);
            entry.extend_from_slice(&root[..SHORT]);
            pool.caps.push(cap);
        }
        entry.extend_from_slice(&tossed::early_commit(sid, party, &self.early[..]));
        ct::open_slice(&entry);
        self.entry = entry.clone();
        self.turn = Turn::Early;
        Ok(entry)
    }

    /// The early toss, on all entries of Roots and the digest after them: the early secret, if the own entry stands at
    /// its place.
    pub fn early(&mut self, roots: &[u8], digest: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        self.take(Turn::Early)?;
        let size = self.setting.rooted();
        check(Abort::Form, roots.len() == self.setting.set.len() * size)?;
        check(Abort::OwnEntry, same(&roots[size * self.place..size * (self.place + 1)], &self.entry))?;
        (self.roots, self.digest) = (roots.to_vec(), *digest);
        let secret = self.early.to_vec();
        ct::open_slice(&secret);
        self.turn = Turn::Seed;
        Ok(secret)
    }

    /// The early seed, once each early secret opens its commitment. List follows.
    pub fn seed(&mut self, secrets: &[u8]) -> Result<(), Abort> {
        self.take(Turn::Seed)?;
        let (s, size, mut opens) = (&self.setting, self.setting.rooted(), true);
        check(Abort::Form, secrets.len() == s.set.len() * SECRET)?;
        for p in 0..s.set.len() {
            let due = tossed::early_commit(&self.pool.sid, s.set[p], &secrets[SECRET * p..SECRET * (p + 1)]);
            opens &= same(&due, &self.roots[size * (p + 1) - 64..size * (p + 1)]);
        }
        check(Abort::Opening, opens)?;
        self.pool.early = tossed::early(&s.group, &s.name, &self.digest, secrets);
        self.turn = Turn::List;
        Ok(())
    }

    /// List, on the padded shares: the party's entry.
    pub fn list(&mut self, sid: &[u8; 64], mut shares: Shares) -> Result<Vec<u8>, Abort> {
        self.take(Turn::List)?;
        let (quartets, party) = (self.setting.quartets(), self.pool.party);
        check(Abort::OutOfTurn, shares.mu.len() == quartets && shares.e.len() == 4 * quartets)?;
        if !self.setting.tossed {
            let d = Draw::new("glaze-joined/list", &[&self.coins[..], sid, &(party as u16).to_le_bytes()]);
            self.draw(sid, d);
        }
        core::mem::swap(&mut self.pool.e, &mut shares.e);
        core::mem::swap(&mut self.pool.mu, &mut shares.mu);
        let mut entry = Vec::with_capacity(self.setting.entry());
        for b in 0..self.setting.blocks {
            entry.extend_from_slice(&self.block(b)[..self.setting.layout.block.digest]);
        }
        let (context, layout) = (toss::context(sid, party, KEY_BLOCK), &self.setting.layout);
        let block =
            Block { layout: *layout, context, seed: *self.key_seed, kappa: *self.kappa, nu: self.pool.nu };
        entry.extend_from_slice(&keyblock::commit(&block)[..layout.key.digest]);
        entry.extend_from_slice(&commitment(sid, party, &self.secret[..]));
        ct::open_slice(&entry);
        self.entry = entry.clone();
        self.turn = Turn::Toss;
        Ok(entry)
    }

    /// Whether a list has its length and the own entry at the own place.
    pub(crate) fn listed_in(&self, list: &[u8]) -> bool {
        let size = self.setting.entry();
        list.len() == self.setting.set.len() * size
            && same(&list[size * self.place..size * (self.place + 1)], &self.entry)
    }

    /// Toss, on all entries and the digest after them: the party's secret, if its own entry stands at its place.
    pub fn toss(&mut self, list: &[u8], digest: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        self.take(Turn::Toss)?;
        let size = self.setting.entry();
        check(Abort::Form, list.len() == self.setting.set.len() * size)?;
        check(Abort::OwnEntry, same(&list[size * self.place..size * (self.place + 1)], &self.entry))?;
        (self.list, self.digest) = (list.to_vec(), *digest);
        let secret = self.secret.to_vec();
        ct::open_slice(&secret);
        self.turn = Turn::Link;
        Ok(secret)
    }

    /// Link, on all secrets: the toss seed, the party's shares of the links, and its tie with the proof on its key block.
    #[allow(clippy::type_complexity)]
    pub fn link(&mut self, secrets: &[u8]) -> Result<([u8; 64], Vec<Fp>, Vec<u8>), Abort> {
        self.take(Turn::Link)?;
        let seed = toss_seed(&self.setting, &self.pool.sid, &self.digest, &self.list, secrets)?;
        let (pool, lambda) = (&mut *self.pool, toss::lambda(&seed));
        let mut shares = Vec::with_capacity(pool.e.len());
        for g in 0..pool.mu.len() {
            let l = ct::open(link(&pool.e[4 * g..4 * g + 4], &pool.mu[g], &lambda));
            pool.own_links.push(l);
            shares.extend_from_slice(&l);
        }
        let upsilon = toss::upsilon(&seed, pool.party);
        let tie = ct::open(keyblock::tie(&self.kappa, &pool.nu, &upsilon));
        let (context, layout) = (toss::context(&pool.sid, pool.party, KEY_BLOCK), self.setting.layout);
        let block = Block { layout, context, seed: *self.key_seed, kappa: *self.kappa, nu: pool.nu };
        let proof = keyblock::prove(&block, &key_binding(&seed, pool.party, &tie), &upsilon);
        self.key_seed.zeroize();
        let mut entry = write_four(&tie);
        entry.extend_from_slice(&proof.map_err(|_| Abort::Draw)?);
        (pool.toss, pool.ties[self.place]) = (seed, tie);
        self.turn = Turn::Settle;
        Ok((seed, shares, entry))
    }

    /// Whether the proof of the member at place p holds. Its tie is kept, and a failure ends the state.
    fn accepts(&mut self, p: usize, entry: &[u8]) -> bool {
        let (end, layout, pool) =
            (self.setting.entry() * (p + 1) - 64, &self.setting.layout, &mut *self.pool);
        let Some(tie) = read_four(&entry[..FOUR]) else { return false };
        let (party, mut digest) = (self.setting.set[p], [0u8; 64]);
        digest[..layout.key.digest].copy_from_slice(&self.list[end - layout.key.digest..end]);
        let context = toss::context(&pool.sid, party, KEY_BLOCK);
        let (binding, upsilon) = (key_binding(&pool.toss, party, &tie), toss::upsilon(&pool.toss, party));
        pool.ties[p] = tie;
        keyblock::verify(layout, &context, &digest, &binding, &upsilon, &tie, &entry[FOUR..])
    }

    /// The nodes that the member at place p listed.
    fn nodes(&self, p: usize) -> Vec<u8> {
        let (at, size) = (self.setting.entry() * p, self.setting.layout.block.digest);
        self.list[at..at + size * self.setting.blocks].to_vec()
    }

    /// The reply to Link: the links, which the final check then tests, and the entries of all members. The party goes
    /// on only if the proofs of the members that it verifies hold.
    pub fn settle(&mut self, links: &[Fp], entries: &[u8]) -> Result<(), Abort> {
        self.take(Turn::Settle)?;
        let (members, tied) = (self.setting.set.len(), self.setting.tied());
        check(Abort::Form, links.len() == self.pool.e.len() && entries.len() == members * tied)?;
        let (places, mut hold) = (blocks::verified(self.place, members, self.setting.threshold), true);
        for i in 0..places.len() {
            let p = places[i];
            hold &= self.accepts(p, &entries[tied * p..tied * (p + 1)]);
            self.pool.nodes[p] = self.nodes(p);
        }
        check(Abort::Opening, hold)?;
        self.pool.nodes[self.place] = self.nodes(self.place);
        if self.setting.tossed {
            let size = self.setting.rooted();
            for p in 0..members {
                self.pool.nodes[p] = self.nodes(p);
            }
            for i in 0..places.len() {
                self.pool.roots[places[i]] =
                    self.roots[size * places[i]..size * (places[i] + 1) - 64].to_vec();
            }
            self.roots = Vec::new();
        }
        for g in 0..links.len() / 4 {
            self.pool.links.push([links[4 * g], links[4 * g + 1], links[4 * g + 2], links[4 * g + 3]]);
        }
        self.list = Vec::new();
        self.turn = Turn::Ready;
        Ok(())
    }

    /// The ready pool, once the final check has passed with this last digest.
    pub fn ready(&mut self, last: &[u8; 64]) -> Result<Box<Ready>, Abort> {
        self.take(Turn::Ready)?;
        let mut pool = core::mem::replace(&mut self.pool, Box::new(Ready::empty(&self.setting, self.place)));
        pool.last = *last;
        Ok(pool)
    }
}
