//! A holder's steps before any message: Name, both engines, Roots, Toss, and Echo with the deposits of a helper.
use super::Roots;
use super::Shape;
use super::Sizes;
use super::binary::Big;
use super::blocks::Block;
use super::blocks::Series;
use super::blocks::listed;

use super::powers;
use super::powers::Powers;
use super::values;
use super::values::Held;
use super::values::Values;
use crate::STACK;
use crate::key::Key;
use crate::session::DRAW_SEED;
use crate::session::draws;
use crate::session::fix;
use crate::session::masked_leaf;
use crate::session::own_kappa;
use crate::session::parts;
use core::mem::replace;
use pingo::Abort;
use pingo::engine;
use pingo::engine::Coins;
use pingo::engine::Engine;
use pingo::engine::Parts;
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::memory::Wiped;
use pingo::names;
use pingo::names::KAPPA_SIZES;
use pingo::tree;
use pingo::unboxed;
use pingo::wire;
use pingo::wire::Reader;
use std::sync::Arc;
use zeroize::Zeroize;
use zeroize::Zeroizing;

#[allow(clippy::large_enum_variant)]
enum Coin {
    Running(Engine),
    Passed(Coins),
}

enum Power {
    Running(Box<Powers>),
    Passed(Values),
}

/// Both engines, and the round whose reply comes next. The room of larger states keeps old bytes of the stack, so a
/// pool wipes the whole box.
pub(super) struct Engines {
    pid: Digest,
    round: usize,
    coins: Coin,
    powers: Power,
}

/// What a holder has once it has passed both engines.
pub(super) struct Passed {
    pub pid: Digest,
    pub coins: Coins,
    pub held: Held,
    /// A signer's series and blocks.
    pub series: Vec<Series>,
    pub blocks: Vec<Block>,
}

/// Wipes both lists, whose unused words can hold old bytes of the stack.
impl Drop for Passed {
    fn drop(&mut self) {
        self.series.clear();
        self.series.zeroize();
        self.blocks.clear();
        self.blocks.zeroize();
    }
}

/// The same as a pool holds it. Its padding keeps old bytes of the stack, so the whole box is wiped.
type Kept = Wiped<Passed>;

/// What a signer adds at the toss.
pub(super) struct Ready {
    pub pool: Kept,
    pub tr: Digest,
    /// The root of each series, by signer.
    pub roots: Vec<Vec<Digest>>,
    /// Its values for 1 in both fields and for each kappa, less its hand pads.
    pub one: Zeroizing<Vec<Fe>>,
    pub twin: Zeroizing<Vec<Big>>,
    pub kappa: Values,
}

pub(super) enum Stage {
    Named(Vec<u8>, Seed),
    Engines(Wiped<Engines>),
    /// With the own message of Roots, which is empty at a helper.
    Rooted(Kept, Vec<u8>),
    Tossed(Kept, Box<(Digest, Fe)>, Vec<Roots>),
    Echoed(Box<Ready>),
    Ready(Box<Ready>),
    Ended,
}

/// The box of the stage. The smaller stages leave unset bytes, which a move of the pool would copy, so it is wiped whole.
type Room = Wiped<Stage>;

/// One holder's pool.
pub struct Pool {
    pub(super) key: Arc<Key>,
    pub(super) z: Sizes,
    pub(super) stage: Room,
    #[cfg(feature = "dealer")]
    dealt: Option<Vec<u16>>,
    #[cfg(feature = "lab")]
    pub(super) cheat: super::lab::Cheat,
}

/// The tag of one holder for a signer, under their pair key. other is the place of the other end.
fn tag(p: Parts, other: usize, pid: &Digest, from: usize, to: usize, tr: &Digest) -> [u8; 32] {
    let (mut name, mut out) = (names::input(pid, &[p.set[from], p.set[to]]), [0u8; 32]);
    name.extend_from_slice(tr);
    values::with(p, other, "pingo/helped-echo", &name).squeeze(&mut out);
    out
}

/// The points of the folding coins.
fn first_coins(p: Parts, pid: &Digest, series: usize) -> Values {
    let mut z = Zeroizing::new(Vec::with_capacity(series));
    for s in 0..series {
        z.push(values::coin(p, pid, s));
    }
    z
}

/// The value at x of the polynomial with these coefficients.
fn horner(all: &[Fe], x: u64) -> Fe {
    let mut value = Fe::ZERO;
    for i in 0..all.len() {
        value = value * Fe::small(x) + all[all.len() - 1 - i];
    }
    value
}

/// Appends a tag for each other signer.
fn add_tags(p: Parts, signers: usize, pid: &Digest, tr: &Digest, out: &mut Vec<u8>) {
    for a in 0..signers {
        if a != p.place {
            out.extend_from_slice(&tag(p, a, pid, p.place, a, tr));
        }
    }
}

/// Appends the deposits for each series and block.
fn add_deposits(p: Parts, z: &Sizes, held: &Held, out: &mut Vec<u8>) {
    for s in 0..z.series {
        let (prime, binary) = held.of_series(p, s, &held.screens(p, s));
        out.extend_from_slice(&values::write(&prime));
        write_big(&binary, out);
    }
    for b in 0..z.series * z.blocks {
        write_big(&held.of_block(p, b, z.attempts), out);
    }
}

/// Zero just if each tag is the one of its holder on tr.
fn gap(p: Parts, holders: usize, pid: &Digest, tr: &Digest, tags: &[u8]) -> u8 {
    let mut differs = 0;
    for m in 0..holders - 1 {
        let other = if m < p.place { m } else { m + 1 };
        let want = Zeroizing::new(tag(p, other, pid, other, p.place, tr));
        for i in 0..32 {
            differs |= want[i] ^ tags[32 * m + i];
        }
    }
    differs
}

/// The roots of each signer.
fn tops(mut roots: Vec<Roots>) -> Vec<Vec<Digest>> {
    let mut kept = Vec::with_capacity(roots.len());
    for a in 0..roots.len() {
        kept.push(core::mem::take(&mut roots[a].roots));
    }
    kept
}

/// One step of the engine for coins, or none if it has passed. It appends the message.
fn coins(p: Parts, now: Coin, reply: &[u8], out: &mut Vec<u8>) -> Result<Coin, Abort> {
    match now {
        Coin::Passed(c) => Ok(Coin::Passed(c)),
        Coin::Running(e) => match e.step_on(&p, reply)? {
            engine::Next::Pass(c) => Ok(Coin::Passed(c)),
            engine::Next::Send(e, message) => {
                out.extend_from_slice(&message);
                Ok(Coin::Running(e))
            }
        },
    }
}

/// The same for the powers.
fn power(p: Parts, now: Power, reply: &[u8], out: &mut Vec<u8>) -> Result<Power, Abort> {
    match now {
        Power::Passed(v) => Ok(Power::Passed(v)),
        Power::Running(e) => match e.step(p, reply)? {
            powers::Next::Pass(v) => Ok(Power::Passed(v)),
            powers::Next::Send(e, message) => {
                out.extend_from_slice(&message);
                Ok(Power::Running(e))
            }
        },
    }
}

fn read_all(key: &Key, z: &Sizes, messages: &[Vec<u8>]) -> Result<Vec<Roots>, Abort> {
    let (mut out, mut fine) = (Vec::with_capacity(messages.len()), true);
    for a in 0..messages.len() {
        match super::read_roots(&key.group.d, z, &messages[a]) {
            Ok(r) => out.push(r),
            Err(_) => fine = false,
        }
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

/// Appends values of L as they are sent.
pub(super) fn write_big(values: &[Big], out: &mut Vec<u8>) {
    let from = out.len();
    for x in 0..values.len() {
        out.extend_from_slice(&values[x].encode());
    }
    ct::open_slice(&out[from..]);
}

impl Pool {
    /// Name. The request names holders, signers, form and counts. The reply is a hash of 64 fresh secret bytes. The
    /// caller names the most series, blocks of a series and attempts of a block that it allows.
    pub fn name(
        key: Arc<Key>,
        request: &[u8],
        most: [usize; 3],
        fresh: &[u8; 64],
    ) -> Result<(Pool, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let forms = key.group.plan.forms();
            let (d, mut r) = (&key.group.d, Reader::new(request));
            r.take(2 * (d.row.t + d.row.active))?;
            let form = r.array::<1>()?[0];
            let s =
                Shape { coin: form == 2, series: r.number()?, blocks: r.number()?, attempts: r.number()? };
            r.done()?;
            if request != super::request(&key.set, &key.active, s)
                || forms & form == 0
                || !s.fine()
                || s.series > most[0]
                || s.blocks > most[1]
                || s.attempts > most[2]
            {
                return Err(Abort::Refused);
            }
            let fresh = ct::open(pingo::hash::bytes::<32>("pingo/fresh", &[fresh]));
            let pool = Pool {
                z: Sizes::new(d, s),
                key,
                stage: Room::new(Stage::Named(request.to_vec(), fresh)),
                #[cfg(feature = "dealer")]
                dealt: None,
                #[cfg(feature = "lab")]
                cheat: Default::default(),
            };
            Ok((pool, fresh.to_vec()))
        })
    }

    /// Whether this holder signs in the pool.
    pub fn signs(&self) -> bool {
        self.key.place < self.z.signers
    }

    /// The engines begin. The request is the list of all fresh bytes, by place.
    pub fn start(&mut self, list: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Named(request, fresh) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let (key, at) = (&*self.key, 32 * self.key.place);
            if list.len() != 32 * self.z.holders {
                return Err(Abort::Malformed);
            }
            if list[at..at + 32] != fresh[..] {
                return Err(Abort::Refused);
            }
            let (pid, p) = (names::pool(&key.group.kid, &request, list), parts(key));
            let (coins, mut out) = Engine::start_on(&p, &pid, self.z.layout())?;
            let mut powers = Power::Passed(Zeroizing::new(Vec::new()));
            if self.z.coin {
                let z = first_coins(p, &pid, self.z.series);
                let (e, more) = Powers::start(p, &pid, values::blind(p, &pid), z);
                #[cfg(feature = "lab")]
                let e = self.cheat.powers(e);
                out.extend_from_slice(&more);
                powers = Power::Running(e);
            }
            *self.stage =
                Stage::Engines(Wiped::new(Engines { pid, round: 1, coins: Coin::Running(coins), powers }));
            Ok(out)
        })
    }

    /// Whether the engines have sent their last message, so that the next reply goes to roots.
    pub fn roots_due(&self) -> bool {
        matches!(&*self.stage, Stage::Engines(e) if e.round == self.z.rounds(&self.key.group.d))
    }

    /// Takes the reply to a round of the engines, which must be the last or not, as the caller says.
    fn advance(&mut self, reply: &[u8], last: bool) -> Result<(Engines, Vec<u8>), Abort> {
        let due = self.roots_due();
        let Stage::Engines(e) = replace(&mut *self.stage, Stage::Ended) else { return Err(Abort::Refused) };
        if due != last {
            return Err(Abort::Refused);
        }
        let (p, mut r, mut out) = (parts(&self.key), Reader::new(reply), Vec::new());
        let first = r.take(self.z.of_coins(&self.key.group.d, e.round).1)?;
        let second = r.take(self.z.of_powers(e.round).1)?;
        r.done()?;
        let Engines { pid, round, coins: c, powers: w } = unboxed!(e);
        let c = coins(p, c, first, &mut out)?;
        let w = power(p, w, second, &mut out)?;
        Ok((Engines { pid, round: round + 1, coins: c, powers: w }, out))
    }

    /// The engines go on with a reply, any but the last.
    pub fn engines(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (e, out) = self.advance(reply, false)?;
            *self.stage = Stage::Engines(Wiped::new(e));
            Ok(out)
        })
    }

    /// Roots. The request is the last reply of the engines, on which the holder must have passed both. A signer
    /// replies with its masked kappa and a root for each series, and a helper with nothing.
    pub fn roots(&mut self, reply: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let e = self.advance(reply, true)?.0;
            let (Coin::Passed(coins), Power::Passed(powers)) = (e.coins, e.powers) else {
                return Err(Abort::Refused);
            };
            #[cfg(feature = "dealer")]
            let coins = Coins { masked: self.dealt.take().unwrap_or(coins.masked), digest: coins.digest };
            let held = Held::new(parts(&self.key), &e.pid, self.z, powers);
            #[cfg(feature = "lab")]
            let held = held.without(self.cheat.off);
            let mut pool = Passed { pid: e.pid, coins, held, series: Vec::new(), blocks: Vec::new() };
            let mut out = Vec::new();
            if self.signs() {
                self.mask_kappa(&pool.pid, &mut out)?;
                // A list that grows would free its shorter forms unwiped.
                pool.series = Vec::with_capacity(self.z.series);
                pool.blocks = Vec::with_capacity(self.z.layout().blocks);
                for s in 0..self.z.series {
                    self.root(&mut pool, s, fresh, &mut out);
                }
            }
            *self.stage = Stage::Rooted(Kept::new(pool), out.clone());
            Ok(out)
        })
    }

    /// Appends the masked kappa.
    fn mask_kappa(&self, pid: &Digest, out: &mut Vec<u8>) -> Result<(), Abort> {
        let (key, extra) = (&*self.key, self.key.group.d.extra);
        let (mask, own) = (values::kappa_known(parts(key), pid), Zeroizing::new(own_kappa(key, 0)?));
        let mut masked = Zeroizing::new(Vec::with_capacity(own.len()));
        for i in 0..own.len() {
            masked.push(own[i] as i128 + mask.ints[i]);
        }
        #[cfg(feature = "lab")]
        self.cheat.lengthen(1, &mut masked);
        if !ct::open(wire::masked_fit(&masked, &KAPPA_SIZES, extra)) {
            return Err(Abort::Own);
        }
        ct::open_slice(&masked);
        wire::pack_masked(&masked, &KAPPA_SIZES, extra, out);
        Ok(())
    }

    /// Makes the blocks and the tree of a series, and appends its root.
    fn root(&self, pool: &mut Passed, s: usize, fresh: &Seed, out: &mut Vec<u8>) {
        let (key, z, party) = (&*self.key, &self.z, self.key.party());
        let mask = values::early_known(parts(key), &pool.pid, s);
        let mut leaves = Vec::with_capacity(z.blocks * z.attempts);
        for b in s * z.blocks..(s + 1) * z.blocks {
            let seed = Box::new(Zeroizing::new(draws(key, &pool.pid, b, DRAW_SEED, fresh).key()));
            let (fixed, salts) = fix(key, &pool.pid, b, &seed, z.attempts);
            let name = names::input(&pool.pid, &[b, party]);
            for k in 0..z.attempts {
                leaves.push(names::leaf(&name, k, &salts[k], &masked_leaf(&fixed[k], &mask)));
            }
            pool.blocks.push(Block::Rooted(seed));
        }
        // A leaf is a salted digest, which a path may show.
        ct::open_slice(&leaves);
        let nodes = tree::build(&names::input(&pool.pid, &[s, party]), &leaves);
        out.extend_from_slice(&nodes[1]);
        pool.series.push(Series::Open(Box::new((mask, nodes)), None));
    }

    /// Toss. A signer gets the messages of Roots of the other signers, and a helper the digest of all. The reply is
    /// the holder's point of the toss.
    pub fn toss(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Rooted(pool, own) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let (key, mut roots, mut r) = (&*self.key, Vec::new(), Reader::new(request));
            let digest = if self.signs() {
                let messages = listed(&self.z, key.place, &own, &mut r)?;
                r.done()?;
                roots = read_all(key, &self.z, &messages)?;
                names::list(&pool.pid, &messages)
            } else {
                let digest = r.array::<64>()?;
                r.done()?;
                digest
            };
            let lst = super::list(&pool.pid, &digest);
            let point = ct::open(key.seeds.common("pingo/toss", &lst));
            *self.stage = Stage::Tossed(pool, Box::new((lst, point)), roots);
            Ok(point.encode().to_vec())
        })
    }

    /// Echo. The request holds the f + 1 coefficients of a polynomial through the holder's point. The reply is a tag
    /// for each other signer, and at a helper then its deposits, after which it holds no pool.
    pub fn echo(&mut self, coefficients: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Tossed(pool, toss, roots) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            let (p, z) = (parts(&self.key), &self.z);
            let value = horner(&values::read(coefficients, z.signers)?, p.place as u64 + 1);
            #[cfg(feature = "lab")]
            let value = if self.cheat.holds(super::lab::POINT) { value } else { toss.1 };
            if value != toss.1 {
                return Err(Abort::Test);
            }
            let tr = names::turn(&toss.0, &pool.coins, coefficients);
            let mut out = Vec::with_capacity(self.echo_len());
            add_tags(p, z.signers, &pool.pid, &tr, &mut out);
            ct::open_slice(&out);
            let (one, twin) = pool.held.of_pool(p);
            if !self.signs() {
                out.extend_from_slice(&values::write(&one));
                write_big(&twin, &mut out);
                add_deposits(p, z, &pool.held, &mut out);
                return Ok(out);
            }
            let kappa = Zeroizing::new(super::kappas(&roots, &one));
            let one = Zeroizing::new(vec![one[0]]);
            *self.stage = Stage::Echoed(Box::new(Ready { pool, tr, roots: tops(roots), one, twin, kappa }));
            Ok(out)
        })
    }

    /// Room for the reply to Echo.
    fn echo_len(&self) -> usize {
        if self.signs() { 32 * self.z.signers } else { 32 * self.z.signers + self.z.deposits() }
    }

    /// Ready, at a signer. The message holds the tag of each other holder, by place, on this signer's tr.
    pub fn ready(&mut self, tags: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Stage::Echoed(ready) = replace(&mut *self.stage, Stage::Ended) else {
                return Err(Abort::Refused);
            };
            if tags.len() != 32 * (self.z.holders - 1) {
                return Err(Abort::Malformed);
            }
            let differs = gap(parts(&self.key), self.z.holders, &ready.pool.pid, &ready.tr, tags);
            let wrong = ct::open(core::hint::black_box(differs) != 0);
            #[cfg(feature = "lab")]
            let wrong = wrong && self.cheat.holds(super::lab::ECHO);
            if wrong {
                return Err(Abort::Test);
            }
            *self.stage = Stage::Ready(ready);
            Ok(())
        })
    }
}

#[cfg(feature = "dealer")]
impl Pool {
    /// The name of the pool, while the engines run.
    pub fn pid(&self) -> Option<Digest> {
        if let Stage::Engines(e) = &*self.stage { Some(e.pid) } else { None }
    }

    /// Takes these masked coins at Roots, in place of those of the engine.
    pub fn deal(&mut self, masked: Vec<u16>) {
        self.dealt = Some(masked);
    }
}

#[cfg(feature = "lab")]
impl Pool {
    /// The values that the engine for the powers keeps from its last message, which a cheater knows.
    pub fn kept(&self) -> Option<Vec<Fe>> {
        let Stage::Engines(e) = &*self.stage else { return None };
        if let Power::Running(p) = &e.powers { Some(p.kept()) } else { None }
    }

    /// The points of the powers, after Roots.
    pub fn powers(&self) -> Option<Vec<Fe>> {
        if let Stage::Rooted(pool, _) = &*self.stage { Some(pool.held.powers.to_vec()) } else { None }
    }
}

impl Ready {
    /// The bytes of the pool with its boxes, of its values for 1 and kappa and of the heads of roots. The boxes of the stage
    /// and of Passed each hold the head of a list too.
    pub(super) fn stored(&self) -> usize {
        let boxes = size_of::<Pool>() + size_of::<Stage>() + size_of::<Passed>() + size_of::<Ready>();
        let values =
            32 * (self.kappa.capacity() + self.one.capacity()) + size_of::<Big>() * self.twin.capacity();
        boxes + values + size_of::<Vec<Digest>>() * (2 + self.roots.capacity())
    }
}
