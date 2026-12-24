//! Key generation for helped Gyre: helpers make an ML-DSA-65 key that no coalition within the corruption
//! bounds knows, with FIPS 204's distribution for s1 and s2, and leave each holder what the signing rounds need.
//!
//! Parties are numbered from 0. In setting A party p is holder p and helper p, T >= 2, N >= 2T - 1 and h = T - 1. In
//! setting B helpers are parties 0 to m - 1 and holder j is party m + j; helpers keep no share of s1 at the end. All
//! talk through one coordinator, whose step (relay) keeps no state. The first message to every party is the task.
//!
//! Phases: (1, 2) links: pair keys, and run keys from fresh ML-KEM keys; (3) each holder deals its K_i, and each
//! helper a blind, as a share and a level (levels.rs); then on the helpers alone: (4) the circuit's batch on the
//! engine; (5) its kept coin sharings give a coin, and an echo on it follows; (6) the two combinations of the test of
//! form open; (7) rho opens as points under MACs, then (8) t; (9) the products' batch gives sigma_i = K_i * Sigma,
//! and its last reply carries a MAC on kid to each other helper and, in setting B, the hand-off: points less masks
//! of degree T - 1, for the holders, after which the helper erases its points. (10) The last delivery: a helper keeps
//! its key once every other helper's MAC on kid holds, and in setting A its points are its Shamir shares of degree
//! T - 1; a holder of setting B accepts when every helper's MAC on its hand-off holds, and interpolates its shares.
//! The MACs of (9) also cover the key's image (image.rs), which sender and receiver each form on their own build.
use crate::engine::{self, Helper};
use crate::extension::F11;
use crate::field::{add, mul, sub};
use crate::hash::{self, Digest};
use crate::image::image;
use crate::key::{self, HelperKey, HolderKey, MOST, N1, N2, Public, SET, V_LEN};
use crate::keycircuit::{COINS, KeyCircuit, Sigmas, slots_of};
use crate::levels::{self, BLIND, Form, Refusal, Use};
use crate::links::{self, Linking, Links};
use crate::pack::{Geometry, dot};
use crate::wire::{Abort, Reader, Writer, same};
use alloc::boxed::Box;
use alloc::vec::Vec;
use zeroize::{Zeroize, Zeroizing};

/// Values of a holder's K in F^284.
pub const K_VALUES: usize = 11 * V_LEN;
/// Values of sigma_i: 256 elements of F.
pub const SIGMA_VALUES: usize = 11 * 256;

/// Tags of the replies that are not the engine's (whose tags are 1 to 4).
const LINK_FIRST: u8 = 16;
const LINK_SECOND: u8 = 17;
const DEAL: u8 = 18;
const OPEN: u8 = 19;
const SEAL: u8 = 20;
const FINAL: u8 = 21;

/// Stages of MACs on opened points and on kid.
const RHO_STAGE: u32 = 0;
const T_STAGE: u32 = 1;
const KID_STAGE: u32 = 2;
const HAND_STAGE: u32 = 3;
const FORM_COIN_STAGE: u32 = 4;

/// The shape of a key: its holders, its helpers, and how many of each may be corrupt.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Committee {
    /// Holders N.
    pub holders: usize,
    /// Signers T; at most T - 1 holders are corrupt.
    pub threshold: usize,
    /// Helpers m.
    pub helpers: usize,
    /// Corrupt helpers borne, h.
    pub corrupt: usize,
    /// Lanes k of a signing batch.
    pub lanes: usize,
    /// The level k' of the helpers' points of each K_i.
    pub level: usize,
    /// Setting A: the holders are the helpers.
    pub shared: bool,
}

impl Committee {
    /// Setting A: N holders that are also the helpers, T >= 2, N >= 2T - 1, h = T - 1, lanes k and level k'.
    pub fn setting_a(holders: usize, threshold: usize, lanes: usize, level: usize) -> Option<Committee> {
        if threshold < 2 {
            return None;
        }
        let c = Committee {
            holders,
            threshold,
            helpers: holders,
            corrupt: threshold - 1,
            lanes,
            level,
            shared: true,
        };
        if c.valid() { Some(c) } else { None }
    }

    /// Setting B: N holders (T - 1 corrupt) and m helpers (h corrupt, h < m / 2) that keep no share of s1.
    pub fn setting_b(
        holders: usize,
        threshold: usize,
        helpers: usize,
        corrupt: usize,
        lanes: usize,
        level: usize,
    ) -> Option<Committee> {
        let c = Committee { holders, threshold, helpers, corrupt, lanes, level, shared: false };
        if c.valid() { Some(c) } else { None }
    }

    /// The rules of the key's public data, two helpers or more, a level at which all m helpers meet the rule of a
    /// hand-off, m > d + h + k' - 1 (so the level's degree k' + h - 1 stays below the m - h honest points, and
    /// 2 d < m), and in setting A helpers that are the N >= 2T - 1 holders with h = T - 1.
    fn valid(&self) -> bool {
        let (n, t, m, h, k, level) =
            (self.holders, self.threshold, self.helpers, self.corrupt, self.lanes, self.level);
        let counts = t >= 1 && t <= n && n <= MOST && m <= key::MOST_HELPERS && h <= m && level <= m;
        let shape = counts && m >= 2 && k >= 1 && k <= h + 1 && level >= k && 2 * h + k + level - 2 < m;
        shape && (!self.shared || (t >= 2 && m == n && h + 1 == t && n + 1 >= 2 * t))
    }

    /// All parties: N in setting A, m + N in setting B.
    pub fn parties(&self) -> usize {
        if self.shared { self.holders } else { self.helpers + self.holders }
    }

    /// Whether party p is a helper.
    pub fn is_helper(&self, p: usize) -> bool {
        p < self.helpers
    }

    /// Whether party p is a holder.
    pub fn is_holder(&self, p: usize) -> bool {
        self.shared || p >= self.helpers
    }

    /// The party of holder j.
    pub fn holder_party(&self, j: usize) -> usize {
        if self.shared { j } else { self.helpers + j }
    }

    /// The holder number of party p, which must be a holder.
    fn holder_of(&self, p: usize) -> usize {
        if self.shared { p } else { p - self.helpers }
    }

    /// [N, T, m, h, k, k'], as key::Public takes it.
    pub fn shape(&self) -> [usize; 6] {
        [self.holders, self.threshold, self.helpers, self.corrupt, self.lanes, self.level]
    }

    /// The tables of a batch on all helpers with one lane.
    pub fn geometry(&self) -> Option<Geometry> {
        Geometry::new(self.helpers, self.corrupt, 1)
    }

    /// The values that party p deals: its K if it holds, then a blind if it helps.
    pub fn dealt_values(&self, p: usize) -> usize {
        let k = if self.is_holder(p) { K_VALUES } else { 0 };
        k + if self.is_helper(p) { BLIND } else { 0 }
    }

    /// The helpers that take their points of party p's dealing from streams.
    pub fn seeds(&self, p: usize) -> Vec<usize> {
        let holder = if self.is_holder(p) { self.holder_of(p) } else { 0 };
        levels::seeded(self.helpers, self.corrupt, p, self.is_helper(p), holder)
    }

    /// The values that party p sends to helper b in its dealing.
    pub fn sent(&self, p: usize, b: usize) -> usize {
        if p == b || levels::is_seeded(&self.seeds(p), b) { 0 } else { 2 * self.dealt_values(p) }
    }

    /// The values that a helper hands to the holders in setting B: s1 and every sigma_i.
    pub fn handed(&self) -> usize {
        N1 + self.holders * SIGMA_VALUES
    }

    /// The numbers of the shape in bytes.
    fn bytes(&self) -> Vec<u8> {
        let shape = self.shape();
        let mut out = Vec::with_capacity(28);
        for i in 0..6 {
            out.extend_from_slice(&(shape[i] as u32).to_le_bytes());
        }
        out.push(self.shared as u8);
        out
    }
}

/// Where a party stands. It fills eight bytes, so that a move of the party copies no unset byte beside it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u64)]
pub enum Step {
    /// Waits for the task.
    Start,
    /// Waits for the other parties' fresh keys and ciphertexts.
    Keys,
    /// Waits for the ciphertexts under its fresh key and their MACs.
    Ciphers,
    /// Waits for its points of every dealing.
    Deals,
    /// Waits for a message of the circuit's batch.
    Circuit,
    /// Waits for the opened coin sharings.
    Coin,
    /// Waits for the echo on the coin of the test of form.
    CoinEcho,
    /// Waits for the opened combinations.
    Form,
    /// Waits for the points of rho.
    Rho,
    /// Waits for the points of t.
    Vector,
    /// Waits for a message of the products' batch.
    Products,
    /// Waits for the last delivery: the echo on kid, or a holder's hand-off in setting B.
    Final,
    /// Holds its keys.
    Done,
    /// Stopped.
    Failed,
}

/// A message with its tag first.
fn tagged(tag: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + body.len());
    out.push(tag);
    out.extend_from_slice(body);
    out
}

/// The MAC from party from to party to on a stage, a digest and a body.
fn seal_mac(
    key: &[u8; 32],
    run: &Digest,
    (from, to): (usize, usize),
    stage: u32,
    digest: &Digest,
    body: &[u8],
) -> [u8; 32] {
    let (a, b, s) = ((from as u32).to_le_bytes(), (to as u32).to_le_bytes(), stage.to_le_bytes());
    hash::short(b"gyre-helped/seal", &[key, run, &a, &b, &s, digest, body])
}

/// Reads m lists of n values, as a broadcast holds them.
fn read_lists(incoming: &[u8], m: usize, n: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let mut r = Reader::new(incoming);
    let count = r.number(m)?;
    if count != m {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(m);
    let mut ok = true;
    for _ in 0..m {
        match r.values(n) {
            Ok(v) => out.push(v),
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    r.end()?;
    Ok(out)
}

/// The elements of F of a list of values, 11 to an element.
fn elements(values: &[u32], count: usize) -> Vec<F11> {
    let mut out = Vec::with_capacity(count);
    for e in 0..count {
        out.push(F11::at(values, 11 * e));
    }
    out
}

/// The values at even places (shares) or odd places (levels) of an interleaved dealing, for the first n values.
fn half(points: &[u32], odd: bool, n: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n);
    for c in 0..n {
        out.push(points[2 * c + odd as usize]);
    }
    out
}

/// Whether no key stands twice in the list: each party is named by its authentic key.
fn distinct(keys: &[Vec<u8>]) -> bool {
    let mut distinct = true;
    for p in 0..keys.len() {
        for q in p + 1..keys.len() {
            if keys[p] == keys[q] {
                distinct = false;
            }
        }
    }
    distinct
}

/// The digest of the keys in order, as one input.
fn listed(keys: &[Vec<u8>]) -> Digest {
    let mut all = Vec::with_capacity(keys.len() * crate::ext::KEY_BYTES);
    for p in 0..keys.len() {
        all.extend_from_slice(&keys[p]);
    }
    hash::digest(b"gyre-helped/parties", &[&all])
}

/// The digest of all parties of a committee, from their authentic keys in order. A holder names its key with it, and
/// a user compares it with its own record. None unless the shape is valid and there is one key of the right length
/// for each party, since lists of other lengths can join to the same bytes.
pub fn parties(committee: &Committee, keys: &[Vec<u8>]) -> Option<Digest> {
    if !committee.valid() || keys.len() != committee.parties() {
        return None;
    }
    let mut ok = true;
    for p in 0..keys.len() {
        ok = ok && keys[p].len() == crate::ext::KEY_BYTES;
    }
    if ok { Some(listed(keys)) } else { None }
}

/// The name of a run: its task, the committee, and the digest of all parties' authentic keys in order.
fn run_name(task: &[u8; 32], committee: &Committee, keys: &[Vec<u8>]) -> Digest {
    hash::digest(b"gyre-helped/keygen", &[task, &committee.bytes(), &listed(keys)])
}

/// The public data on the heap. Its large frames stay apart from those that hold secrets.
#[inline(never)]
fn public_of(rho: &[u8; 32], t: &[u32], kid: &Digest, committee: &Committee) -> Result<Box<Public>, Abort> {
    Ok(Box::new(Public::new(rho, t, kid, committee.shape()).ok_or(Abort::Rule)?))
}

/// A part taken out of its box.
fn unboxed<T>(part: Option<Box<T>>) -> Option<T> {
    match part {
        Some(boxed) => Some(*boxed),
        None => None,
    }
}

/// One party's part in key generation.
pub struct Party {
    committee: Committee,
    geo: Geometry,
    me: usize,
    task: [u8; 32],
    run: Digest,
    // Seeds and optional parts live on the heap. So a move of the party does not copy them, and an absent part
    // leaves no unset bytes, which could hold what lay on the stack.
    seed: Box<[u8; 32]>,
    step: Step,
    linking: Option<Box<Linking>>,
    links: Option<Box<Links>>,
    values: Vec<u32>,
    dealt: Vec<Vec<u32>>,
    circuit: Option<Box<Helper<KeyCircuit>>>,
    products: Option<Box<Helper<Sigmas>>>,
    dg: Digest,
    s: Vec<u32>,
    rho_points: Vec<u32>,
    sealed: Vec<u32>,
    opened: Vec<u32>,
    form_coin: crate::extension::Ext<16>,
    /// The nonce seed of the products' batch, drawn with the circuit's so that the seed can go at once.
    products_nonce: Box<[u8; 32]>,
    /// The name of the products' batch, made once with its nonce seed.
    products_task: [u8; 32],
    rho: [u8; 32],
    t: Vec<u32>,
    sigma: Vec<Vec<F11>>,
    public: Option<Box<Public>>,
    kid: Digest,
    holder_key: Option<Box<HolderKey>>,
    helper_key: Option<Box<HelperKey>>,
}

impl Drop for Party {
    fn drop(&mut self) {
        self.forget_run();
    }
}

impl Party {
    /// Party me of the key generation named task. keys holds the authentic encapsulation key of every party, own is
    /// this party's decapsulation seed, and seed is fresh: the caller wipes its own copy after this call. It refuses a
    /// shape, a list or a key out of its range.
    pub fn new(
        committee: &Committee,
        me: usize,
        task: &[u8; 32],
        keys: Vec<Vec<u8>>,
        own: &[u8; 64],
        seed: &[u8; 32],
    ) -> Result<Party, Abort> {
        ct::wiped!(crate::KEYGEN_STACK, {
            if !committee.valid() || me >= committee.parties() || keys.len() != committee.parties() {
                return Err(Abort::Rule);
            }
            if !distinct(&keys) {
                return Err(Abort::Rule);
            }
            let geo = committee.geometry().ok_or(Abort::Rule)?;
            let run = run_name(task, committee, &keys);
            // The private seed, from which signing draws each lock seed, hashes the lasting decapsulation seed, so
            // that a stuck or known random source does not give it away.
            let private = hash::short(b"gyre-helped/private", &[seed, own, &run]);
            // The links read the run's name, not the task alone, so that parties told different committees share no
            // pair key or run key.
            let linking = Linking::new(me, &run, keys, own, seed, &private)?;
            // K_i and the blinds hash the lasting decapsulation seed beside the fresh seed, so that a stuck or known
            // random source does not give K_i away.
            let mut stream = hash::stream(b"gyre-helped/values", &[seed, own, &run]);
            let values = hash::uniforms(&mut stream, committee.dealt_values(me));
            Ok(Party {
                committee: *committee,
                geo,
                me,
                task: *task,
                run,
                seed: Box::new(*seed),
                step: Step::Start,
                linking: Some(Box::new(linking)),
                links: None,
                values,
                dealt: Vec::new(),
                circuit: None,
                products: None,
                dg: run,
                s: Vec::new(),
                rho_points: Vec::new(),
                sealed: Vec::new(),
                opened: Vec::new(),
                form_coin: crate::extension::Ext::<16>::ZERO,
                products_nonce: Box::new([0; 32]),
                products_task: [0; 32],
                rho: [0; 32],
                t: Vec::new(),
                sigma: Vec::new(),
                public: None,
                kid: [0; 64],
                holder_key: None,
                helper_key: None,
            })
        })
    }

    /// Whether the party still holds a secret of the run itself: a run key, a dealt point, a point of s1, s2 or
    /// sigma, or a drawn value. A helper holds none once its echo on kid has left. It branches on secrets, so only
    /// tests have it.
    #[cfg(feature = "testing")]
    pub fn holds_run_secrets(&self) -> bool {
        let mut held = false;
        if let Some(links) = self.links.as_ref() {
            for i in 0..links.run.len() {
                if links.run[i] != [0u8; 32] {
                    held = true;
                }
            }
        }
        for d in 0..self.dealt.len() {
            for v in 0..self.dealt[d].len() {
                if self.dealt[d][v] != 0 {
                    held = true;
                }
            }
        }
        let mut nonzero = false;
        for v in 0..self.values.len() {
            nonzero = nonzero || self.values[v] != 0;
        }
        let mut points = false;
        for v in 0..self.s.len() {
            points = points || self.s[v] != 0;
        }
        held || nonzero
            || points
            || *self.seed != [0u8; 32]
            || *self.products_nonce != [0u8; 32]
            || !self.sigma.is_empty()
            || self.linking.is_some()
            || self.circuit.is_some()
            || self.products.is_some()
            || self.rho_points.iter().any(|&v| v != 0)
    }

    /// Where the party stands.
    pub fn step(&self) -> Step {
        self.step
    }

    /// The public data, once the party is done.
    pub fn public(&self) -> Option<&Public> {
        if self.step == Step::Done { self.public.as_deref() } else { None }
    }

    /// The public data by value, taken once, when the party is done.
    pub fn take_public(&mut self) -> Option<Public> {
        if self.step == Step::Done { unboxed(self.public.take()) } else { None }
    }

    /// The holder's key, taken once, when the party is a holder and done.
    pub fn holder_key(&mut self) -> Option<HolderKey> {
        if self.step == Step::Done { unboxed(self.holder_key.take()) } else { None }
    }

    /// The helper's key, taken once, when the party is a helper and done.
    pub fn helper_key(&mut self) -> Option<HelperKey> {
        if self.step == Step::Done { unboxed(self.helper_key.take()) } else { None }
    }

    /// One round: the coordinator's message in, this party's reply out. Any refusal stops key generation. A message
    /// to a party that is done is refused and changes nothing.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::KEYGEN_STACK, {
            if self.step == Step::Done {
                return Err(Abort::Step);
            }
            let result = self.dispatch(incoming);
            if result.is_err() {
                // A refusal ends this key generation for good: the run's secrets, the links and any keys made go.
                self.step = Step::Failed;
                self.forget_run();
                self.links = None;
                self.helper_key = None;
                self.holder_key = None;
            }
            result
        })
    }

    fn dispatch(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        match self.step {
            Step::Start => self.start(incoming),
            Step::Keys => self.keys(incoming),
            Step::Ciphers => self.ciphers(incoming),
            Step::Deals => self.deals(incoming),
            Step::Circuit => self.circuit(incoming),
            Step::Coin => self.coin(incoming),
            Step::CoinEcho => self.coin_echo(incoming),
            Step::Form => self.form(incoming),
            Step::Rho => self.rho(incoming),
            Step::Vector => self.vector(incoming),
            Step::Products => self.products(incoming),
            Step::Final => self.last(incoming),
            Step::Done | Step::Failed => Err(Abort::Step),
        }
    }

    /// Erases every secret of the run itself: both seeds, the drawn values, the dealt points, the points of s1, s2,
    /// rho and sigma, the batches, the links in the making and the run keys. The keys made and the pair keys stay.
    fn forget_run(&mut self) {
        self.seed.zeroize();
        self.products_nonce.zeroize();
        self.values.zeroize();
        for d in 0..self.dealt.len() {
            self.dealt[d].zeroize();
        }
        self.linking = None;
        self.s.zeroize();
        self.rho_points.zeroize();
        for i in 0..self.sigma.len() {
            self.sigma[i].zeroize();
        }
        self.sigma = Vec::new();
        self.circuit = None;
        self.products = None;
        if let Some(links) = &mut self.links {
            links.forget_run();
        }
    }

    fn links(&self) -> Result<&Links, Abort> {
        self.links.as_deref().ok_or(Abort::Step)
    }

    fn start(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        // The task comes from the caller; the coordinator's bytes must name the same one.
        if !same(incoming, &self.task) {
            return Err(Abort::Rule);
        }
        let mut linking = self.linking.take().ok_or(Abort::Step)?;
        let body = linking.first();
        self.linking = Some(linking);
        let body = body?;
        self.step = Step::Keys;
        Ok(tagged(LINK_FIRST, &body))
    }

    fn keys(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut linking = self.linking.take().ok_or(Abort::Step)?;
        let body = linking.second(incoming);
        self.linking = Some(linking);
        let body = body?;
        self.step = Step::Ciphers;
        ct::open_slice(&body);
        Ok(tagged(LINK_SECOND, &body))
    }

    fn ciphers(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut linking = self.linking.take().ok_or(Abort::Step)?;
        let links = linking.third(incoming)?;
        self.links = Some(Box::new(links));
        let reply = self.deal()?;
        // A holder that does not help draws nothing more, so its fresh seed goes now.
        if !self.committee.is_helper(self.me) {
            self.seed.zeroize();
        }
        self.step = if self.committee.is_helper(self.me) { Step::Deals } else { Step::Final };
        Ok(reply)
    }

    /// The dealing of this party's K and blind: points under pads for each helper that is not seeded, its own
    /// points kept.
    fn deal(&mut self) -> Result<Vec<u8>, Abort> {
        let (n, m) = (self.committee.parties(), self.committee.helpers);
        let form = Form::new(m, self.committee.level, self.committee.seeds(self.me));
        let links = self.links.as_ref().ok_or(Abort::Step)?;
        let mut dealt = levels::deal(&form, &links.run[..m], &self.run, self.me, &self.values);
        self.dealt = alloc::vec![Vec::new(); n];
        let mut w = Writer::new();
        w.bytes(&[DEAL]);
        w.number(n);
        for b in 0..n {
            if b < m && b == self.me {
                self.dealt[b] = dealt.points[b].clone();
                w.values(&[]);
            } else if b < m {
                levels::pad(&links.run[b], &self.run, Use::Pad, (self.me, b), &mut dealt.points[b], true);
                ct::open_slice(&dealt.points[b]);
                w.values(&dealt.points[b]);
            } else {
                w.values(&[]);
            }
        }
        Ok(w.finish())
    }

    /// This helper's points of every dealing, and the circuit's first message.
    fn deals(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let (n, m) = (self.committee.parties(), self.committee.helpers);
        let mut r = Reader::new(incoming);
        let (mut going, mut why) = (true, Abort::Malformed);
        for p in 0..n {
            if going {
                match self.take_dealing(&mut r, p) {
                    Ok(()) => {}
                    Err(e) => {
                        going = false;
                        why = e;
                    }
                }
            }
        }
        if !going {
            return Err(why);
        }
        r.end()?;
        let keys = self.links()?.run[..m].to_vec();
        let task = self.batch_task(b"circuit");
        let nonce = hash::short(b"gyre-helped/nonce-seed", &[&self.seed[..], &task]);
        // Both batches' nonce seeds are drawn now, and the fresh seed goes: with the lasting seed and the record of
        // key generation it would make the run keys again.
        let products = self.batch_task(b"products");
        self.products_task = products;
        *self.products_nonce = hash::short(b"gyre-helped/nonce-seed", &[&self.seed[..], &products]);
        self.seed.zeroize();
        let mut helper =
            Box::new(Helper::new(&self.geo, self.me, keys, self.run, task, &nonce, KeyCircuit::new()));
        let reply = helper.round(&self.geo, &task)?;
        self.circuit = Some(helper);
        self.step = Step::Circuit;
        Ok(reply)
    }

    /// Reads dealer p's values for this helper, and keeps this helper's points of them.
    fn take_dealing(&mut self, r: &mut Reader, p: usize) -> Result<(), Abort> {
        let v = r.values(self.committee.sent(p, self.me))?;
        if p != self.me {
            self.dealt[p] = self.points_from(p, v)?;
        }
        Ok(())
    }

    /// This helper's points of dealer p's dealing: from streams if it is seeded, or the sent values less pads.
    fn points_from(&self, p: usize, mut sent: Vec<u32>) -> Result<Vec<u32>, Abort> {
        let key = &self.links()?.run[p];
        if levels::is_seeded(&self.committee.seeds(p), self.me) {
            return Ok(levels::from_streams(key, &self.run, (p, self.me), self.committee.dealt_values(p)));
        }
        levels::pad(key, &self.run, Use::Pad, (p, self.me), &mut sent, false);
        Ok(sent)
    }

    /// The name of one of key generation's batches.
    fn batch_task(&self, what: &[u8]) -> [u8; 32] {
        hash::short(b"gyre-helped/keygen-batch", &[&self.run, what])
    }

    /// Folds the broadcast bytes into the digest of common data.
    fn absorb(&mut self, bytes: &[u8]) {
        // A label apart from the engine's digest of common data, since the run's digest is another use.
        self.dg = hash::digest(b"gyre-helped/keygen-common", &[&self.dg, bytes]);
    }

    fn circuit(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut helper = self.circuit.take().ok_or(Abort::Step)?;
        let reply = helper.round(&self.geo, incoming)?;
        if helper.step() != engine::Step::Passed {
            self.circuit = Some(helper);
            return Ok(reply);
        }
        let batch = helper.digest();
        let program = helper.program().ok_or(Abort::Step)?;
        if program.void() {
            return Err(Abort::Rule);
        }
        self.s = program.s().to_vec();
        self.rho_points = program.rho().to_vec();
        let coins = program.coins().to_vec();
        self.absorb(&batch);
        self.step = Step::Coin;
        Ok(self.open(coins))
    }

    /// A reply that opens points. They leave in it, so the copy that the party keeps is public.
    fn open(&mut self, points: Vec<u32>) -> Vec<u8> {
        ct::open_slice(&points);
        let mut w = Writer::new();
        w.bytes(&[OPEN]);
        w.values(&points);
        self.opened = points;
        w.finish()
    }

    /// The coin from the opened sharings, and this helper's echo on it, which opens no point.
    fn coin(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let m = self.committee.helpers;
        let lists = read_lists(incoming, m, COINS)?;
        // The broadcast must hold this helper's own points as it sent them: once the MACs of the next openings show
        // that all honest helpers saw one broadcast, every honest point in it is true and fixes each polynomial.
        if lists[self.me] != self.opened {
            return Err(Abort::Echo);
        }
        let lanes = self.interpolate(&lists, COINS)?;
        self.absorb(incoming);
        let mut s = hash::stream(b"gyre-helped/form-coin", &[&self.dg, &hash::bytes_of(&lanes)]);
        self.form_coin = crate::extension::Ext::<16>(uniform_array(&mut s));
        // The combinations wait for an echo on the coin: else a coordinator could give each helper a coin list of
        // its own, through that helper's true points, and each would open a combination of the dealings of K under
        // a coin of its own.
        self.step = Step::CoinEcho;
        self.seal(FORM_COIN_STAGE, Vec::new())
    }

    /// The echo on the coin of the test of form, and then this helper's points of the two combinations.
    fn coin_echo(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        self.unseal(incoming, FORM_COIN_STAGE, 0)?;
        let gamma = self.form_coin;
        let n = self.committee.parties();
        let (mut keyed, mut blinds) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for d in 0..n {
            keyed.push(if self.committee.is_holder(d) { K_VALUES } else { 0 });
            blinds.push(self.committee.is_helper(d));
        }
        let (share, level) = levels::combination(gamma, &self.dealt, &keyed, &blinds);
        let mut points = Vec::with_capacity(2 * BLIND);
        points.extend_from_slice(&share.0);
        points.extend_from_slice(&level.0);
        self.step = Step::Form;
        Ok(self.open(points))
    }

    /// The test of form, and then this helper's points of rho under MACs.
    fn form(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let (m, level) = (self.committee.helpers, self.committee.level);
        let lists = read_lists(incoming, m, 2 * BLIND)?;
        // As for the coin: the broadcast must hold this helper's own combination as it sent it.
        if lists[self.me] != self.opened {
            return Err(Abort::Echo);
        }
        let to_levels = levels::to_places(m, &levels::level_places(level));
        match levels::test(&self.geo, &lists, level, &to_levels) {
            Ok(()) => {}
            Err(Refusal::Degree) => return Err(Abort::Fit),
            Err(Refusal::Lane) => return Err(Abort::Check),
        }
        self.absorb(incoming);
        let points = self.rho_points.clone();
        self.step = Step::Rho;
        self.seal(RHO_STAGE, points)
    }

    /// A reply that opens points, with a MAC to each other helper on them and on the digest of common data.
    fn seal(&mut self, stage: u32, points: Vec<u32>) -> Result<Vec<u8>, Abort> {
        let m = self.committee.helpers;
        // The points leave to be opened, so the copy that the party keeps is public.
        ct::open_slice(&points);
        let body = hash::bytes_of(&points);
        let mut w = Writer::new();
        w.bytes(&[SEAL]);
        w.values(&points);
        let links = self.links()?;
        for b in 0..m {
            let mac = if b == self.me {
                [0u8; 32]
            } else {
                seal_mac(&links.lasting[b], &self.run, (self.me, b), stage, &self.dg, &body)
            };
            w.bytes(&ct::open(mac));
        }
        self.sealed = points;
        Ok(w.finish())
    }

    /// All helpers' opened points, each on a MAC to this helper, with its own list as it sent it.
    fn unseal(&mut self, incoming: &[u8], stage: u32, n: usize) -> Result<Vec<Vec<u32>>, Abort> {
        let m = self.committee.helpers;
        let mut r = Reader::new(incoming);
        let (mut lists, mut macs) = (Vec::with_capacity(m), Vec::with_capacity(m));
        let mut read = true;
        for _ in 0..m {
            match (r.values(n), r.short()) {
                (Ok(v), Ok(mac)) => {
                    lists.push(v);
                    macs.push(mac);
                }
                _ => read = false,
            }
        }
        if !read {
            return Err(Abort::Malformed);
        }
        r.end()?;
        let links = self.links()?;
        let mut ok = true;
        let mut all = Vec::with_capacity(3 * n * m);
        for a in 0..m {
            let body = hash::bytes_of(&lists[a]);
            if a == self.me {
                ok = ok && lists[a] == self.sealed;
            } else {
                let expected = seal_mac(&links.lasting[a], &self.run, (a, self.me), stage, &self.dg, &body);
                ok = ok && same(&macs[a], &expected);
            }
            all.extend_from_slice(&body);
        }
        if !ok {
            return Err(Abort::Echo);
        }
        self.absorb(&all);
        Ok(lists)
    }

    /// The values of opened points that must fit degree h, column by column.
    fn interpolate(&self, lists: &[Vec<u32>], n: usize) -> Result<Vec<u32>, Abort> {
        let m = self.committee.helpers;
        let mut out = Vec::with_capacity(n);
        let mut column = alloc::vec![0u32; m];
        let mut fit = true;
        for c in 0..n {
            for a in 0..m {
                column[a] = lists[a][c];
            }
            fit = fit && self.geo.fits(&column, self.geo.h);
            out.push(dot(&self.geo.to_lanes[0], &column));
        }
        if fit { Ok(out) } else { Err(Abort::Fit) }
    }

    /// rho from its opened points, and this helper's points of t = A s1 + s2 under MACs.
    fn rho(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let lists = self.unseal(incoming, RHO_STAGE, 32)?;
        let bytes = self.interpolate(&lists, 32)?;
        let mut small = true;
        for b in 0..32 {
            small = small && bytes[b] < 256;
            self.rho[b] = bytes[b] as u8;
        }
        if !small {
            return Err(Abort::Rule);
        }
        let (a, whole) = mldsa::sample::try_expand_a(SET, &self.rho);
        if !whole {
            return Err(Abort::Rule);
        }
        let mut t = crate::shows::apply(&a, &self.s[..N1]);
        for c in 0..N2 {
            t[c] = add(t[c], self.s[N1 + c]);
        }
        self.step = Step::Vector;
        self.seal(T_STAGE, t)
    }

    /// t from its opened points, the public key, and the products' first message.
    fn vector(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let lists = self.unseal(incoming, T_STAGE, N2)?;
        self.t = self.interpolate(&lists, N2)?;
        let public = public_of(&self.rho, &self.t, &[0; 64], &self.committee)?;
        let keys = self.links()?.run[..self.committee.helpers].to_vec();
        let sigma = key::sigma(&public, &self.s[..N1]);
        let k = self.slots();
        let (task, program) = (self.products_task, Sigmas::new(k, sigma));
        let mut helper =
            Box::new(Helper::new(&self.geo, self.me, keys, self.run, task, &self.products_nonce, program));
        self.products_nonce.zeroize();
        let reply = helper.round(&self.geo, &task)?;
        self.products = Some(helper);
        self.public = Some(public);
        self.step = Step::Products;
        Ok(reply)
    }

    /// This helper's points at degree h of the last 256 elements of each holder's K.
    fn slots(&self) -> Vec<Vec<F11>> {
        let mut k = Vec::with_capacity(self.committee.holders);
        for i in 0..self.committee.holders {
            let mut shares = half(&self.dealt[self.committee.holder_party(i)], false, K_VALUES);
            k.push(slots_of(&shares));
            shares.zeroize();
        }
        k
    }

    fn products(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut helper = self.products.take().ok_or(Abort::Step)?;
        let reply = helper.round(&self.geo, incoming)?;
        if helper.step() != engine::Step::Passed {
            self.products = Some(helper);
            return Ok(reply);
        }
        let batch = helper.digest();
        let sigmas = helper.program().ok_or(Abort::Step)?.sigmas();
        if sigmas.len() != self.committee.holders {
            return Err(Abort::Rule);
        }
        let mut kept = Vec::with_capacity(sigmas.len());
        for i in 0..sigmas.len() {
            kept.push(sigmas[i].clone());
        }
        self.sigma = kept;
        self.absorb(&batch);
        let pk = self.public.as_ref().ok_or(Abort::Step)?.pk.clone();
        self.kid = hash::digest(b"gyre-helped/kid", &[&self.run, &self.dg, &self.committee.bytes(), &pk]);
        // Keys first, then the last message, then the erasure, and only then does the echo on kid leave: a helper
        // that falls after it has sent its echo holds no run key and no point of the run. The keys are given out
        // only once the echo of every other helper holds.
        let public = public_of(&self.rho, &self.t, &self.kid, &self.committee)?;
        self.helper_key = Some(Box::new(self.make_helper_key(&public)?));
        if self.committee.shared {
            let s1 = self.s[..N1].to_vec();
            let sigma = self.sigma.clone();
            self.holder_key = Some(Box::new(self.make_holder_key(&public, s1, sigma)?));
        }
        self.public = Some(public);
        let reply = self.last_message()?;
        drop(helper);
        self.forget_run();
        self.step = Step::Final;
        Ok(reply)
    }

    /// The image of the key under this build.
    fn image(&self) -> Result<Vec<u8>, Abort> {
        Ok(image(self.public.as_deref().ok_or(Abort::Step)?))
    }

    /// The echo on kid to each other helper, and in setting B the hand-off to each holder.
    fn last_message(&self) -> Result<Vec<u8>, Abort> {
        let m = self.committee.helpers;
        let image = self.image()?;
        let mut w = Writer::new();
        w.bytes(&[FINAL]);
        let links = self.links()?;
        for b in 0..m {
            let mac = if b == self.me {
                [0u8; 32]
            } else {
                seal_mac(&links.lasting[b], &self.run, (self.me, b), KID_STAGE, &self.kid, &image)
            };
            w.bytes(&ct::open(mac));
        }
        if !self.committee.shared {
            self.hand_off(&image, &mut w)?;
        }
        Ok(w.finish())
    }

    /// Setting B: rho, t and the run's digest, this helper's points less its masks at 0, and for each holder the
    /// mask's point under a pad (none for a seeded holder) with a MAC on all of it, which names kid and the image.
    fn hand_off(&self, image: &[u8], w: &mut Writer) -> Result<(), Abort> {
        let (n, t, m) = (self.committee.holders, self.committee.threshold, self.committee.helpers);
        let links = self.links()?;
        let mut points = Vec::with_capacity(self.committee.handed());
        points.extend_from_slice(&self.s[..N1]);
        for i in 0..n {
            for p in 0..256 {
                points.extend_from_slice(&self.sigma[i][p].0);
            }
        }
        let seeds = levels::mask_seeds(n, t, self.me);
        let (zero, rows) = levels::mask_tables(n, &seeds);
        let mut streams = Vec::with_capacity(t);
        for s in 0..t {
            let party = m + seeds[s];
            streams.push(levels::stream(&links.run[party], &self.run, Use::Mask, self.me, party));
        }
        // Each list has its full length at once, so that it leaves no copy behind as it grows.
        let mut lists = Vec::with_capacity(n);
        for j in 0..n {
            lists.push(Vec::with_capacity(if rows[j].is_empty() { 0 } else { points.len() }));
        }
        let mut held = alloc::vec![0u32; t];
        for v in 0..points.len() {
            for s in 0..t {
                held[s] = hash::uniform(&mut streams[s]);
            }
            points[v] = sub(points[v], dot(&zero, &held));
            for j in 0..n {
                if !rows[j].is_empty() {
                    lists[j].push(dot(&rows[j], &held));
                }
            }
        }
        held.zeroize();
        ct::open_slice(&points);
        w.bytes(&self.rho);
        w.values(&self.t);
        w.bytes(&self.dg);
        w.values(&points);
        for j in 0..n {
            let party = m + j;
            levels::pad(&links.run[party], &self.run, Use::MaskPad, (self.me, party), &mut lists[j], true);
            ct::open_slice(&lists[j]);
            w.values(&lists[j]);
            let body = hand_body(image, &self.rho, &self.t, &points, &lists[j]);
            let key = &links.lasting[party];
            w.bytes(&ct::open(seal_mac(key, &self.run, (self.me, party), HAND_STAGE, &self.kid, &body)));
        }
        Ok(())
    }

    /// The last delivery: a helper tests the echo on kid, a holder of setting B its hand-off.
    fn last(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.committee.is_helper(self.me) {
            self.echoed(incoming)?;
        } else {
            self.handed(incoming)?;
        }
        // The keys hold what signing needs, so all else goes, the links' copy of the pair keys too.
        self.forget_run();
        self.links = None;
        self.step = Step::Done;
        Ok(Vec::new())
    }

    /// Tests each other helper's MAC on kid and the image; the keys made before the echo then stand.
    fn echoed(&mut self, incoming: &[u8]) -> Result<(), Abort> {
        let m = self.committee.helpers;
        let mut r = Reader::new(incoming);
        let macs = read_macs(&mut r, m)?;
        r.end()?;
        let image = self.image()?;
        let links = self.links()?;
        let mut ok = true;
        for a in 0..m {
            if a != self.me {
                let expected =
                    seal_mac(&links.lasting[a], &self.run, (a, self.me), KID_STAGE, &self.kid, &image);
                ok = ok && same(&macs[a], &expected);
            }
        }
        if !ok {
            return Err(Abort::Echo);
        }
        // The keys were made before the echo left; they are given out now that every other helper's MAC holds.
        Ok(())
    }

    /// The helper's points of every holder's level, and its pair keys with the holders and with the helpers.
    fn make_helper_key(&self, public: &Public) -> Result<HelperKey, Abort> {
        let n = self.committee.holders;
        let links = self.links()?;
        let (mut k, mut keys) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for i in 0..n {
            let party = self.committee.holder_party(i);
            let mut levels = half(&self.dealt[party], true, K_VALUES);
            k.push(elements(&levels, V_LEN));
            levels.zeroize();
            keys.push(links.lasting[party]);
        }
        // Helpers are the parties 0 to m - 1 in both settings.
        let mut peers = Vec::with_capacity(self.committee.helpers);
        for a in 0..self.committee.helpers {
            peers.push(links.lasting[a]);
        }
        HelperKey::new(public, self.me, k, keys, peers).ok_or(Abort::Rule)
    }

    /// The holder's shares, its own K and its pair keys with the holders and with the helpers.
    fn make_holder_key(
        &self,
        public: &Public,
        s1: Vec<u32>,
        sigma: Vec<Vec<F11>>,
    ) -> Result<HolderKey, Abort> {
        let (n, m) = (self.committee.holders, self.committee.helpers);
        let links = self.links()?;
        let (mut holders, mut helpers) = (Vec::with_capacity(n), Vec::with_capacity(m));
        for j in 0..n {
            holders.push(links.lasting[self.committee.holder_party(j)]);
        }
        for a in 0..m {
            helpers.push(links.lasting[a]);
        }
        let k = elements(&self.values[..K_VALUES], V_LEN);
        HolderKey::new(public, self.committee.holder_of(self.me), s1, sigma, k, holders, helpers)
            .ok_or(Abort::Rule)
    }

    /// Setting B: reads rho, t and the run's digest, forms kid under its own name and shape, so that no other run can
    /// give it the kid of this one, forms the image, tests the MAC on each helper's hand-off, and interpolates the
    /// shares.
    fn handed(&mut self, incoming: &[u8]) -> Result<(), Abort> {
        let (n, m, len) = (self.committee.holders, self.committee.helpers, self.committee.handed());
        let mut r = Reader::new(incoming);
        let rho = r.short()?;
        let t = r.values(N2)?;
        let dg = r.digest()?;
        let unnamed = public_of(&rho, &t, &[0; 64], &self.committee)?;
        let kid = hash::digest(b"gyre-helped/kid", &[&self.run, &dg, &self.committee.bytes(), &unnamed.pk]);
        let image = image(&unnamed);
        let mut shares = Zeroizing::new(alloc::vec![0u32; len]);
        let (mut ok, mut going, mut why) = (true, true, Abort::Malformed);
        for a in 0..m {
            if going {
                match self.hand_part(&mut r, a, (&rho, &t, &kid, &image)) {
                    Ok((points, mut masks, holds)) => {
                        ok = ok && holds;
                        let weight = self.geo.to_lanes[0][a];
                        for v in 0..len {
                            shares[v] = add(shares[v], mul(weight, add(points[v], masks[v])));
                        }
                        masks.zeroize();
                    }
                    Err(e) => {
                        going = false;
                        why = e;
                    }
                }
            }
        }
        if !going {
            return Err(why);
        }
        r.end()?;
        if !ok {
            return Err(Abort::Echo);
        }
        let public = public_of(&rho, &t, &kid, &self.committee)?;
        let mut sigma = Vec::with_capacity(n);
        for i in 0..n {
            sigma.push(elements(&shares[N1 + i * SIGMA_VALUES..], 256));
        }
        let s1 = shares[..N1].to_vec();
        self.holder_key = Some(Box::new(self.make_holder_key(&public, s1, sigma)?));
        self.rho = rho;
        self.kid = kid;
        self.t = t;
        self.public = Some(public);
        Ok(())
    }

    /// Setting B: helper a's hand-off to this holder, after the common head: its points less masks, this holder's
    /// points of its masks, and whether its MAC holds.
    fn hand_part(
        &self,
        r: &mut Reader,
        a: usize,
        head: (&[u8; 32], &[u32], &Digest, &[u8]),
    ) -> Result<(Vec<u32>, Vec<u32>, bool), Abort> {
        let (n, len) = (self.committee.holders, self.committee.handed());
        let j = self.committee.holder_of(self.me);
        let points = r.values(len)?;
        let seeded = levels::is_seeded(&levels::mask_seeds(n, self.committee.threshold, a), j);
        let masks = r.values(if seeded { 0 } else { len })?;
        let mac = r.short()?;
        let key = &self.links()?.lasting[a];
        let body = hand_body(head.3, head.0, head.1, &points, &masks);
        let holds = same(&mac, &seal_mac(key, &self.run, (a, self.me), HAND_STAGE, head.2, &body));
        let masks = self.masks_from(a, seeded, masks, len)?;
        Ok((points, masks, holds))
    }

    /// Setting B: this holder's points of helper a's masks, from a stream or from the sent values less pads.
    fn masks_from(&self, a: usize, seeded: bool, mut sent: Vec<u32>, len: usize) -> Result<Vec<u32>, Abort> {
        let key = &self.links()?.run[a];
        if seeded {
            let mut s = levels::stream(key, &self.run, Use::Mask, a, self.me);
            return Ok(hash::uniforms(&mut s, len));
        }
        levels::pad(key, &self.run, Use::MaskPad, (a, self.me), &mut sent, false);
        Ok(sent)
    }
}

/// What a helper's MAC to a holder covers, apart from kid: the image, rho, t, its points less masks, and its sent
/// masks.
fn hand_body(image: &[u8], rho: &[u8; 32], t: &[u32], points: &[u32], masks: &[u32]) -> Vec<u8> {
    let mut out = image.to_vec();
    out.extend_from_slice(rho);
    out.extend_from_slice(&hash::bytes_of(t));
    out.extend_from_slice(&hash::bytes_of(points));
    out.extend_from_slice(&hash::bytes_of(masks));
    out
}

/// 16 uniform values of a stream.
fn uniform_array(s: &mut crate::hash::Stream) -> [u32; 16] {
    let mut out = [0u32; 16];
    for i in 0..16 {
        out[i] = hash::uniform(s);
    }
    out
}

/// What the coordinator sends next: one message for each party, or None for a party that the round skips.
pub type Next = Vec<Option<Vec<u8>>>;

/// The first message of key generation: the task, to every party. Empty if the constructors refuse the shape.
pub fn first_message(committee: &Committee, task: &[u8; 32]) -> Next {
    if !committee.valid() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(committee.parties());
    for _ in 0..committee.parties() {
        out.push(Some(task.to_vec()));
    }
    out
}

/// The coordinator's step: from the replies of a round, with an empty reply for each party that the round skipped,
/// the next messages. It keeps no state: the tag of helper 0's reply says what to do, and the round's other replies
/// must carry the same tag.
pub fn relay(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    if !committee.valid() || replies.len() != committee.parties() || replies[0].is_empty() {
        return Err(Abort::Malformed);
    }
    let n = replies.len();
    let tag = replies[0][0];
    if tag >= 1 && tag <= 4 {
        return engine_relay(committee, replies);
    }
    match tag {
        LINK_FIRST => {
            same_tag(replies, n, LINK_FIRST)?;
            Ok(to_all(links::route_first(replies, 1)?))
        }
        LINK_SECOND => {
            same_tag(replies, n, LINK_SECOND)?;
            Ok(to_all(links::route_second(replies, 1)?))
        }
        DEAL => route_deals(committee, replies),
        OPEN => open_lists(committee, replies),
        SEAL => route_seals(committee, replies),
        FINAL => route_final(committee, replies),
        _ => Err(Abort::Malformed),
    }
}

/// Whether the first count replies carry the tag; the rest must be empty.
fn same_tag(replies: &[Vec<u8>], count: usize, tag: u8) -> Result<(), Abort> {
    let mut all = true;
    for p in 0..replies.len() {
        let ok =
            if p < count { !replies[p].is_empty() && replies[p][0] == tag } else { replies[p].is_empty() };
        all = all && ok;
    }
    if all { Ok(()) } else { Err(Abort::Malformed) }
}

/// One message for each party.
fn to_all(messages: Vec<Vec<u8>>) -> Next {
    let mut out = Vec::with_capacity(messages.len());
    for i in 0..messages.len() {
        out.push(Some(messages[i].clone()));
    }
    out
}

/// Messages for the helpers alone.
fn to_helpers(committee: &Committee, messages: Vec<Vec<u8>>) -> Next {
    let mut out = to_all(messages);
    for _ in committee.helpers..committee.parties() {
        out.push(None);
    }
    out
}

/// A round of a batch on the engine, whose coordinator step is engine::relay.
fn engine_relay(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    let m = committee.helpers;
    same_tag(replies, m, replies[0][0])?;
    let geo = committee.geometry().ok_or(Abort::Rule)?;
    match engine::relay(&geo, &replies[..m])? {
        engine::Relay::All(bytes) => {
            let mut out = Vec::with_capacity(m);
            for _ in 0..m {
                out.push(bytes.clone());
            }
            Ok(to_helpers(committee, out))
        }
        engine::Relay::Each(out) => Ok(to_helpers(committee, out)),
    }
}

/// The dealings: to each helper, from each party in order, the values that party sent it.
fn route_deals(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    let (n, m) = (committee.parties(), committee.helpers);
    same_tag(replies, n, DEAL)?;
    let mut parts = Vec::with_capacity(n);
    let mut ok = true;
    for p in 0..n {
        match read_dealing(committee, &replies[p][1..], p) {
            Ok(row) => parts.push(row),
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(m);
    for b in 0..m {
        let mut w = Writer::new();
        for p in 0..n {
            w.values(&parts[p][b]);
        }
        out.push(w.finish());
    }
    Ok(to_helpers(committee, out))
}

/// Party p's dealing as the coordinator reads it: for each party b, the values that p sent b.
fn read_dealing(committee: &Committee, bytes: &[u8], p: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let (n, m) = (committee.parties(), committee.helpers);
    let mut r = Reader::new(bytes);
    if r.number(n)? != n {
        return Err(Abort::Malformed);
    }
    let mut row = Vec::with_capacity(n);
    let mut ok = true;
    for b in 0..n {
        let sent = if b < m { committee.sent(p, b) } else { 0 };
        match r.values(sent) {
            Ok(v) => row.push(v),
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    r.end()?;
    Ok(row)
}

/// The one list of a reply, at most limit values long.
fn read_list(bytes: &[u8], limit: usize) -> Result<Vec<u32>, Abort> {
    let mut r = Reader::new(bytes);
    let list = r.list(limit)?;
    r.end()?;
    Ok(list)
}

/// Opened points: all helpers' lists, to all helpers.
fn open_lists(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    let m = committee.helpers;
    same_tag(replies, m, OPEN)?;
    let mut w = Writer::new();
    w.number(m);
    let (mut len, mut ok) = (0, true);
    for a in 0..m {
        match read_list(&replies[a][1..], 2 * BLIND) {
            Ok(list) => {
                if a == 0 {
                    len = list.len();
                }
                ok = ok && list.len() == len;
                w.values(&list);
            }
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let bytes = w.finish();
    let mut out = Vec::with_capacity(m);
    for _ in 0..m {
        out.push(bytes.clone());
    }
    Ok(to_helpers(committee, out))
}

/// Points under MACs: to each helper, each helper's list and its MAC to that helper.
fn route_seals(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    let m = committee.helpers;
    same_tag(replies, m, SEAL)?;
    let (mut lists, mut macs) = (Vec::with_capacity(m), Vec::with_capacity(m));
    let mut ok = true;
    for a in 0..m {
        match read_seal(&replies[a][1..], m) {
            Ok((list, row)) => {
                lists.push(list);
                macs.push(row);
            }
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    for a in 0..m {
        ok = ok && lists[a].len() == lists[0].len();
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(m);
    for b in 0..m {
        let mut w = Writer::new();
        for a in 0..m {
            w.values(&lists[a]);
            w.bytes(&macs[a][b]);
        }
        out.push(w.finish());
    }
    Ok(to_helpers(committee, out))
}

/// A helper's opened list, of no, 32 or N2 values, and its MAC to each helper.
fn read_seal(bytes: &[u8], m: usize) -> Result<(Vec<u32>, Vec<[u8; 32]>), Abort> {
    let mut r = Reader::new(bytes);
    let list = r.list(N2)?;
    // An echo on the coin of the test of form seals no point; rho seals 32 values and t 1,536.
    if !list.is_empty() && list.len() != 32 && list.len() != N2 {
        return Err(Abort::Malformed);
    }
    let row = read_macs(&mut r, m)?;
    r.end()?;
    Ok((list, row))
}

/// m MACs in a row.
fn read_macs(r: &mut Reader, m: usize) -> Result<Vec<[u8; 32]>, Abort> {
    let mut row = Vec::with_capacity(m);
    let mut ok = true;
    for _ in 0..m {
        match r.short() {
            Ok(mac) => row.push(mac),
            Err(_) => ok = false,
        }
    }
    if ok { Ok(row) } else { Err(Abort::Malformed) }
}

/// One helper's hand-off to the holders in setting B, as read by the coordinator.
struct HandOff {
    points: Vec<u32>,
    lists: Vec<Vec<u32>>,
    tags: Vec<[u8; 32]>,
}

/// The last messages: to each helper the MACs on kid addressed to it; in setting B to each holder rho, t and the
/// run's digest (as helper 0 sent them) and each helper's points less masks, its masks for that holder and its MAC.
fn route_final(committee: &Committee, replies: &[Vec<u8>]) -> Result<Next, Abort> {
    let (n, m) = (committee.parties(), committee.helpers);
    same_tag(replies, m, FINAL)?;
    let (mut macs, mut hands, mut ok) = (Vec::with_capacity(m), Vec::with_capacity(m), true);
    for a in 0..m {
        match read_final(committee, a, &replies[a][1..]) {
            Ok((row, hand)) => {
                macs.push(row);
                hands.push(hand);
            }
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let mut head = Vec::new();
    if !committee.shared {
        let start = 1 + 32 * m;
        head = replies[0][start..start + 32 + 4 + (23 * N2).div_ceil(8) + 64].to_vec();
    }
    let mut out = Vec::with_capacity(n);
    for b in 0..m {
        let mut message = Vec::with_capacity(32 * m);
        for a in 0..m {
            message.extend_from_slice(&macs[a][b]);
        }
        out.push(Some(message));
    }
    for j in 0..n - m {
        let mut w = Writer::new();
        w.bytes(&head);
        for a in 0..m {
            w.values(&hands[a].points);
            w.values(&hands[a].lists[j]);
            w.bytes(&hands[a].tags[j]);
        }
        out.push(Some(w.finish()));
    }
    Ok(out)
}

/// Helper a's last reply as the coordinator reads it: its MAC on kid to each helper and, in setting B, its hand-off
/// after rho, t and the run's digest (helper 0's copy goes on to the holders). In setting A the hand-off is empty.
fn read_final(committee: &Committee, a: usize, bytes: &[u8]) -> Result<(Vec<[u8; 32]>, HandOff), Abort> {
    let mut r = Reader::new(bytes);
    let row = read_macs(&mut r, committee.helpers)?;
    let mut hand = HandOff { points: Vec::new(), lists: Vec::new(), tags: Vec::new() };
    if !committee.shared {
        r.short()?;
        r.values(N2)?;
        r.digest()?;
        hand = read_hand(committee, a, &mut r)?;
    }
    r.end()?;
    Ok((row, hand))
}

/// Reads helper a's points less masks, and its masks and MAC for each holder.
fn read_hand(committee: &Committee, a: usize, r: &mut Reader) -> Result<HandOff, Abort> {
    let (holders, len) = (committee.holders, committee.handed());
    let seeds = levels::mask_seeds(holders, committee.threshold, a);
    let points = r.values(len)?;
    let (mut lists, mut tags) = (Vec::with_capacity(holders), Vec::with_capacity(holders));
    let mut ok = true;
    for j in 0..holders {
        match (r.values(if levels::is_seeded(&seeds, j) { 0 } else { len }), r.short()) {
            (Ok(list), Ok(tag)) => {
                lists.push(list);
                tags.push(tag);
            }
            _ => ok = false,
        }
    }
    if ok { Ok(HandOff { points, lists, tags }) } else { Err(Abort::Malformed) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs key generation in setting A at 3 of 5. Before each party's round, corrupt may change that party, as an
    /// adversary that holds it may. Gives each party's result.
    fn run(corrupt: &mut dyn FnMut(usize, &mut Party)) -> Vec<Result<(), Abort>> {
        let c = Committee::setting_a(5, 3, 1, 1).unwrap();
        let (n, task) = (5, [5u8; 32]);
        let (mut seeds, mut keys) = (Vec::new(), Vec::new());
        for p in 0..n {
            let seed = [p as u8 + 1; 64];
            keys.push(crate::ext::kem_key(&seed));
            seeds.push(seed);
        }
        let mut parties = Vec::new();
        for p in 0..n {
            parties.push(Party::new(&c, p, &task, keys.clone(), &seeds[p], &[p as u8 + 100; 32]).unwrap());
        }
        let mut to = first_message(&c, &task);
        let mut results = alloc::vec![Ok(()); n];
        for _ in 0..200 {
            let mut replies = alloc::vec![Vec::new(); n];
            let mut any = false;
            for p in 0..n {
                if let Some(message) = to[p].take() {
                    corrupt(p, &mut parties[p]);
                    match parties[p].round(&message) {
                        Ok(r) => {
                            any |= !r.is_empty();
                            replies[p] = r;
                        }
                        Err(e) => results[p] = Err(e),
                    }
                }
            }
            let mut failed = false;
            for p in 0..n {
                failed |= results[p].is_err();
            }
            if failed || !any {
                break;
            }
            match relay(&c, &replies) {
                Ok(next) => to = next,
                Err(e) => return alloc::vec![Err(e); n],
            }
        }
        results
    }

    // A corrupt helper opens a false point of rho, or of t (through a false point of s2), with true MACs: every
    // helper refuses the opening as off degree. The twins change nothing and pass.
    #[test]
    fn a_false_point_of_rho_or_t_under_true_macs_is_refused() {
        for (step, lie) in [(Step::Form, 1u32), (Step::Form, 0), (Step::Rho, 1), (Step::Rho, 0)] {
            let mut corrupt = |p: usize, party: &mut Party| {
                if p == 1 && party.step == step && step == Step::Form {
                    party.rho_points[0] = add(party.rho_points[0], lie);
                }
                if p == 1 && party.step == step && step == Step::Rho {
                    party.s[N1] = add(party.s[N1], lie);
                }
            };
            let results = run(&mut corrupt);
            for p in 0..5 {
                assert_eq!(
                    results[p],
                    if lie == 1 { Err(Abort::Fit) } else { Ok(()) },
                    "{step:?}, party {p}"
                );
            }
        }
    }

    // All helpers open one byte of rho as 300 on points that fit: each refuses a byte out of range. The twin opens
    // 200 the same way and passes with that byte in rho.
    #[test]
    fn a_byte_of_rho_out_of_range_is_refused() {
        for byte in [300u32, 200] {
            let mut corrupt = |_: usize, party: &mut Party| {
                if party.step == Step::Form {
                    party.rho_points[0] = byte;
                }
            };
            let results = run(&mut corrupt);
            for p in 0..5 {
                assert_eq!(results[p], if byte == 300 { Err(Abort::Rule) } else { Ok(()) }, "party {p}");
            }
        }
    }
}
