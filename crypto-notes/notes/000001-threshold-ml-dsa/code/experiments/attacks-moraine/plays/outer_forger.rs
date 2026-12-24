//! A forger of outer proofs. It compiles the steps of the reference verifier from their source, as that source stands,
//! and runs them on a transcript of its own. On a given proof the run shows the draws. With no proof, the transcript
//! supplies the words, commits tables of zeros and grinds each nonce. The forger reads public values alone.
#![allow(dead_code, missing_docs)]
use aggregate_reference::message::{digest, msg, words};
pub use aggregate_reference::{Refusal, code, constants, field, inner_hash, words_of};
use aggregate_verify::prover::{SystemPin, pins_module, pins_ring, plain_terms};
use constants::{Class, Level, System};
use field::{E2, E4, Field, K, emb};
use rayon::prelude::*;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

#[path = "../../../../aggregate/reference/src"]
mod steps {
    pub mod outer;
}

pub mod tables {
    pub use aggregate_reference::tables::{TermList, parse};
    pub struct Tied {
        pub serves: Vec<u8>,
        pub terms: TermList,
    }
}

/// The calls of the outer hash. In a run with no proof each row counts as the row of zeros that the forger committed, so
/// that its own run goes on to the last test.
pub mod oracle {
    pub use aggregate_reference::oracle::*;
    pub fn tree_row(key: &Key, words: &[u64], index: u32, tree: u8) -> [u64; 4] {
        let forging = super::DESK.with_borrow(|d| d.forging);
        let zeros = vec![0; words.len()];
        aggregate_reference::oracle::tree_row(key, if forging { &zeros } else { words }, index, tree)
    }
}

/// A tree over rows of zeros, height by height.
struct Tree(Vec<Vec<[u64; 4]>>);
impl Tree {
    fn new(key: &oracle::Key, tree: u8, depth: usize, row: usize) -> Self {
        let zeros = vec![0; row];
        let leaf = |x| aggregate_reference::oracle::tree_row(key, &zeros, x, tree);
        let mut all: Vec<Vec<_>> = vec![(0..1u32 << depth).into_par_iter().map(leaf).collect()];
        for h in 1..=depth {
            let below = &all[h - 1];
            let node =
                |x: usize| oracle::tree_node(key, &below[2 * x], &below[2 * x + 1], x as u32, h as u8, tree);
            all.push((0..1usize << (depth - h)).into_par_iter().map(node).collect())
        }
        Self(all)
    }
    /// The siblings that a climb from these rising rows asks for, in its order.
    fn siblings(&self, mut at: Vec<u64>) -> Vec<u64> {
        let mut out = Vec::new();
        for h in 0..self.0.len() - 1 {
            let lone = |&&x: &&u64| at.binary_search(&(x ^ 1)).is_err();
            at.iter().filter(lone).for_each(|&x| out.extend(self.0[h][x as usize ^ 1]));
            at.iter_mut().for_each(|x| *x >>= 1);
            at.dedup()
        }
        out
    }
}

/// What a run of the verifier's steps shows, and what the forger keeps from run to run.
#[derive(Default)]
pub struct Desk {
    forging: bool,
    /// Whether each nonce is left at zero.
    idle: bool,
    levels: Vec<(Level, usize, usize)>,
    /// The words that differ from zero or from a path, by their place after the block of nonces.
    chosen: BTreeMap<usize, u64>,
    trees: BTreeMap<([u8; 64], u8), Rc<Tree>>,
    /// The nonces of the last run, which the next run tries first.
    kept: Vec<u64>,
    pub trials: u64,
    words: Vec<u64>,
    nonces: Vec<(u64, usize)>,
    gaps: BTreeMap<&'static str, E2>,
    /// The places of the first list, the last element of E4, the last halves and the first row.
    places: BTreeMap<&'static str, usize>,
    /// The lists of draws, each with the grinding value of the nonce before it.
    drawn: Vec<(u32, Vec<E2>)>,
    pub first_message: Vec<u64>,
}
thread_local! {
    pub static DESK: RefCell<Desk> = RefCell::default();
}
/// The two sides of a test, added. The steps call this before they compare.
pub fn seen(test: &'static str, gap: E2) {
    DESK.with_borrow_mut(|d| d.gaps.insert(test, gap));
}

pub mod outer_hash {
    use super::*;
    use aggregate_reference::Reader;
    pub use aggregate_reference::outer_hash::{ceil_log2, nonce_width};
    use constants::{LABEL_OUTER_ROUND, THR};
    use oracle::{Key, RoundOutput, bytes_of, round};
    use sha2::{Digest, Sha512};

    pub struct Words<'a>(Option<Reader<'a>>);
    impl Words<'_> {
        pub fn done(&self) -> bool {
            self.0.as_ref().is_none_or(Reader::done)
        }
    }
    pub struct Rounds<'a> {
        key: Key,
        system: u8,
        cv: [u64; 8],
        msg: Vec<u64>,
        round: u16,
        out: Option<RoundOutput>,
        block: &'a [u64],
        used: usize,
        last_nonce: u32,
        /// Single draws since the last word of the proof, roots read, levels queried, and the words that name rows.
        singles: usize,
        roots: usize,
        queried: usize,
        index: Vec<u64>,
        hints: std::collections::VecDeque<u64>,
        pub proof: Words<'a>,
    }
    fn passes(w: u64, ge: u32) -> bool {
        let g = ge % 64;
        w & ((1 << g) - 1) == 0 && (w >> g) & 255 < THR[ge as usize / 64]
    }
    impl<'a> Rounds<'a> {
        pub fn new(system: u8, key: Key, proof: &'a [u64], block_words: usize) -> Result<Self, Refusal> {
            let mut given = (!DESK.with_borrow(|d| d.forging)).then(|| Reader::new(proof));
            let block = given.as_mut().map_or(Ok(&[][..]), |r| r.take(block_words))?;
            let (msg, index, hints, proof) = (Vec::new(), Vec::new(), Default::default(), Words(given));
            let (cv, round, out, used, last_nonce, singles, roots, queried) =
                ([0; 8], 0, None, 0, 0, 0, 0, 0);
            Ok(Self {
                key,
                system,
                cv,
                msg,
                round,
                out,
                block,
                used,
                last_nonce,
                singles,
                roots,
                queried,
                index,
                hints,
                proof,
            })
        }
        fn tree(&self, level: usize) -> Rc<Tree> {
            let number = if level == 0 { 1 } else { 15 + level as u8 };
            DESK.with_borrow_mut(|d| {
                let (_, depth, row) = d.levels[level];
                let made = || Rc::new(Tree::new(&self.key, number, depth, row));
                d.trees.retain(|k, _| k.0 == self.key.0);
                d.trees.entry((self.key.0, number)).or_insert_with(made).clone()
            })
        }
        fn take(&mut self, n: usize, place: &'static str) -> Result<&'a [u64], Refusal> {
            let place = if self.singles >= 10 { "halves" } else { place };
            self.singles = 0;
            if let Some(r) = &mut self.proof.0 {
                return r.take(n);
            }
            let mut w: Vec<u64> = (0..n).map(|_| self.hints.pop_front().unwrap_or(0)).collect();
            DESK.with_borrow_mut(|d| {
                let at = d.words.len();
                d.chosen.range(at..at + n).for_each(|(i, x)| w[i - at] ^= x);
                d.words.extend(&w);
                if matches!(place, "list" | "row") {
                    d.places.entry(place).or_insert(at);
                } else {
                    d.places.insert(place, at);
                }
            });
            Ok(w.leak())
        }
        fn absorbed(&mut self, n: usize, place: &'static str) -> Result<&'a [u64], Refusal> {
            let w = self.take(n, place)?;
            self.absorb(w);
            Ok(w)
        }
        pub fn absorb(&mut self, ws: &[u64]) {
            self.msg.extend_from_slice(ws)
        }
        fn word(&mut self) -> u64 {
            if !self.msg.is_empty() || self.out.is_none() {
                if self.round == 0 {
                    DESK.with_borrow_mut(|d| d.first_message = self.msg.clone())
                }
                let o = round(&self.key, self.system, self.round, &self.cv, &self.msg);
                (self.cv, self.round) = (o.cv, self.round + 1);
                self.out = Some(o);
                self.msg.clear()
            }
            self.out.as_mut().unwrap().word()
        }
        /// A word that names rows. After the last of a level, the rows and paths are laid out.
        pub fn draw(&mut self) -> u64 {
            let w = self.word();
            self.index.push(w);
            let Some(&(level, depth, row)) =
                DESK.with_borrow(|d| d.levels.get(self.queried).copied()).as_ref()
            else {
                return w;
            };
            if self.index.len() == level.t.div_ceil(2) {
                let iw = std::mem::take(&mut self.index);
                let mut xs: Vec<u64> = (0..level.t)
                    .map(|h| (iw[h % iw.len()] >> (32 * (h / iw.len()))) % (1 << depth))
                    .collect();
                xs.sort();
                xs.dedup();
                let last = DESK.with_borrow(|d| d.levels.len()) == self.queried + 1;
                self.hints.extend(vec![0; xs.len() * (row - 2 * usize::from(last))]);
                self.hints.extend(self.tree(self.queried).siblings(xs));
                self.queried += 1
            }
            w
        }
        pub fn read(&mut self) -> Result<E2, Refusal> {
            Ok(E2::from_words(self.absorbed(2, "")?))
        }
        pub fn reads(&mut self, n: usize) -> Result<Vec<E2>, Refusal> {
            (0..n).map(|_| self.read()).collect()
        }
        pub fn read4(&mut self) -> Result<E4, Refusal> {
            Ok(E4::from_words(self.absorbed(4, "four")?))
        }
        pub fn read_list(&mut self, n: usize) -> Result<Vec<E2>, Refusal> {
            let w = self.absorbed(2 * n, "list")?;
            Ok((0..n).map(|i| E2([K(w[i]), K(w[n + i])])).collect())
        }
        pub fn read_root(&mut self) -> Result<[u64; 4], Refusal> {
            if self.proof.0.is_none() {
                self.hints.extend(self.tree(self.roots).0.last().unwrap()[0]);
                self.roots += 1
            }
            Ok(self.absorbed(4, "")?.try_into().unwrap())
        }
        pub fn hint(&mut self, n: usize) -> Result<&'a [u64], Refusal> {
            self.take(n, if self.hints.is_empty() { "" } else { "row" })
        }
        pub fn chal(&mut self) -> E2 {
            self.singles += 1;
            E2([K(self.word()), K(self.word())])
        }
        pub fn chals(&mut self, n: usize) -> Vec<E2> {
            let all: Vec<E2> = (0..n).map(|_| E2([K(self.word()), K(self.word())])).collect();
            DESK.with_borrow_mut(|d| d.drawn.push((self.last_nonce, all.clone())));
            all
        }
        /// The least nonce that passes, or the one of the last run if it still does.
        fn grind(&self, ge: u32, width: usize) -> u64 {
            let m = self.msg.len() + 1;
            let zeros = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2][(9 + m) % 16];
            let head = m as u64 | u64::from(self.round) << 32 | u64::from(self.system) << 48;
            let mut label = LABEL_OUTER_ROUND.to_vec();
            label.resize(64, 0);
            let body = bytes_of(&[&[head][..], &self.cv, &vec![0; zeros], &self.msg].concat());
            let start = Sha512::new().chain_update(label).chain_update(self.key.0).chain_update(body);
            let good = |n: u64| {
                let d =
                    start.clone().chain_update(n.to_le_bytes()).chain_update(1u32.to_le_bytes()).finalize();
                passes(u64::from_le_bytes(d[..8].try_into().unwrap()), ge)
            };
            if let Some(n) = DESK.with_borrow(|d| d.kept.get(d.nonces.len()).copied()).filter(|&n| good(n)) {
                return n;
            }
            let block = |b: u64| (b << 13..(b + 1) << 13).into_par_iter().find_first(|&n| good(n));
            let n = (0..1 << (width - 13)).find_map(block).expect("a nonce exists");
            DESK.with_borrow_mut(|d| d.trials += n + 1);
            n
        }
        pub fn nonce(&mut self, ge: u32) -> Result<(), Refusal> {
            let (width, idle) = (nonce_width(ge), DESK.with_borrow(|d| d.idle));
            let n = if self.proof.0.is_some() {
                (0..width)
                    .map(|i| (self.block[(self.used + i) / 64] >> ((self.used + i) % 64) & 1) << i)
                    .sum()
            } else if idle {
                0
            } else {
                self.grind(ge, width)
            };
            DESK.with_borrow_mut(|d| d.nonces.push((n, width)));
            (self.used, self.last_nonce) = (self.used + width, ge);
            self.absorb(&[n]);
            if passes(self.word(), ge) || idle { Ok(()) } else { Err(Refusal::Proof("grinding")) }
        }
        pub fn pow(&mut self, deg: u64) -> Result<(), Refusal> {
            self.nonce(ceil_log2(deg) + 14)
        }
        pub fn block_rest_zero(&self) -> bool {
            true
        }
    }
}

/// x^(2^n - 2), the inverse in a field of 2^n elements.
fn inverse<F: Field>(x: F, n: usize) -> F {
    let (mut r, mut b) = (F::ONE, x * x);
    for _ in 1..n {
        r *= b;
        b *= b
    }
    r
}
/// The words a, b of K with a x + b y = g.
fn two_words(x: E2, y: E2, g: E2) -> [u64; 2] {
    let ([x0, x1], [y0, y1], [g0, g1]) = (x.0, y.0, g.0);
    let d = inverse(x0 * y1 + x1 * y0, 64);
    [((g0 * y1 + g1 * y0) * d).0, ((x0 * g1 + x1 * g0) * d).0]
}

/// The words at which f takes the value g, if f is affine over K.
pub fn solved(f: impl Fn([u64; 2]) -> E2, g: E2) -> [u64; 2] {
    let base = f([0, 0]);
    two_words(f([1, 0]) + base, f([0, 1]) + base, base + g)
}

/// What an aggregate claims: a set for each inner proof, one message, and the accumulator.
#[derive(Clone)]
pub struct Claim {
    pub sets: Vec<Vec<usize>>,
    pub message: Vec<u8>,
    pub point: Vec<E4>,
    pub value: E4,
}

/// A system and a header of one shard, from public values.
pub struct Target {
    pub sys: System,
    tied: tables::Tied,
    spare: usize,
    header: Vec<u64>,
    pub id: [u8; 64],
}
impl Target {
    /// The system byte 19 is the fast system of the ring digest at 256 keys (two-layer-variants.md, section 1).
    pub fn new(byte: u8, header: &[u8], id: &[u8]) -> Self {
        let pin = |all: &'static [SystemPin]| &all.iter().find(|p| p.class == byte).unwrap().pin;
        let (sys, pin, spare) = match constants::system(byte) {
            Some(sys) => (sys, pin(pins_module()), 64),
            None => {
                assert_eq!(byte, 19);
                let (near, pin) = (constants::system(18).unwrap(), pin(pins_ring()));
                let class = Class { hmax: 240, ..near.class };
                let sys =
                    System { byte: 19, class, big_mr: 18, nb: 128, m: 18, cut: 393216, key: pin.key, ..near };
                (sys, pin, 16)
            }
        };
        let terms = tables::parse(&plain_terms(pin).unwrap()).unwrap();
        let tied = tables::Tied { serves: vec![byte], terms };
        Self { sys, tied, spare, header: words_of(header), id: id.try_into().unwrap() }
    }
    fn salt(&self) -> [u64; 7] {
        aggregate_reference::register::salt_words(self.header[8..15].try_into().unwrap())
    }
    fn bitmap_bytes(&self) -> usize {
        (self.header[0] >> 32).div_ceil(8) as usize
    }
    /// The coordinates that an aggregate carries, in its order.
    fn free(&self) -> Vec<usize> {
        let (mu, mr) = (self.sys.big_mu, self.sys.big_mr);
        let free = |&i: &usize| i < self.sys.class.cz || (mu..mu + 18).contains(&i) || i >= mu + mr;
        (0..mu + mr + 5).rev().filter(free).collect()
    }
    /// Tab + Msg at a point.
    fn value(&self, message: &[u8], sets: &[Vec<usize>], point: &[E4]) -> E4 {
        let (mu, mr, nu) = (self.sys.big_mu, self.sys.big_mr, self.sys.class.nu as usize);
        let row =
            |x: usize, set: &Vec<usize>| if x < self.spare + set.len() { words(message) } else { [0; 27] };
        let tables: Vec<Vec<_>> =
            sets.iter().map(|set| (0..1 << nu).map(|x| row(x, set)).collect()).collect();
        self.tied.terms.tab(point) + msg(point, mu, mr, nu, &tables)
    }
    /// A claim with a true accumulator at a fixed point.
    pub fn claim(&self, sets: Vec<Vec<usize>>, message: &[u8]) -> Claim {
        let mut point = vec![E4::ZERO; self.tied.terms.nv()];
        *point.last_mut().unwrap() = E4::ONE;
        self.free().into_iter().for_each(|i| point[i] = E4::from_words(&[i as u64 + 2, 3, 5, 7]));
        Claim { value: self.value(message, &sets, &point), sets, message: message.into(), point }
    }
    fn bitmap(&self, set: &[usize]) -> Vec<u64> {
        let mut bits = vec![0; 1 << (self.sys.class.nu - 6)];
        set.iter().for_each(|i| bits[i / 64] |= 1 << (i % 64));
        bits
    }
    pub fn statement(&self, c: &Claim) -> Vec<u64> {
        let mut stmt = [&[1, 65535][..], &self.sys.key, &self.header[1..8], &self.salt()].concat();
        stmt.resize(32, 0);
        stmt.extend(c.point.iter().rev().chain([&c.value]).flat_map(|e| e.words()));
        let entry = |set: &Vec<usize>| {
            [self.bitmap(set), digest(&self.salt(), &vec![&c.message[..]; set.len()]).to_vec()]
        };
        stmt.extend(c.sets.iter().flat_map(entry).flatten());
        stmt
    }
    pub fn bytes(&self, c: &Claim, proof: &[u64]) -> Vec<u8> {
        let acc: Vec<u64> =
            self.free().iter().map(|&i| &c.point[i]).chain([&c.value]).flat_map(|e| e.words()).collect();
        let entry =
            |set: &Vec<usize>| [&[0], &oracle::bytes_of(&self.bitmap(set))[..self.bitmap_bytes()]].concat();
        let entries: Vec<u8> = c.sets.iter().flat_map(entry).collect();
        [&[self.sys.byte][..], &entries, &oracle::bytes_of(&[&acc[..], proof].concat())].concat()
    }
    /// The claim and the outer proof in the bytes of an aggregate on this message.
    pub fn parts(&self, bytes: &[u8], message: &[u8]) -> (Claim, Vec<u64>) {
        let (entries, rest) = bytes[1..].split_at(self.sys.k * (1 + self.bitmap_bytes()));
        let set = |e: &[u8]| (0..8 * e.len() - 8).filter(|i| e[1 + i / 8] >> (i % 8) & 1 == 1).collect();
        let sets = entries.chunks(1 + self.bitmap_bytes()).map(set).collect();
        let (mut c, free, rest) = (self.claim(sets, message), self.free(), words_of(rest));
        free.iter().enumerate().for_each(|(j, &i)| c.point[i] = E4::from_words(&rest[4 * j..]));
        c.value = E4::from_words(&rest[4 * free.len()..]);
        (c, rest[4 * free.len() + 4..].to_vec())
    }

    /// The weight of each word of the statement in step 6, from a run of the verifier's steps on an accepted proof.
    pub fn weights(&self, c: &Claim, proof: &[u64]) -> Vec<E2> {
        DESK.set(Desk::default());
        steps::outer::outer_verify(&self.sys, &self.tied, &self.id, &self.statement(c), proof).unwrap();
        let ts = |x: &&(u32, Vec<E2>)| x.0 == self.sys.gm && x.1.len() == self.sys.sl;
        DESK.with_borrow(|d| field::eq_table(&d.drawn.iter().find(ts).unwrap().1))
    }
    /// The sum that step 6 takes of a statement.
    pub fn weighed(&self, weights: &[E2], c: &Claim) -> E2 {
        self.statement(c).iter().zip(weights).fold(E2::ZERO, |s, (&x, &w)| s + w * code::lift(x))
    }
    /// The weight of the bit of an index in the first bitmap.
    pub fn bit_weight(&self, weights: &[E2], index: usize) -> E2 {
        weights[32 + 4 * (self.tied.terms.nv() + 1) + index / 64] * code::lift(1 << (index % 64))
    }
    /// The claim with a + b Y added to coordinate 0 of its point, and the true value there.
    pub fn shifted(&self, c: &Claim, [a, b]: [u64; 2]) -> Claim {
        let mut point = c.point.clone();
        point[0] += E4::from_words(&[a, b, 0, 0]);
        Claim { value: self.value(&c.message, &c.sets, &point), point, ..c.clone() }
    }
}

/// An outer proof made with no witness.
pub struct Bare<'a> {
    target: &'a Target,
    stmt: Vec<u64>,
}
impl<'a> Bare<'a> {
    /// It passes the linear check and the test on rows by the values that are sent just before them.
    pub fn new(target: &'a Target, c: &Claim) -> Self {
        Self::made(target, c, false)
    }
    /// The same with no search for nonces.
    pub fn idle(target: &'a Target, c: &Claim) -> Self {
        Self::made(target, c, true)
    }
    fn made(target: &'a Target, c: &Claim, idle: bool) -> Self {
        let (sys, mut n) = (&target.sys, target.sys.mu);
        let level = |(i, l): (usize, &Level)| {
            n -= l.k;
            (*l, n + l.rate, if i == 0 { (((1 << sys.mu) - sys.cut) >> n) as usize } else { 2 << l.k })
        };
        let (levels, trees) = (sys.levels.iter().enumerate().map(level).collect(), DESK.take().trees);
        DESK.set(Desk { forging: true, idle, levels, trees, ..Desk::default() });
        let b = Self { target, stmt: target.statement(c) };
        let [x, y] = b.element("linear", "list").0;
        b.choose("list", &[(0, x.0), (64, y.0)]);
        let z = emb(b.element("rows", "four")).words();
        b.choose("four", &[(0, z[0]), (1, z[1]), (2, z[2]), (3, z[3])]);
        b
    }
    /// A run of the verifier's steps, and the gap at this test.
    fn gap(&self, test: &str) -> E2 {
        DESK.with_borrow_mut(|d| {
            let nonces = std::mem::take(&mut d.nonces);
            d.kept.resize(d.kept.len().max(nonces.len()), 0);
            nonces.iter().enumerate().for_each(|(i, x)| d.kept[i] = x.0);
            (d.words, d.gaps, d.places) = Default::default()
        });
        let t = self.target;
        let _ = steps::outer::outer_verify(&t.sys, &t.tied, &t.id, &self.stmt, &[]);
        DESK.with_borrow(|d| d.gaps[test])
    }
    fn choose(&self, place: &str, words: &[(usize, u64)]) {
        DESK.with_borrow_mut(|d| {
            let at = d.places[place];
            d.chosen.extend(words.iter().map(|&(i, x)| (at + i, x)))
        })
    }
    /// The element of E2 at this place that closes the gap, if the gap is affine in it.
    fn element(&self, test: &str, place: &str) -> E2 {
        let zero = self.gap(test);
        self.choose(place, &[(0, 1)]);
        zero * inverse(zero + self.gap(test), 128)
    }
    /// Fits two words of the first opened row to the last test.
    pub fn fit_row(&self) {
        let zero = self.gap("last");
        self.choose("row", &[(0, 1)]);
        let x = self.gap("last") + zero;
        self.choose("row", &[(0, 0), (1, 1)]);
        let [a, b] = two_words(x, self.gap("last") + zero, zero);
        self.choose("row", &[(0, a), (1, b)])
    }
    /// Fits the first of the last values at samples to the last test.
    pub fn fit_sample(&self) {
        let [x, y] = self.element("last", "halves").0;
        self.choose("halves", &[(0, x.0), (1, y.0)])
    }
    /// The gap at the last test.
    pub fn last(&self) -> E2 {
        self.gap("last")
    }
    /// The words of the proof as it stands.
    pub fn proof(&self) -> Vec<u64> {
        self.gap("last");
        DESK.with_borrow(|d| {
            let bits: Vec<u64> =
                d.nonces.iter().flat_map(|&(n, w)| (0..w).map(move |i| n >> i & 1)).collect();
            let word = |x: &[u64]| x.iter().enumerate().map(|(i, b)| b << i).sum();
            bits.chunks(64).map(word).chain(d.words.iter().copied()).collect()
        })
    }
}
