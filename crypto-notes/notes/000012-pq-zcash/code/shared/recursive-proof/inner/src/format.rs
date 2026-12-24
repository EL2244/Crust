//! A format: sizes, constraints (Appendix A of the page) and the start string FD.
use crate::tree::{tree_hash, Quad, POS_LEAF, POS_NODE, POS_RECORD};
use prover::field::kinv;
use prover::hash::SCHED;

/// Places of a line's words.
pub const G: usize = 240;
pub const ZL: usize = 244;
pub const ZH: usize = 248;
pub const TT: usize = 252;
pub const PV: usize = 256;
pub const NX: usize = 260;
pub const PK: usize = 264;
pub const PN: usize = 268;
pub const PL: usize = 269;
pub const PC: usize = 270;
pub const WW: usize = 271;
pub const SEL: usize = 272;
pub const FL: usize = 273;
pub const ID: usize = 274;
pub const ST: usize = 275;
pub const EN: usize = 276;
/// BLAKE3's first state: d at 280, b at 282, a at 284, c at 286.
pub const STATE: usize = 280;
pub const SUMS: usize = 288;
pub const OUT: usize = 404;
pub const BORROWS: usize = 408;
pub const NK: usize = 472;
pub const IN: usize = 476;
/// Bits of the word fl.
pub const BIT_U: usize = 16;
pub const BIT_E: usize = 20;
pub const LIVE: usize = 24;
pub const CT: usize = 25;
pub const SA: usize = 26;
pub const PORTS: usize = 8;
/// The key that starts a service chain, on the test network.
pub const K0: Quad = [0xdd7b310ecfa0d906, 0x40ac9aceb22094ea, 0xbae0d2c11854518a, 0xe20cc9f03ffa39c7];
/// The chaining value of a list's digest, on the test network.
pub const KL: Quad = [0xc834d39062495468, 0xc7a47cdfc22b91cb, 0x3010611f3df79ad6, 0x773101c8e55a380e];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    History,
    Service,
    /// The service proof with a forward digest (notes/sets/absence-proof-merging.md).
    List,
}

/// Fold bits before the level, strata, depth of a stratum, grinding bits at the points.
#[derive(Clone, Copy, Debug)]
pub struct Level {
    pub fold: usize,
    pub t: usize,
    pub d: usize,
    pub g: usize,
}

/// What a term reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    One,
    Statement(usize),
    Word(usize),
}

/// One summand of A (table 0), B (1) or C (2) at the position (lam, q), in component `comp`, times `co`.
/// It reads bit `j` of its source if `bit`, and otherwise the bytes in the mask `j`; `row` is 0 (this line), 1 (the next), 2 (all).
#[derive(Clone, Copy, Debug)]
pub struct Term {
    pub table: usize,
    pub lam: usize,
    pub q: usize,
    pub comp: usize,
    pub src: Source,
    pub bit: bool,
    pub j: usize,
    pub row: usize,
    pub co: u64,
}
impl Term {
    pub fn place(&self) -> usize {
        16 * self.q + self.lam
    }
    /// The bits that the term keeps of a word.
    pub fn mask(&self) -> u64 {
        (0..8).filter(|b| self.j >> b & 1 == 1).fold(0, |m, b| m | 0xff << (8 * b))
    }
}

/// Halves of words are numbered from word 240. The numbers after the line's last half are XOR-and-rotate nodes.
#[derive(Clone, Copy, Debug)]
pub enum Gate {
    /// Sum number `i`, of two halves or nodes (None is zero).
    Add { i: usize, x: Option<usize>, y: Option<usize> },
    /// A new node, (x + y) rotated right by r.
    Rot { x: usize, y: usize, r: u32 },
}
/// The half that holds sum i.
pub const fn sum_half(i: usize) -> usize {
    2 * (SUMS - G) + i
}
/// The position of the constraints on sum i.
pub const fn sum_place(i: usize) -> usize {
    (if i < 256 { 128 } else { 256 }) + i / 2
}

#[derive(Clone)]
pub struct Format {
    pub kind: Kind,
    /// The constant C in the tags.
    pub tag: u64,
    /// The table has 4 * 2^lr lines.
    pub lr: usize,
    pub levels: Vec<Level>,
    /// Grinding bits of the ring switch and of each fold.
    pub grind: (usize, usize),
    /// The ledger's quad that keys the trees.
    pub pk: Quad,
    pub terms: Vec<Term>,
    /// The compression, in an order of evaluation.
    pub gates: Vec<Gate>,
    pub fd: Quad,
}

impl Format {
    /// H of the 81 kB variant.
    pub fn history(pk: Quad) -> Format {
        Format::new(Kind::History, 0x333, 12, &[(0, 56, 16, 19), (4, 36, 16, 16), (4, 25, 16, 17)], (8, 8), pk)
    }
    /// Sv of the 81 kB variant.
    pub fn service(pk: Quad) -> Format {
        Format::new(Kind::Service, 0x332, 10, &[(0, 45, 15, 20), (4, 32, 14, 16), (4, 24, 13, 18)], (0, 0), pk)
    }
    /// The list proof. It takes the place of Sv in its ledger, and so keeps Sv's constant.
    pub fn list(pk: Quad) -> Format {
        Format::new(Kind::List, 0x332, 10, &[(0, 45, 15, 20), (4, 32, 14, 16), (4, 24, 13, 18)], (0, 0), pk)
    }
    /// H of the 128 kB variant.
    pub fn history_cube(pk: Quad) -> Format {
        Format::new(Kind::History, 0x335, 12, &[(0, 76, 16, 20), (4, 55, 15, 18), (4, 46, 13, 15)], (8, 8), pk)
    }
    /// Sv of the 128 kB variant.
    pub fn service_cube(pk: Quad) -> Format {
        Format::new(Kind::Service, 0x334, 10, &[(0, 61, 15, 19), (4, 44, 14, 16), (4, 34, 13, 15)], (0, 0), pk)
    }
    /// H at the unique-decoding radius, for 132 bits.
    pub fn history_unique(pk: Quad) -> Format {
        Format::new(Kind::History, 0x337, 12, &[(0, 132, 13, 18), (4, 127, 10, 17), (3, 121, 8, 17)], (0, 0), pk)
    }
    /// Sv at the unique-decoding radius, for 132 bits.
    pub fn service_unique(pk: Quad) -> Format {
        Format::new(Kind::Service, 0x336, 10, &[(0, 125, 12, 18), (4, 137, 7, 17)], (0, 0), pk)
    }
    pub fn new(kind: Kind, tag: u64, lr: usize, lv: &[(usize, usize, usize, usize)], grind: (usize, usize), pk: Quad) -> Format {
        let levels = lv.iter().map(|&(fold, t, d, g)| Level { fold, t, d, g }).collect();
        let mut f = Format { kind, tag, lr, levels, grind, pk, terms: terms(kind, &pk), gates: gates(kind), fd: [0; 4] };
        f.fd = f.digest();
        f
    }
    pub fn service_kind(&self) -> bool {
        self.kind != Kind::History
    }
    /// Groups of 16 words in a line.
    pub fn slots(&self) -> usize {
        if self.service_kind() {
            30
        } else {
            26
        }
    }
    pub fn words(&self) -> usize {
        16 * self.slots()
    }
    /// Halves from word 240 to the end of a line.
    pub fn halves(&self) -> usize {
        2 * (self.words() - G)
    }
    /// Bits of a line's number.
    pub fn o(&self) -> usize {
        self.lr + 2
    }
    /// Bits of a position.
    pub fn pi(&self) -> usize {
        8 + self.service_kind() as usize
    }
    /// Bits of a coefficient's index at level l.
    pub fn m(&self, l: usize) -> usize {
        self.lr + 5 - self.levels[..=l].iter().map(|x| x.fold).sum::<usize>()
    }
    pub fn k(&self, l: usize) -> usize {
        if l == 0 {
            self.slots() << self.lr
        } else {
            1 << self.m(l)
        }
    }
    /// Rows of level l, and words in a column.
    pub fn rows(&self, l: usize) -> usize {
        if l == 0 {
            64
        } else {
            self.k(l - 1).div_ceil(self.k(l))
        }
    }
    pub fn width(&self, l: usize) -> usize {
        self.rows(l) * if l == 0 { 1 } else { 3 }
    }
    pub fn shape(&self) -> String {
        self.levels.iter().map(|x| format!("{},{},{},{}", x.fold, x.t, x.d, x.g)).collect::<Vec<_>>().join(";")
    }
    /// The tag of a call: index, kind, level, block number.
    pub fn call_tag(&self, kind: u64, level: u64, block: u64, index: u64) -> u64 {
        index | kind << 32 | level << 36 | block << 40 | self.tag << 48
    }

    fn digest(&self) -> Quad {
        let mut w = vec![4, self.lr as u64, 12, 14, PORTS as u64, (self.grind.0 + 256 * self.grind.1) as u64];
        let mut s = self.shape().into_bytes();
        s.resize(26 * 8, 0);
        w.extend(s.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())));
        for e in &self.terms {
            let src = match e.src {
                Source::One => -1,
                Source::Statement(i) => -2 - i as i32,
                Source::Word(i) => i as i32,
            };
            let low = e.table | e.lam << 2 | e.q << 7 | e.comp << 11 | (e.bit as usize) << 16 | e.j << 20 | e.row << 28;
            w.extend([low as u64 | (src as u32 as u64) << 32, e.co]);
        }
        let mut adds = vec![];
        let p = |x: Option<usize>| x.map_or(0, |x| x as u64 + 1);
        for g in &self.gates {
            match *g {
                Gate::Rot { x, y, r } => w.push((x | y << 12) as u64 | (r as u64) << 24),
                Gate::Add { i, x, y } if self.service_kind() => adds.push((0, p(x) | p(y) << 10 | (i as u64) << 20)),
                Gate::Add { i, x, y } => adds.push((i, p(x) | p(y) << 12)),
            }
        }
        adds.sort_by_key(|a| a.0); // H lists its adders by number, Sv in the order of evaluation
        w.extend(adds.iter().map(|a| a.1));
        if self.kind == Kind::List {
            w.extend((0..336).map(|i| if i < 315 { lane_source(i / 21, i % 21) as u64 + 1 } else { 0 }));
            w.extend([self.tag << 48, 30, 408, 244, 240, 248, 0x6d734348]);
        }
        w.push(w.len() as u64);
        w.resize(w.len().next_multiple_of(16), 0);
        w.chunks(16).enumerate().fold([0; 4], |k, (i, m)| tree_hash(&k, m.try_into().unwrap(), i as u64 | 0xae << 56))
    }
}

/// The word that feeds lane n < 21 of Keccak call a < 15.
pub fn lane_source(a: usize, n: usize) -> usize {
    match (n, a) {
        (20, 0) => PL,
        (20, 14) => PC,
        (20, _) => PN,
        (0..=3, 14) => PV + n,
        (0..=3, _) => PK + n,
        _ => 16 * a + n - 4,
    }
}

struct Terms(Vec<Term>);
impl Terms {
    fn bit(&mut self, table: usize, lam: usize, q: usize, comp: usize, w: usize, j: usize) {
        self.0.push(Term { table, lam, q, comp, src: Source::Word(w), bit: true, j, row: 0, co: 1 });
    }
    /// n words from w on, in n components from comp on
    fn words(&mut self, table: usize, lam: usize, q: usize, comp: usize, w: usize, n: usize, row: usize) {
        for h in 0..n {
            self.0.push(Term { table, lam, q, comp: comp + h, src: Source::Word(w + h), bit: false, j: 255, row, co: 1 });
        }
    }
    fn bytes(&mut self, table: usize, lam: usize, q: usize, comp: usize, w: usize, j: usize, co: u64) {
        self.0.push(Term { table, lam, q, comp, src: Source::Word(w), bit: false, j, row: 0, co });
    }
    fn public(&mut self, lam: usize, q: usize, comp: usize, i: usize, n: usize, co: u64) {
        for h in 0..n {
            let src = Source::Statement(i + h);
            self.0.push(Term { table: 1, lam, q, comp: comp + h, src, bit: false, j: 255, row: 0, co });
        }
    }
    fn constant(&mut self, lam: usize, q: usize, comp: usize, co: u64) {
        self.0.push(Term { table: 1, lam, q, comp, src: Source::One, bit: false, j: 255, row: 0, co });
    }
    fn key(&mut self, lam: usize, q: usize, comp: usize) {
        self.words(1, lam, q, comp, STATE + 4, 2, 0);
        self.words(1, lam, q, comp + 2, STATE + 2, 2, 0);
    }
}

/// The constraints over K, in the order in which FD hashes them.
fn terms(kind: Kind, pk: &Quad) -> Vec<Term> {
    let (sv, ls) = (kind != Kind::History, kind == Kind::List);
    let mut t = Terms(vec![]);
    let (a, b, c) = (0, 1, 2);
    // links from each call to the next, and the exit to the record
    (0..52).for_each(|i| t.bit(a, i / 4, i % 4, 0, SEL, i));
    (0..52).for_each(|i| t.words(b, i / 4, i % 4, 0, 16 + 4 * i, 4, 0));
    (0..14).for_each(|i| t.bit(a, i, 4, 0, FL, i));
    (0..14).for_each(|i| t.words(b, i, 4, 0, TT, 4, 0));
    for i in 0..52 {
        t.bit(c, i / 4, 6, 0, SEL, i);
        t.bit(c, i / 4 + 1, 6, 0, SEL, i);
    }
    (0..14).for_each(|i| t.bit(c, i, 6, 0, FL, i));
    t.bit(c, 0, 6, 0, FL, LIVE);
    // the record hashes to hist or to the predecessor shown before
    t.bit(a, 14, 0, 0, FL, CT);
    t.bit(a, 14, 1, 0, FL, SA);
    t.public(14, 1, 0, 0, 4, 1);
    if ls {
        t.words(b, 14, 0, 4, OUT, 4, 0);
        t.words(b, 14, 0, 4, NK, 4, 0);
        t.words(c, 15, 4, 0, IN, 4, 0);
        t.words(c, 15, 4, 0, NK, 4, 1);
    } else if sv {
        (0..4).for_each(|h| t.constant(14, 1, 4 + h, K0[h]));
        (0..2).for_each(|q| t.key(14, q, 4));
        t.words(b, 14, 0, 4, NK, 4, 0);
        t.words(c, 15, 4, 0, OUT, 4, 0);
        t.words(c, 15, 4, 0, NK, 4, 1);
    }
    t.words(b, 14, 0, 0, NX, 4, 0);
    // ports
    for j in 0..PORTS {
        t.bit(a, j, 5, 0, ID, j);
        if !sv {
            t.public(j, 5, 0, 6 + 6 * j, 4, 1);
        }
        t.constant(j, 5, 4, 1);
    }
    (0..PORTS).for_each(|j| if sv { t.words(b, 8 + j, 5, 0, if ls { IN } else { OUT }, 4, 0) } else { t.key(j, 5, 0) });
    (0..PORTS).for_each(|j| t.bit(b, j, 5, 4, FL, LIVE));
    if ls {
        (0..PORTS).for_each(|j| t.bit(b, j, 5, 5, FL, SA));
        (0..PORTS).for_each(|j| t.bit(b, j, 5, 5, ST, j));
        for j in 0..PORTS / 2 {
            t.words(b, j, 7, 2, OUT, 4, 0);
            t.public(j, 7, 2, 6 + 6 * (j + PORTS / 2), 4, 1);
        }
        t.words(c, 15, 6, 4, STATE + 4, 2, 0);
        t.words(c, 15, 6, 6, STATE + 2, 2, 0);
        (0..4).for_each(|h| t.constant(15, 6, 4 + h, KL[h]));
    }
    let lo = if sv { 4 } else { 0 };
    for j in 0..PORTS {
        t.bit(a, 8 + j, 5, 0, EN, j);
        if sv {
            t.public(8 + j, 5, 0, 6 + 6 * j, 4, 1);
        }
        t.public(8 + j, 5, lo, 10 + 6 * j, 1, 1 << 24);
    }
    (0..PORTS).for_each(|j| t.bytes(b, 8 + j, 5, lo, PC, 0x38, 1));
    for j in 0..PORTS {
        t.bit(a, j, 7, 0, ST, j);
        t.constant(j, 7, 0, 1);
        t.constant(j, 7, 1, 1);
    }
    (0..PORTS).for_each(|j| t.bit(b, j, 7, 0, ID, j));
    (0..PORTS).for_each(|j| t.bit(b, j, 7, 1, FL, SA));
    // neighbors in the leaf, and the top digest in the record
    (0..3).for_each(|i| t.bit(a, 8 + i, 7, 0, FL, BIT_U + i));
    (0..3).for_each(|i| t.words(b, 8 + i, 7, 0, ZL, 8, 0));
    (0..3).for_each(|i| t.words(b, 8 + i, 7, 0, 4 * i, 4, 0));
    (0..3).for_each(|i| t.words(b, 8 + i, 7, 4, 4 * i + 4, 4, 0));
    (0..4).for_each(|i| t.bit(a, 12 + i, 7, 0, FL, BIT_E + i));
    (0..4).for_each(|i| t.words(b, 12 + i, 7, 0, TT, 4, 0));
    (0..4).for_each(|i| t.words(b, 12 + i, 7, 0, 224 + 4 * i, 4, 0));
    // keys, domains and constants of a live line
    t.bit(a, 11, 7, 0, FL, LIVE);
    t.bit(a, 15, 6, 0, FL, LIVE);
    for (h, x) in pk.iter().chain(&[POS_NODE, POS_LEAF, POS_RECORD]).enumerate() {
        t.constant(11, 7, h, *x);
    }
    t.constant(15, 6, 1, length_flags(kind));
    t.constant(15, 6, 2, 0xA54FF53A3C6EF372);
    t.constant(15, 6, 3, 0xBB67AE856A09E667);
    t.words(c, 11, 7, 0, PK, 6, 0);
    t.words(c, 11, 7, 7, WW, 1, 0);
    t.bytes(c, 11, 7, 6, PC, 0x80, 1);
    t.bytes(c, 11, 7, 7, PC, 7, 1 | 1 << 32);
    t.words(c, 15, 6, 0, STATE, 2, 0);
    t.words(c, 15, 6, 2, STATE + 6, 2, 0);
    // one choice of each kind, and both borrows
    for i in 0..5 {
        t.bit(c, 15, 0, i, FL, LIVE);
        for (comp, first, n) in [(0, BIT_U, 3), (1, BIT_E, 4), (2, CT, 2)] {
            if i < n {
                t.bit(c, 15, 0, comp, FL, first + i);
            }
        }
    }
    (0..2).for_each(|i| t.bit(c, 15, 0, 3 + i, BORROWS + 3 + 4 * i, 63));
    // from line to line
    t.words(c, 15, 1, 0, PV, 4, 0);
    t.words(c, 15, 1, 0, NX, 4, 1);
    for (w, row) in [(ID, 0), (EN, 0), (ID, 1), (ST, 1)] {
        t.words(c, 15, 1, 4, w, 1, row);
    }
    t.words(c, 15, 2, 0, ST, 1, 2);
    // the output of the compression
    t.words(c, 15, 3, 0, if sv { OUT } else { G }, 4, 0);
    for i in 0..2 {
        t.words(c, 15, 3, i, 396 + i, 1, 0);
        t.words(c, 15, 3, i, 399 - i, 1, 0);
    }
    for i in 0..2 {
        t.bytes(c, 15, 3, 2 + i, 402 + i, 0x33, 1 << 16);
        t.bytes(c, 15, 3, 2 + i, 402 + i, 0xcc, kinv(1 << 16));
    }
    t.0
}

/// Length and flags of a line's compression.
pub fn length_flags(kind: Kind) -> u64 {
    match kind {
        Kind::History => 32 | 10 << 32,
        Kind::Service => 40 | 27 << 32,
        Kind::List => 64 | 10 << 32,
    }
}

/// BLAKE3's compression as sums of halves. The last four pairs of sums commit to b and d, for the output.
fn gates(kind: Kind) -> Vec<Gate> {
    let sv = kind != Kind::History;
    let first_node = 2 * (16 * if sv { 30 } else { 26 } - G);
    let half = |w: usize, g: usize| 2 * (w - G) + g % 4;
    let (mut b, mut d): ([usize; 4], [usize; 4]) =
        (std::array::from_fn(|i| half(STATE + 2, i)), std::array::from_fn(|i| half(STATE, i)));
    let (mut o, mut nodes) = (vec![], first_node);
    for u in 0..29 {
        for g in 0..4 {
            let e = u / 2 % 2;
            let (i, j) = ((g + e) % 4, (g + 3 * e) % 4);
            let mut x = (u < 28).then(|| half(SUMS + 4 * u - 4, g));
            if u < 28 {
                let m = SCHED[u / 4][8 * e + 2 * g + u % 2];
                let with = if kind == Kind::List {
                    Some((256 + 4 * u + g, Some(if m < 8 { m } else { 2 * (IN - G) + m - 8 })))
                } else if sv {
                    Some((256 + 4 * u + g, if m < 8 { Some(m) } else { (m == 8).then(|| half(WW, 0)) }))
                } else {
                    (m == 0).then(|| (232 + u / 4, Some(half(WW, u / 4 % 2))))
                };
                if let Some((s, y)) = with {
                    o.push(Gate::Add { i: s, x, y });
                    x = Some(sum_half(s));
                }
            }
            o.push(Gate::Add { i: 8 * u + g, x, y: Some(b[i]) });
            o.push(Gate::Rot { x: d[j], y: sum_half(8 * u + g), r: 16 - 8 * (u as u32 % 2) });
            d[j] = nodes;
            nodes += 1;
            let x = (u < 28).then(|| half(SUMS + 4 * u - 2, g + 2 - 2 * (u % 2)));
            o.push(Gate::Add { i: 8 * u + 4 + g, x, y: Some(d[j]) });
            if u < 28 {
                o.push(Gate::Rot { x: b[i], y: sum_half(8 * u + 4 + g), r: 12 - 5 * (u as u32 % 2) });
                b[i] = nodes;
                nodes += 1;
            }
        }
    }
    if !sv {
        o.push(Gate::Add { i: 239, x: None, y: None });
    }
    o
}
