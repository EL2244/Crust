//! A section: the piece of circuit that a proof repeats. It takes a state to the next one.
use crate::gadgets::*;
use prover::cx::*;
use prover::hash::Dg;
use std::ops::Range;

/// The words of the state. All but the chain are zero while no unit is open.
pub const ELL: Range<usize> = 0..4;
pub const LIVE: usize = 4;
/// What the tuple hashes: branches, U, the counts as powers of x, the widths, phi, chi, pi.
pub const TUPLE_WORDS: Range<usize> = 5..27;
pub const BRANCH: Range<usize> = 5..7;
pub const U: Range<usize> = 7..11;
pub const THIN: usize = 11;
pub const FAT: usize = 12;
pub const WIDTHS: usize = 13;
pub const PHI: Range<usize> = 14..18;
pub const CHI: Range<usize> = 18..24;
pub const PI: Range<usize> = 24..27;
/// Chains of tile roots and of deferred txids, as made and as used up.
const TILES_MADE: Range<usize> = 27..31;
const TILES_USED: Range<usize> = 31..35;
const DEFERRED: Range<usize> = 35..39;
const RESUMED: Range<usize> = 39..43;
/// The walk: stack, word at hand, x^level (0 inside a member), and whether the word is leftmost in its block.
const PILE: Range<usize> = 43..47;
const AT: Range<usize> = 47..51;
const LEVEL: usize = 51;
const FIRST: usize = 52;
/// A wide bundle under way: the step's number, x^(fat groups so far), and the number of fat groups claimed.
const BUSY: usize = 53;
const STEP: usize = 54;
const SEEN: usize = 55;
const CLAIM: usize = 56;
pub const WORDS: usize = 57;
/// x^(tuples so far), which is passed along but not hashed with the state
pub const COUNT: usize = 57;
pub type State = [u64; WORDS + 1];

pub const FORMAT: u64 = 11;
pub const TILE_HEIGHT: usize = 4;
/// the depth of memos that slots and pairs open
pub const SHALLOW: usize = 4;
/// bits of a tag that are always kept, for n, o and d; up to SPREAD more depend on the unit
const KEPT: [usize; 3] = [18, 11, 12];
const SPREAD: usize = 21;
/// The widths of reader/lists.c (n, d, o), in unary.
pub fn widths(w: [usize; 3]) -> u64 {
    [w[0], w[2], w[1]].iter().enumerate().fold(0, |s, (i, w)| s | ((1 << (w - KEPT[i])) - 1) << (SPREAD * i))
}

#[derive(Clone, Copy, Debug)]
pub struct Sizes {
    pub tiles: usize,
    pub pairs: usize,
    pub wides: usize,
    pub walks: usize,
}
/// What a slot does with its wtxid.
#[derive(Clone, Copy, Default, PartialEq)]
pub enum Use {
    #[default]
    Empty,
    NoMemo,
    Defer,
    Open,
}
/// A bundle of one or two groups, in a slot or a pair.
#[derive(Clone, Default)]
pub struct Small {
    pub how: Use,
    pub wtxid: [u64; 24],
    pub txid: [u64; 24],
    pub head: Chunk,
    pub groups: [Dg; 2],
    pub before: Dg,
    pub long: [bool; 2],
}
#[derive(Clone, Default)]
pub struct Tile {
    pub slots: Vec<Small>,
    pub height: usize,
    pub used: bool,
}
/// Eight groups of a deferred bundle.
#[derive(Clone, Default)]
pub struct Wide {
    pub take: bool,
    pub before: Dg,
    pub txid: [u64; 24],
    pub fat: u64,
    pub seen: u64,
    pub chunks: [Chunk; 5],
    pub groups: [Dg; 8],
    pub path: Vec<Dg>,
    pub long: [bool; 8],
}
/// A step of the walk: open a node of the upper levels or of a member, or finish with a word and pop the next.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub enum Act {
    #[default]
    Rest,
    Upper,
    Member,
    Zero,
    Mints,
    Tile,
}
#[derive(Clone, Default)]
pub struct Walk {
    pub act: Act,
    /// the node's children, or the chain of tiles and the tile's root
    pub children: [Dg; 2],
    /// the stack below, the word on top and x^level; None if nothing is pushed or popped
    pub top: Option<(Dg, Dg, u64)>,
}
#[derive(Clone, Default)]
pub struct Section {
    /// the tuple's words; those that the circuit computes are not read
    pub open: Option<[u64; 22]>,
    pub tiles: Vec<Tile>,
    pub pairs: Vec<Small>,
    pub wides: Vec<Wide>,
    pub walks: Vec<Walk>,
    pub close: bool,
}

impl Section {
    /// The next value of phi, as the circuit computes it.
    pub fn phi(&self, z: Sizes, phi: &Dg) -> Dg {
        let slot = |i: usize| self.tiles.get(i >> TILE_HEIGHT).and_then(|t| t.slots.get(i % (1 << TILE_HEIGHT)));
        let slots = (0..z.tiles << TILE_HEIGHT)
            .map(|i| slot(i).map_or(vec![true, false, false], |s| vec![s.how == Use::Empty, s.how == Use::Defer, s.long[0]]));
        let pairs =
            (0..z.pairs).map(|i| self.pairs.get(i).map_or(vec![false; 3], |p| vec![p.how == Use::Open, p.long[0], p.long[1]]));
        let wides = (0..z.wides).map(|i| self.wides.get(i).map_or(vec![false; 9], |w| [&[w.take], &w.long[..]].concat()));
        let bits: Vec<bool> = slots.chain(pairs).chain(wides).flatten().collect();
        let words = bits.chunks(64).map(|b| b.iter().rev().fold(0, |s, x| s << 1 | *x as u64));
        hash(FLAGS, &phi.iter().copied().chain([z.tiles as u64]).chain(words).collect::<Vec<_>>())
    }
}

/// A tag cut into the bits that a short excerpt keeps, the rest of the top 40, and the low 24.
#[derive(Clone)]
struct Tag([Kv; 3]);
struct Head {
    n: Kv,
    branch: Kv,
    expiry: Kv,
    c: Kv,
    len: Kv,
    memo: Dv,
    groups: Dv,
}
struct Run<'a, 'b> {
    g: &'a mut G<'b>,
    s: Vec<Kv>,
    widths: Vec<Kv>,
    /// cuts whose constraint waits for two more of the same kind
    cuts: [Vec<(Vec<Kv>, Kv)>; 3],
    flags: Vec<Kv>,
}
fn wires<'a>(m: &[&'a [Kv]]) -> Vec<In<'a>> {
    m.iter().flat_map(|w| w.iter().map(In::Wire)).collect()
}

impl Run<'_, '_> {
    fn set(&mut self, r: Range<usize>, w: &[Kv]) {
        self.s[r].clone_from_slice(w)
    }
    /// b has the 64 bits of a tag in the order of memory; the tag is big-endian.
    fn cut(&mut self, kind: usize, b: &[Kv]) -> Tag {
        let placed: Vec<Kv> = (0..64).map(|p| b[p ^ 7].scale(1 << (63 - p))).collect();
        let all = |r: Range<usize>| placed[r].iter().fold(Kv::default(), |s, x| s.xor(x));
        let (k, th) = (KEPT[kind], &self.widths[SPREAD * kind..]);
        let more = self.g.word((0..SPREAD).fold(0, |s, i| s ^ placed[k + i].v() * (th[i].v() & 1)));
        self.cuts[kind].push((placed[k..k + SPREAD].to_vec(), more.clone()));
        let tag = Tag([all(0..k).xor(&more), all(k..40).xor(&more), all(40..64)]);
        if self.cuts[kind].len() == 3 {
            self.flush(kind);
        }
        tag
    }
    fn flush(&mut self, kind: usize) {
        let q = std::mem::take(&mut self.cuts[kind]);
        let columns: Vec<Vec<Kv>> = (0..SPREAD).map(|i| q.iter().map(|x| x.0[i].clone()).collect()).collect();
        let terms: Vec<_> = self.widths[SPREAD * kind..].iter().zip(&columns).map(|(t, c)| (t, &c[..])).collect();
        self.g.sum_is("cut", &terms, &q.iter().map(|x| x.1.clone()).collect::<Vec<_>>());
    }
    /// Multiplies the excerpt's form into pi, and counts it, if on is set.
    fn excerpt(&mut self, on: &Kv, fat: &Kv, long: bool, [n, o, d]: [&Tag; 3], w: &Kv, date: &[Kv; 2]) {
        let (g, s, z) = (&mut *self.g, &mut self.s, Kv::default());
        let long = g.bit(long);
        self.flags.push(long.clone());
        let (both, low) = (g.mul(fat, &long), number(&g.low(w, 24)));
        let w = g.mul(&long, &w.xor(&low)).xor(&low);
        let xi1 = pack(&[w, date[0].xor(&fat.scale(1 << 40)).xor(&long.scale(1 << 48)), date[1].clone()]);
        let terms = [
            (fat.f(), &pack(&[n.0[1].xor(&n.0[2]), z.clone(), d.0[0].clone()])),
            (long.f(), &pack(&[n.0[2].clone(), o.0[2].clone()])),
            (both.f(), &pack(&[n.0[2].clone(), z, d.0[2].clone()])),
            (&pack(&s[CHI][3..]), &xi1),
        ];
        let form = g.c.dot(terms, &pack(&xor(&s[CHI], &[n.0[0].clone(), o.0[0].clone(), Kv::default()])));
        let (form, pi) = (g.c.mul(on.f(), &g.c.not(&form)), pack(&s[PI]));
        s[PI].clone_from_slice(&g.c.mul_add(&pi, &form, &pi).unpack());
        let on_fat = g.mul(on, fat);
        for (i, b) in [(THIN, on.xor(&on_fat)), (FAT, on_fat)] {
            s[i] = g.raise(&s[i], &[b], |_| 1);
        }
    }
    fn txid(&mut self, t: &[u64; 24]) -> (Head, Dv) {
        let m = self.g.fresh(t);
        let (w, id) = self.g.hash(TXID, &m);
        let [n, branch, expiry, c, len] = [0, 2, 3, 4, 5].map(|i| w[i].clone());
        (Head { n, branch, expiry, c, len, memo: dv(&w[16..]), groups: dv(&w[20..]) }, id)
    }
    /// Two words that are zero if and only if actions, expiry, format and branch fit; and the date, without the size.
    fn foreign(&mut self, h: &Head, format: &Kv) -> ([Kv; 2], [Kv; 2]) {
        let g = &mut *self.g;
        let (none, low) = (g.is_zero(&h.expiry), number(&g.low(&h.expiry, 6)));
        let a = h.n.xor(&h.c.scale(4)).xor(&format.xor(&g.k(FORMAT)).scale(1 << 32)).xor(&none.scale(1 << 40));
        let b = g.mul(&h.branch.xor(&self.s[BRANCH][0]), &h.branch.xor(&self.s[BRANCH][1]));
        let day = h.expiry.xor(&low).scale(prover::field::kinv(64));
        ([a, b], [day, h.branch.xor(&g.k(FORMAT << 32))])
    }
    /// A bundle whose first chunk is m, taken to have c groups (1 or 2). If its shape could be exact with another
    /// number of groups, the constraints fail. Returns the bit that says the shape is exact.
    fn small(&mut self, c: usize, w: &Small, h: &Head, m: &[Kv], on: &Kv, groups: &[Dv]) -> Kv {
        let mut b: Vec<Kv> = m[..3 * c].iter().flat_map(|x| self.g.split(x, 64)).collect();
        b.extend(self.g.low(&m[3 * c], 16));
        let (mut diff, mut date) = self.foreign(h, &number(&b[..8]));
        let g = &mut *self.g;
        // the memo's length in words is 4 or 56 for one group, and 7, 59 or 112 for two
        let len = match c {
            1 => g.k(4).xor(&b[8].scale(4 ^ 56)),
            _ => g.k(7).xor(&b[8].xor(&b[9]).scale(7 ^ 59)).xor(&g.mul(&b[8], &b[9]).scale(7 ^ 112)),
        };
        let fits = g.bit(h.c.v() == c as u64);
        g.zero_if("groups", &fits, &[h.c.xor(&g.k(c as u64))]);
        diff[0].acc(&g.mul(&fits, &len.xor(&h.len)).scale(1 << 16));
        let exact = g.on_and_zero(on, &diff);
        g.zero_if("groups", &exact, &[g.not(&fits)]);
        date[0].acc(&g.k((c as u64 - 1) << 32));
        let field = |k: usize| &b[16 + 64 * k..80 + 64 * k];
        let mut d: Vec<Tag> = (0..c).map(|r| self.cut(2, field(2 * c + r))).collect();
        if c == 2 {
            let other = self.g.gate(&b[8], &[d[0].0[0].xor(&d[1].0[0]), d[0].0[2].xor(&d[1].0[2])]);
            d[1] = Tag([other[0].xor(&d[0].0[0]), Kv::default(), other[1].xor(&d[0].0[2])]);
        }
        for r in 0..c {
            let (n, o) = (self.cut(0, field(2 * r)), self.cut(1, field(2 * r + 1)));
            self.excerpt(&exact, &b[8 + r], w.long[r], [&n, &o, &d[r]], &groups[r][0], &date);
        }
        exact
    }
    /// A place for a wtxid. Returns the word, or zero.
    fn slot(&mut self, w: &Small, deferred: &mut Either) -> Either {
        let (h, id) = self.txid(&w.txid);
        let g = &mut *self.g;
        let m = [g.fresh(&w.wtxid[..12]), wires(&[&id]), g.fresh(&w.wtxid[16..])].concat();
        let (wtxid, how) = (g.hash(WTXID, &m).1, g.choice(4, w.how as usize, &g.k(1)));
        let m = g.chunk(&w.head, &[], SHALLOW, &how[3], (&how[1].xor(&how[3]), &h.memo));
        let (old, _, new) = g.node(DEFER, deferred, &Either::just(&id));
        *deferred = Either { bit: how[2].clone(), alt: new, plain: old };
        self.flags.extend([how[0].clone(), how[2].clone()]);
        self.small(1, w, &h, &m, &how[3], &[h.groups.clone()]);
        Either { bit: how[0].clone(), alt: Dv::default(), plain: wtxid }
    }
    /// A subtree of a member. A node either hashes its children or, if the right one is zero, repeats the left one.
    fn tile(&mut self, w: &Tile, deferred: &mut Either) {
        let blank = Small::default();
        let mut level: Vec<Either> =
            (0..1 << TILE_HEIGHT).map(|i| self.slot(w.slots.get(i).unwrap_or(&blank), deferred)).collect();
        let g = &mut *self.g;
        for l in 0..TILE_HEIGHT {
            let node = |p: &[Either]| {
                let (left, right, h) = g.node(BLOCK, &p[0], &p[1]);
                let bit = g.bit(l >= w.height || dval(&left) == [0; 4]);
                g.zero_if("pass", &bit, &right);
                Either { bit, alt: left, plain: h }
            };
            level = level.chunks(2).map(node).collect();
        }
        let (old, root, new) = g.node(TILES, &Either::just(&dv(&self.s[TILES_MADE])), &level[0]);
        let bit = g.bit(!w.used);
        g.zero_if("tile", &bit, &root);
        let made = g.settle(&Either { bit, alt: old, plain: new });
        self.set(TILES_MADE, &made);
    }
    /// Takes the next deferred txid, or opens the last one again if busy is set.
    fn resume(&mut self, take: bool, before: &Dg, id: &Dv, busy: &Kv) -> Kv {
        let (g, used) = (&mut *self.g, dv(&self.s[RESUMED]));
        let (take, m) = (g.bit(take), [g.fresh(before), wires(&[id])].concat());
        let (m, h) = g.hash(DEFER, &m);
        g.zero_if("busy", &take, &[self.s[BUSY].clone()]);
        g.zero_if("resume", &take, &xor(&m, &used));
        g.zero_if("resume", busy, &xor(&h, &used));
        let used = g.settle(&Either { bit: take.clone(), alt: h, plain: used });
        self.set(RESUMED, &used);
        self.flags.push(take.clone());
        take
    }
    fn pair(&mut self, w: &Small) {
        let (h, id) = self.txid(&w.txid);
        let take = self.resume(w.how == Use::Open, &w.before, &id, &Kv::default());
        let g = &mut *self.g;
        let (m, a) = (g.chunk(&w.head, &[], SHALLOW, &take, (&take, &h.memo)), g.fresh(&w.groups.concat()));
        let (a, root) = g.hash(CELLS, &a);
        let exact = self.small(2, w, &h, &m, &take, &[dv(&a), dv(&a[4..])]);
        self.g.zero_if("cells", &exact, &xor(&root, &h.groups));
    }
    fn wide(&mut self, w: &Wide) {
        let (h, id) = self.txid(&w.txid);
        let busy = self.s[BUSY].clone();
        let on = self.resume(w.take, &w.before, &id, &busy).xor(&busy);
        let g = &mut *self.g;
        let head = g.chunk(&w.chunks[0], &[], 13, &on, (&on, &h.memo));
        let format = number(&g.low(&head[0], 8));
        let (mut diff, mut date) = self.foreign(&h, &format);
        let g = &mut *self.g;
        // c - 1 in bits; its high bits count the steps and the bytes of types
        let (less, none) = (g.bits(h.c.v().saturating_sub(1), 10), g.is_zero(&h.c));
        let (c, some) = (g.successor(&less), g.not(&none));
        let some = g.mul(&on, &some);
        g.zero_if("groups", &some, &[number(&c).xor(&h.c)]);
        diff[0].acc(&none.scale(1 << 41));
        let ours = g.on_and_zero(&on, &diff);
        let claim = g.word(w.fat * w.take as u64);
        g.zero_if("claim", &busy, &[claim.clone()]);
        let claim = claim.xor(&self.s[CLAIM]);
        let (fat, step, seen) = (g.split(&claim, 11), g.split(&self.s[STEP], 7), self.s[SEEN].xor(&g.not(&busy)));
        // the length that makes the shape exact, and the places of the tags
        let (q, v) = (number(&less).v(), |b: &[Kv]| number(b).v());
        let types = g.raise(&g.k(4), &less[3..], |i| 1 << i);
        let p = g.raise(&types.scale(power(141)), &less, |i| 87 << i);
        let p = g.raise(&p, &fat, |i| 1679 << i);
        let len = g.logarithm(&p, 143 + q / 8 + 87 * q + 1679 * v(&fat), 21);
        let exact = g.on_and_zero(&ours, &[number(&len[5..]).xor(&h.len)]);
        let p = g.raise(&types, &step, |i| 128 << i);
        let at1 = g.logarithm(&p, 2 + q / 8 + 128 * v(&step), 15);
        let p = (0..3).fold(seen.clone(), |x, _| g.mul(&x, &x));
        let p = g.mul(&p, &types.scale(power(16)));
        let p = g.raise(&p, &less, |i| 16 << i);
        let at2 = g.logarithm(&p, 18 + q / 8 + 16 * q + 8 * w.seen, 15);
        // which of the eight places hold a group, and which groups are fat
        let (last, end, next) = (g.is_zero(&number(&step).xor(&number(&less[3..]))), g.unary(&less[..3]), g.successor(&step));
        let absent: Vec<Kv> = (0..8).map(|r| g.mul(&last, &end[..r].iter().fold(Kv::default(), |s, x| s.xor(x)))).collect();
        let present: Vec<Kv> = absent.iter().map(|a| g.not(a)).collect();
        let byte = g.window(&head, &next, 1);
        let fats: Vec<Kv> = (0..8).map(|r| g.mul(&present[r], &byte[r])).collect();
        let (seen, claimed, done) = (g.raise(&seen, &fats, |_| 1), g.raise(&g.k(1), &fat, |i| 1 << i), g.mul(&ours, &last));
        g.zero_if("claim", &done, &[seen.xor(&claimed)]);
        let going = ours.xor(&done);
        let kept = g.gate(&going, &[number(&next), seen, claim]);
        self.s[BUSY] = going;
        self.s[STEP..=CLAIM].clone_from_slice(&kept);
        // the tags
        let over = g.mul(&at2[6], &at2[7]);
        let mut tags = vec![];
        for (at, over, n, ch) in [(&at1, &at1[7], 16, &w.chunks[1..]), (&at2, &over, 8, &w.chunks[3..])] {
            let (both, next) = (g.mul(&exact, over), g.successor(&at[8..]));
            let a = g.chunk(&ch[0], &at[8..], 13, &exact, (&exact, &h.memo));
            let b = g.chunk(&ch[1], &next, 13, &both, (&both, &h.memo));
            tags.push(g.window(&[a, b].concat(), &at[..8], n));
        }
        // the groups' hashes, under a tree whose depth follows from c
        let leaves: Vec<Dv> = w.groups.iter().map(|a| a.map(|x| g.word(x))).collect();
        (0..8).for_each(|r| g.zero_if("cells", &absent[r], &leaves[r]));
        let (mut level, mut x): (Vec<Either>, _) = (leaves.iter().map(Either::just).collect(), vec![leaves[0].clone()]);
        for l in 1..4 {
            let node = |(i, p): (usize, &[Either])| Either {
                bit: absent[i << l].clone(),
                alt: Dv::default(),
                plain: g.node(CELLS, &p[0], &p[1]).2,
            };
            level = level.chunks(2).enumerate().map(node).collect();
            x.push(level[0].plain.clone());
        }
        x.extend(g.climb(CELLS, &x[3], &step, &w.path, 7).into_iter().skip(1));
        let mut above = vec![Kv::default()];
        for b in less.iter().rev() {
            let both = g.mul(b, &above[0]);
            above.insert(0, both.xor(b).xor(&above[0]));
        }
        let depth = xor(&[&[g.k(1)], &above[..]].concat(), &above);
        depth.iter().enumerate().for_each(|(l, e)| date[0].acc(&e.scale((l as u64) << 32)));
        let depth = g.gate(&exact, &depth);
        let terms: Vec<_> = depth.iter().zip(&x).map(|(e, x)| (e, &x[..])).chain([(&exact, &h.groups[..])]).collect();
        g.sum_is("cells", &terms, &Dv::default());
        // group r reads the d whose number is the count of fat groups before it
        let d: Vec<[Kv; 2]> = tags[1].chunks(64).map(|b| self.cut(2, b).0).map(|[a, _, c]| [a, c]).collect();
        let mut rank = vec![self.g.k(1)];
        for r in 0..8 {
            let (n, o) = (self.cut(0, &tags[0][128 * r..]), self.cut(1, &tags[0][128 * r + 64..]));
            let g = &mut *self.g;
            let mine = g.sum(&rank.iter().zip(&d).map(|(e, d)| (e, &d[..])).collect::<Vec<_>>());
            let on = g.mul(&exact, &present[r]);
            let moved = g.gate(&fats[r], &rank);
            rank = xor(&[xor(&rank, &moved), vec![Kv::default()]].concat(), &[vec![Kv::default()], moved].concat());
            let d = Tag([mine[0].clone(), Kv::default(), mine[1].clone()]);
            self.excerpt(&on, &fats[r], w.long[r], [&n, &o, &d], &leaves[r][0], &date);
        }
    }
    fn walk(&mut self, w: &Walk) {
        let (g, s) = (&mut *self.g, &mut self.s);
        let one = g.k(1);
        let [_, upper, member, zero, mints, tile]: [Kv; 6] = g.choice(6, w.act as usize, &one).try_into().ok().unwrap();
        let [block, top, below] = [1 << 3, 1 << 17, 0].map(|v| g.is_zero(&s[LEVEL].xor(&g.k(v))));
        let (first, inside, open) = (s[FIRST].xor(&block), top.xor(&below), upper.xor(&member));
        let (shut, end) = (g.mul(&top, &first), zero.xor(&mints).xor(&tile));
        g.zero_if("level", &upper, &[inside.clone()]);
        g.zero_if("level", &member.xor(&tile), &[g.not(&inside), shut.clone()]);
        g.zero_if("mints", &mints, &[g.not(&shut)]);
        g.zero_if("empty", &zero, &s[AT]);
        // one call opens the word, or adds it to the chain of tiles
        let (a, b, t) = (domain(NODE), domain(BLOCK), domain(TILES));
        let cv = std::array::from_fn(|i| g.k(t[i]).xor(&upper.scale(t[i] ^ a[i])).xor(&member.scale(t[i] ^ b[i])));
        let m = g.fresh(&w.children.concat());
        let (m, h) = g.hash_pair(&cv, &Kv::default(), &m);
        g.zero_if("open", &open, &xor(&h, &s[AT]));
        g.zero_if("take", &tile, &xor(&m, &[&s[TILES_USED], &s[AT]].concat()));
        let used = g.settle(&Either { bit: tile, alt: h, plain: dv(&s[TILES_USED]) });
        s[TILES_USED].clone_from_slice(&used);
        // the other pushes the right child or pops, with the level as the number of the output block
        let (moves, (below, word, level)) = (g.bit(w.top.is_some()), w.top.unwrap_or_default());
        let (push, pop, down) = (g.mul(&moves, &open), g.mul(&moves, &end), s[LEVEL].scale(2).xor(&top.scale(1 << 18)));
        let (level, e, cv) = (g.word(level), g.fresh(&[below, word].concat()), g.c.cd(&domain(STACK)));
        let (e, h) = g.hash_pair(&cv, &level, &e);
        g.zero_if("push", &push, &xor(&[&e[..], &[level.clone()]].concat(), &[&s[PILE], &m[4..], &[down.clone()]].concat()));
        g.zero_if("push", &push.xor(&open), &m[4..]);
        g.zero_if("pop", &pop, &xor(&h, &s[PILE]));
        g.zero_if("pop", &pop.xor(&end), &s[PILE]);
        let stay = open.xor(&end);
        let pile = g.sum(&[(&push, &xor(&h, &s[PILE])), (&pop, &xor(&e, &s[PILE]))]);
        let (old, left) = (s[AT.start..=FIRST].to_vec(), [&m[..4], &[down, first]].concat());
        let at = g.sum(&[(&stay, &old), (&open, &left), (&pop, &[&e[4..], &[level, Kv::default()]].concat())]);
        (0..4).for_each(|i| s[PILE.start + i].acc(&pile[i]));
        s[AT.start..=FIRST].clone_from_slice(&xor(&at, &old));
    }
}

/// Runs a section on the state s. Returns the next state.
pub fn section(g: &mut G, z: Sizes, mut s: Vec<Kv>, w: &Section) -> Vec<Kv> {
    let (open, x) = (g.bit(w.open.is_some()), w.open.unwrap_or_default());
    g.zero_if("begin", &open, &[s[LIVE].clone()]);
    for i in BRANCH.chain(U).chain([WIDTHS]).chain(CHI) {
        let a = g.word(x[i - TUPLE_WORDS.start]);
        g.zero_if("begin", &g.not(&open), &[a.clone()]);
        s[i].acc(&a);
        if U.contains(&i) {
            s[i - U.start + AT.start].acc(&a);
        }
    }
    [LIVE, THIN, FAT, PI.start, LEVEL].iter().for_each(|&i| s[i].acc(&open));
    let widths = g.split(&s[WIDTHS], 3 * SPREAD);
    let mut deferred = Either::just(&dv(&s[DEFERRED]));
    let mut r = Run { g, s, widths, cuts: Default::default(), flags: vec![] };
    (0..z.tiles).for_each(|i| r.tile(w.tiles.get(i).unwrap_or(&Tile::default()), &mut deferred));
    (0..z.pairs).for_each(|i| r.pair(w.pairs.get(i).unwrap_or(&Small::default())));
    (0..z.wides).for_each(|i| r.wide(w.wides.get(i).unwrap_or(&Wide::default())));
    (0..z.walks).for_each(|i| r.walk(w.walks.get(i).unwrap_or(&Walk::default())));
    (0..3).for_each(|k| r.flush(k));
    let Run { g, mut s, flags, .. } = r;
    let deferred = g.settle(&deferred);
    s[DEFERRED].clone_from_slice(&deferred);
    // phi takes in the flags, with the choices that say which group each belongs to
    let flags: Vec<Kv> = [g.k(z.tiles as u64)].into_iter().chain(flags.chunks(64).map(number)).collect();
    let phi = g.hash_of(FLAGS, &[&s[PHI], &flags]);
    s[PHI].clone_from_slice(&phi);
    let close = g.bit(w.close);
    g.zero_if("end", &close, &[g.not(&s[LIVE])]);
    g.zero_if("end: tiles", &close, &xor(&s[TILES_MADE], &s[TILES_USED]));
    g.zero_if("end: deferred", &close, &[&xor(&s[DEFERRED], &s[RESUMED])[..], &s[BUSY..=BUSY]].concat());
    g.zero_if("end: walk", &close, &s[PILE.start..AT.end]);
    let x = g.hash_of(TUPLE, &[&s[TUPLE_WORDS]]);
    let ell = Either { bit: close.clone(), alt: g.hash_of(CHAIN, &[&s[ELL], &x]), plain: dv(&s[ELL]) };
    let live = s[LIVE].xor(&close);
    let count = g.raise(&s[COUNT], &[close], |_| 1);
    [&g.settle(&ell)[..], &[live.clone()], &g.gate(&live, &s[LIVE + 1..WORDS]), &[count]].concat()
}
