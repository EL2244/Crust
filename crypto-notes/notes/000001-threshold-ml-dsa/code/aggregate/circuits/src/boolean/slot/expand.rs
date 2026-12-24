//! The block circuit of specs/unregistered-keys.md, section 4: one polynomial of ExpandA in 128 steps.
//! Five units give 840 bytes of SHAKE128 on rho and the polynomial's two index bytes.
//! The rows read them as 280 draws of three bytes with the top bit dropped, and flag each draw of q or more.
//! They count the refused draws in five bits and move each kept draw down by the count before it.
//! The moves run in five stages of 1, 2, 4, 8 and 16 places, and the output holds RejNTTPoly's coefficients.
use crate::boolean::circuit::*;
use crate::boolean::keccak;

/// The base-2 logarithm of a block's steps.
pub const TL: usize = 7;
/// The number of the block's word at lane `l` and step `t`.
pub const fn word(l: usize, t: usize) -> usize {
    (l << TL) + t
}
/// The first of the four words of rho, at lane 30, step 120.
pub const RHO: usize = word(30, 120);
/// The word `c + 256 r` that names the polynomial in row `r` and column `c` of the matrix.
pub const INDEX: usize = word(30, 124);
/// Word `OUT + h + 4 e` holds bit `e` of coefficients `64 h` to `64 h + 63`.
pub const OUT: usize = word(31, 0);
/// The bits of a coefficient, one output plane each.
pub const PLANES: usize = 23;
/// The output words, four for each plane.
pub const OUT_WORDS: usize = 4 * PLANES;
/// The Keccak units, each one permutation of SHAKE128.
pub const UNITS: usize = 5;
/// The most draws that may be refused before the 256th kept one.
pub const CAP: usize = 24;
/// The draws that the rows read.
pub const DRAWS: usize = 256 + CAP;
/// SHAKE128's rate in words.
const RATE: usize = 21;
/// The places that stage `b` reads, at entry `b`, and writes, at entry `b + 1`.
const PLACES: [usize; STAGES + 1] = [DRAWS, DRAWS, DRAWS, DRAWS, 256 + 16, 256];
/// The stages of moves, one for each bit of the count.
pub const STAGES: usize = 5;
const _: () = assert!(CAP == 16 + 8 && 3 * DRAWS == 8 * RATE * UNITS);

/// What the value `(a AND b) XOR r` of a step defines.
#[derive(Clone, Debug)]
pub enum Defines {
    /// For each `(word, mask, rot)`, the bits `mask` of the word, read rotated left by `rot`.
    Bits(Vec<(u32, u64, u8)>),
    /// The bits `mask` of a word of running sums.
    /// Bit `i` is the sum of the value's bits up to `i` and of the top bit of the word `before`.
    Sums {
        /// The word of sums.
        word: u32,
        /// The word whose top bit starts the sums, if any.
        before: Option<u32>,
        /// The bits that the row defines.
        mask: u64,
    },
    /// Nothing: the value must be zero.
    Nothing,
}
/// One AND word, in the form in which a prover computes it.
/// Step `i` is AND word `i mod 2` of generic row `i div 2`.
#[derive(Clone, Debug)]
pub struct Step {
    /// The first operand of the AND.
    pub a: WordExpr,
    /// The second operand of the AND.
    pub b: WordExpr,
    /// The bits, defined before the step, that the AND's output XORs in.
    pub r: WordExpr,
    /// What the step defines.
    pub defines: Defines,
}
/// The steps in an order in which each reads only words defined before it, and the work words they define.
#[derive(Clone, Debug)]
pub struct Block {
    /// The steps, in order.
    pub steps: Vec<Step>,
    /// The words that the steps define, apart from the output.
    pub work: Vec<usize>,
    /// Two bits a draw: one says its low 13 bits are zero, the other that bits 13 to 22 are one.
    pub conditions: Vec<usize>,
    /// Bit `a mod 64` of `counts[j][a / 64]` is bit `j` of the count of refused draws among draws 0 to `a`.
    pub counts: [Vec<usize>; STAGES],
    /// The words whose bits say which places take the draw `2^b` places up in stage `b`.
    pub moves: [Vec<usize>; STAGES],
    /// The word whose bit 0 says that the last count has bits 3 and 4 set.
    pub high: usize,
}

/// A bit of the block: 64 times its word plus its place.
type Bit = u32;
/// The bit at `place` of `word`.
fn bit(word: usize, place: usize) -> Bit {
    (64 * word + place) as Bit
}
/// An expression as a list of pairs of a place in the word and a bit read, and a constant.
#[derive(Default)]
struct Reads(Vec<(u8, Bit)>, u64);
impl Reads {
    /// Adds a read of bit `x` at `place`.
    fn add(&mut self, place: usize, x: Bit) {
        self.0.push((place as u8, x))
    }
    /// Flips the constant's bit at `place`.
    fn not(&mut self, place: usize) {
        self.1 ^= 1 << place
    }
    /// The reads grouped by word and rotation, as masks of the word's bits.
    fn rotations(&self) -> Vec<(u32, u64, u8)> {
        let mut by = std::collections::BTreeMap::<(u32, u8), u64>::new();
        for &(p, x) in &self.0 {
            *by.entry((x / 64, (p + 64 - (x % 64) as u8) % 64)).or_default() ^= 1 << (x % 64)
        }
        by.into_iter().filter(|x| x.1 != 0).map(|((w, r), m)| (w, m, r)).collect()
    }
    /// For each word read, rotations or spreads, whichever takes fewer terms; rotations on a tie.
    fn expr(&self) -> WordExpr {
        let mut spreads = std::collections::BTreeMap::<Bit, u64>::new();
        for &(p, x) in &self.0 {
            *spreads.entry(x).or_default() ^= 1 << p
        }
        spreads.retain(|_, m| *m != 0);
        let mut terms = vec![];
        for rots in self.rotations().chunk_by(|x, y| x.0 == y.0) {
            let word = rots[0].0;
            let of_word = || spreads.range(64 * word..64 * (word + 1));
            if of_word().count() < rots.len() {
                terms.extend(of_word().map(|(x, m)| Term::Spread { word, bit: (x % 64) as u8, mask: *m }))
            } else {
                terms.extend(rots.iter().map(|&(word, mask, rot)| Term::Rot { word, mask, rot }))
            }
        }
        WordExpr { terms, konst: self.1 }
    }
}
/// An AND word under construction: `a AND b = r XOR new`, where `new` reads the bits that the word defines.
#[derive(Default)]
struct And {
    a: Reads,
    b: Reads,
    r: Reads,
    new: Reads,
}
/// AND words by their number, filled bit by bit.
#[derive(Default)]
struct Group(Vec<And>);
impl Group {
    /// AND word `i`, made empty if it does not exist yet.
    fn at(&mut self, i: usize) -> &mut And {
        if self.0.len() <= i {
            self.0.resize_with(i + 1, And::default)
        }
        &mut self.0[i]
    }
}
/// The generic AND words and their steps, in order.
#[derive(Default)]
struct Rows {
    ands: Vec<[WordExpr; 3]>,
    steps: Vec<Step>,
}
impl Rows {
    /// Appends a group's AND words.
    /// `sums` names the words of running sums that they define, one each, if they define such words.
    fn push(&mut self, g: Group, sums: Option<&[usize]>) {
        for (i, x) in g.0.into_iter().enumerate() {
            let (a, b, r) = (x.a.expr(), x.b.expr(), x.r.expr());
            let c = Reads([&x.r.0[..], &x.new.0].concat(), x.r.1).expr();
            let defines = match sums {
                Some(w) => Defines::Sums {
                    word: w[i] as u32,
                    before: i.checked_sub(1).map(|i| w[i] as u32),
                    mask: x.b.0.iter().fold(0, |m, y| m | 1 << y.0),
                },
                None if x.new.0.is_empty() => Defines::Nothing,
                None => Defines::Bits(x.new.rotations()),
            };
            self.ands.push([a.clone(), b.clone(), c]);
            self.steps.push(Step { a, b, r, defines })
        }
    }
}
/// The word of the state that holds word `i` of the stream.
pub const fn stream_word(i: usize) -> usize {
    word(i % RATE, 24 * (i / RATE) + 23)
}
/// Bit `e` of draw `a`.
fn draw(a: usize, e: usize) -> Bit {
    let p = 24 * a + e;
    bit(stream_word(p / 64), p % 64)
}
/// Condition `k` of draw `a` in `words`: 0 for its low 13 bits zero, 1 for its bits 13 to 22 one.
fn condition(words: &[usize], a: usize, k: usize) -> Bit {
    bit(words[a / 32], 8 * (a % 8) + 4 * k + (a >> 3 & 3))
}
/// The place of `i mod 64` in a word whose low three bits of place are the high three bits of `i mod 64`.
fn turned(i: usize) -> usize {
    (i >> 3 & 7) + 8 * (i & 7)
}

/// Builds the block circuit and the steps that fill its words.
pub fn block() -> (Circuit, Block) {
    // Work words fill lanes 28 and 29, lane 30 below step 116, and steps 120 to 127 of lanes 0 to 24,
    // past the units.
    let mut free = (word(28, 0)..RHO - 4).chain((0..25).flat_map(|l| word(l, 24 * UNITS)..word(l + 1, 0)));
    let mut work = vec![];
    let mut take = |n: usize| -> Vec<usize> {
        let v: Vec<usize> = free.by_ref().take(n).collect();
        assert_eq!(v.len(), n);
        work.extend(&v);
        v
    };
    let groups = |size: usize| DRAWS.div_ceil(size);
    let (y1, u3, m0) = (take(3 * groups(8)), take(groups(16)), take(groups(64)));
    let (y2, u4, m1, y4_tail) = (take(6 * groups(16)), take(groups(32)), take(groups(64)), take(6));
    let (y4, y3_tail, high) = (take(OUT_WORDS), take(9), take(1)[0]);
    let moves = [m0, m1, take(groups(64)), take(groups(64)), take(4)];
    let (y3, u1, u2) = (take(96), take(groups(8)), take(groups(8)));
    let counts: [Vec<usize>; STAGES] = core::array::from_fn(|_| take(groups(64)));
    let mut rows = Rows::default();

    // A draw is refused if its bits 13 to 22 are all one and its bits 0 to 12 are not all zero.
    // Four levels of products leave the two conditions, one bit each.
    let (p1, p2) = (
        |a: usize, k: usize| bit(u1[a / 8], 8 * (a % 8) + k),
        |a: usize, k: usize| bit(u2[a / 8], 8 * (a % 8) + k),
    );
    let p3 = |a: usize, k: usize| bit(u3[a / 16], 8 * (a % 8) + 2 * k + (a >> 3 & 1));
    let p4 = |a: usize, k: usize| condition(&u4, a, k);
    let mut levels: [Group; 4] = Default::default();
    let product = |g: &mut Group, i: usize, new: Bit, (a, not_a): (Bit, bool), (b, not_b): (Bit, bool)| {
        let (x, p) = (g.at(i), new as usize % 64);
        x.a.add(p, a);
        x.b.add(p, b);
        x.new.add(p, new);
        if not_a {
            x.a.not(p)
        }
        if not_b {
            x.b.not(p)
        }
    };
    for a in 0..DRAWS {
        for k in 0..8 {
            let low = k < 5;
            let (x, y) = if low { (k, 8 + k) } else { (8 + k, 15 + k) };
            product(&mut levels[0], a / 8, p1(a, k), (draw(a, x), low), (draw(a, y), low));
            let (x, y) = match k {
                0..3 => (k, (draw(a, 5 + k), true)),
                3 => (3, (p1(a, 4), false)),
                // Three products of level 0 meet bits 16 to 19, so the last one serves twice.
                _ => ((k + 1).min(7), (draw(a, 12 + k), false)),
            };
            product(&mut levels[1], a / 8, p2(a, k), (p1(a, x), false), y);
        }
        for k in 0..4 {
            product(&mut levels[2], a / 16, p3(a, k), (p2(a, 2 * k), false), (p2(a, 2 * k + 1), false))
        }
        for k in 0..2 {
            product(&mut levels[3], a / 32, p4(a, k), (p3(a, 2 * k), false), (p3(a, 2 * k + 1), false))
        }
    }
    for g in levels {
        rows.push(g, None)
    }

    // The carry into bit j at draw a is the sum of that bit at a and at a - 1, so no word holds a carry.
    // The carry out of the top bit must be zero.
    let count = |j: usize, a: usize| bit(counts[j][a / 64], a % 64);
    for j in 0..=STAGES {
        let mut g = Group::default();
        for a in 0..DRAWS {
            let (x, p) = (g.at(a / 64), a % 64);
            if j == 0 {
                x.a.add(p, p4(a, 1));
                x.b.add(p, p4(a, 0));
            } else {
                if a > 0 {
                    x.a.add(p, count(j - 1, a - 1))
                }
                x.b.add(p, count(j - 1, a));
            }
            x.b.not(p);
            if j < STAGES {
                x.new.add(p, count(j, a));
                if a > 0 {
                    x.new.add(p, count(j, a - 1))
                }
            }
        }
        rows.push(g, counts.get(j).map(|x| &x[..]));
    }
    // The last count is at most 24: if its bits 3 and 4 are both set, its three low bits are zero.
    let (mut both, mut low) = (Group::default(), Group::default());
    product(&mut both, 0, bit(high, 0), (count(4, DRAWS - 1), false), (count(3, DRAWS - 1), false));
    for j in 0..3 {
        low.at(0).a.add(j, bit(high, 0));
        low.at(0).b.add(j, count(j, DRAWS - 1));
    }
    rows.push(both, None);
    rows.push(low, None);

    // Place i takes the draw at p = i + 2^b in stage b if p is occupied and bit b of the count at p is set.
    let takes = |b: usize, i: usize| bit(moves[b][i / 64], if b < 2 || b == 4 { i % 64 } else { turned(i) });
    for b in 0..STAGES {
        let mut g = Group::default();
        for i in 0..PLACES[b + 1].min(PLACES[b] - (1 << b)) {
            let (x, at, p) = (g.at(i / 64), i % 64, i + (1 << b));
            // Occupied at the start means kept. In stage 0 the count's bit read below is set, which leaves
            // one term.
            if b > 0 {
                x.a.not(at);
                x.a.add(at, count(0, p));
            }
            x.a.add(at, count(0, p - 1));
            for s in 0..b {
                if p + (1 << s) < PLACES[s] {
                    x.a.add(at, takes(s, p));
                }
                x.a.add(at, takes(s, p - (1 << s)));
            }
            x.b.add(at, count(b, p));
            x.new.add(at, takes(b, i));
        }
        rows.push(g, None)
    }

    // Bit e of place i before stage b, with the number of its word among that stage's words.
    let place = |b: usize, i: usize, e: usize| -> (usize, Bit) {
        let (byte, low) = (e / 8, 8 * (i % 8));
        match b {
            0 => ((24 * i + e) / 64, draw(i, e)),
            1 => (3 * (i / 8) + byte, bit(y1[3 * (i / 8) + byte], low + e % 8)),
            2 => {
                let n = 6 * (i / 16) + 2 * byte + (e & 1);
                (n, bit(y2[n], low + (e & 6) + (i >> 3 & 1)))
            }
            3 if i >= 256 => {
                (96 + 3 * (i / 8 - 32) + byte, bit(y3_tail[3 * (i / 8 - 32) + byte], low + e % 8))
            }
            3 => {
                let n = 8 * (4 * byte + (e & 3)) + i / 32;
                (n, bit(y3[n], low + (e & 4) + (i >> 3 & 3)))
            }
            4 if i >= 256 => (OUT_WORDS + e / 4, bit(y4_tail[e / 4], 16 * (e % 4) + i % 16)),
            4 => (i / 64 + 4 * e, bit(y4[i / 64 + 4 * e], i % 64)),
            _ => (0, bit(OUT + i / 64 + 4 * e, i % 64)),
        }
    };
    for b in 0..STAGES {
        let mut g = Group::default();
        for i in 0..PLACES[b + 1] {
            for e in 0..PLANES {
                let (n, own) = place(b, i, e);
                let (x, at) = (g.at(n), own as usize % 64);
                // A place with no place 2^b above it keeps its own bits.
                if i + (1 << b) < PLACES[b] {
                    x.a.add(at, takes(b, i));
                    x.b.add(at, own);
                    x.b.add(at, place(b, i + (1 << b), e).1);
                }
                x.r.add(at, own);
                x.new.add(at, place(b + 1, i, e).1);
            }
        }
        rows.push(g, None)
    }

    // Unit 0 absorbs rho, the two index bytes and SHAKE128's padding; each later unit permutes the state
    // before it.
    let units = (0..UNITS)
        .map(|u| Unit {
            t0: 24 * u,
            rc: keccak::RC.to_vec(),
            input: core::array::from_fn(|l| match (u, l) {
                (0, 0..4) => WordExpr::word(RHO + l),
                (0, 4) => WordExpr::word(INDEX).xor(&WordExpr::constant(0x1f << 16)),
                (0, 20) => WordExpr::constant(0x80 << 56),
                (0, _) => WordExpr::default(),
                _ => WordExpr::word(word(l, 24 * u - 1)),
            }),
        })
        .collect();
    // Two AND words make one generic row; an odd last one is paired with an empty AND.
    let mut ands = rows.ands.into_iter();
    let mut gen_rows = vec![];
    while let Some([a1, b1, c1]) = ands.next() {
        let [a2, b2, c2] = ands.next().unwrap_or_default();
        gen_rows.push(GenRow { a1, b1, c1, a2, b2, c2 });
    }
    let mut all: Vec<usize> = (0..25)
        .flat_map(|l| word(l, 0)..word(l, 24 * UNITS))
        .chain(work.iter().copied())
        .chain(RHO..=INDEX)
        .chain(OUT..OUT + OUT_WORDS)
        .collect();
    all.sort();
    let used = all.chunk_by(|x, y| x + 1 == *y).map(|r| (r[0], r[r.len() - 1] + 1)).collect();
    (
        Circuit { tl: TL, units, gen_rows, used },
        Block { steps: rows.steps, work, conditions: u4, counts, moves, high },
    )
}
