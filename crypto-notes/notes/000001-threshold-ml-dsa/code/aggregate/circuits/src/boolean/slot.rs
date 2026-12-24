//! The slot circuit of specs/aggregate-inner-proof.md, section 2: the hash part of ML-DSA-65 verification. It
//! is one Boolean circuit over a slot's words, and every slot of the slot oracle O1 satisfies it. Units 0 and
//! 1 compute mu, units 2 to 8 compute c~, and unit 9 starts SampleInBall's stream. Generic rows compute w1
//! from k', x and h of the plane block, run SampleInBall and decode c into pos and neg. The same builder
//! gives the signature circuit of specs/unregistered-keys.md, section 4. The order of the rows fixes the slot
//! table, so the builder must keep it.
use crate::boolean::circuit::*;
use crate::boolean::keccak::RC;
use ::mldsa::Set::MlDsa65;

/// The count of nonzero coefficients of the challenge c: FIPS 204's tau, 49 for ML-DSA-65.
pub const TAU: usize = MlDsa65.params().tau;
const _: () = assert!(TAU <= 64);
/// Words of the rate of SHAKE256, which a unit absorbs in one block.
const RATE: usize = 17;
/// Values of a w1 coefficient: 16 for ML-DSA-65, so w1Encode packs four bits a coefficient.
pub const BUCKETS: i32 = MlDsa65.params().cells as i32;
const _: () = assert!(BUCKETS == 16);
/// Words of w1Encode(w1), one word for each 16 coefficients.
pub const W1_LANES: usize = MlDsa65.w1_len() / 8;
/// Words of the commitment hash c~ (48 bytes), which SampleInBall absorbs whole.
pub const CT_LANES: usize = MlDsa65.params().hash / 8;
/// The offset of tr in the plane block: word 0 of block 63.
pub const TR_AT: usize = 1008;
/// Bit 0 of every byte.
pub const B0: u64 = 0x0101010101010101;
/// Bit 0 of every nibble.
pub const N0: u64 = 0x1111111111111111;
/// The first position that SampleInBall fills: 256 - TAU.
pub const I0: usize = 256 - TAU;
/// Words that hold the accepted bytes of SampleInBall's stream.
pub const JB: usize = TAU.div_ceil(8);
/// The byte of the first of the `JB` words at which the accepted bytes start.
pub const JO: usize = (8 - TAU % 8) % 8;
/// The count of 64-bit bins that `PLACE` uses for the comparisons of the shuffle.
pub const BINS: usize = place().1;

/// The word indices of the circuit, each vector listing the words of one kind.
#[derive(Clone, Debug)]
pub struct Layout {
    /// The log2 of the steps of a lane: word j is lane times 2^tl plus step t.
    pub tl: usize,
    /// The first word of the plane block.
    pub plane_base: usize,
    /// The words that hold tr.
    pub tr: Vec<usize>,
    /// The carry words of the rows that compute w1 from k', x and h.
    pub carry: Vec<usize>,
    /// The first result word of SampleInBall: word b holds bit b of each position for b below 8, word 8 the
    /// signs.
    pub ball_out: usize,
    /// The step of the last state of unit 0, the first block of mu.
    pub t_mu: usize,
    /// The step of the last state of unit 8, which holds c~.
    pub t_ct: usize,
    /// The step of the last state of unit 9, the first block of SampleInBall's stream.
    pub t_xof: usize,
    /// The sign word and the stream words of SampleInBall.
    pub xof: Vec<usize>,
    /// The counter words of SampleInBall's acceptance step.
    pub d: Vec<usize>,
    /// The carries of each stream byte plus the counter before it, which decide acceptance.
    cw: Vec<usize>,
    /// The thermometer tables of SampleInBall, at the addresses of `th_addr`.
    pub th: Vec<usize>,
    /// The switch words of the inverse butterfly that gathers the accepted bytes.
    sw: Vec<usize>,
    /// The accepted bytes: `JB` words, the first from byte `JO`.
    pub jb: Vec<usize>,
    /// The comparison words of the shuffle: eight words for each bin of `PLACE`.
    pub eq: Vec<usize>,
    /// Bit t is set where step t's position collides with an earlier one.
    pub col: usize,
    /// Bit t is the XOR of sign bits 0 to t.
    pub sp: usize,
    /// The selector word.
    pub sel: usize,
    /// The public position of the selector, which `public_lanes` lists after the message lanes.
    pub sel_pos: (usize, usize),
    /// Unit 1's input lanes that the selector chooses, before the message words enter.
    pub tsel: Vec<usize>,
    /// The words of mu that the selector multiplexes.
    pub xmu: Vec<usize>,
    /// The step of unit 1's last round.
    pub t_u: usize,
    /// The words and rows of the masks pos and neg of c and of the hint count.
    pub masks: MaskLayout,
    /// The J word of each group of 16 w1 coefficients, in the plane block.
    pub jw: Vec<usize>,
    /// The M word of each group of 16 w1 coefficients, in the plane block.
    pub mw: Vec<usize>,
    /// Set for the signature circuit of specs/unregistered-keys.md: no public lane, and the plane block holds
    /// mu.
    pub holds_mu: bool,
}

/// An expression under construction: a `WordExpr` with the rotations and masks that the builder needs.
#[derive(Clone, Default)]
struct X(WordExpr);
/// The expression of word `j`.
fn w(j: usize) -> X {
    X(WordExpr::word(j))
}
/// The constant `c`.
fn k(c: u64) -> X {
    X(WordExpr::constant(c))
}
/// The term that puts bit `bit` of word `j` on each bit of `mask`.
fn spread(j: usize, bit: usize, mask: u64) -> X {
    X(WordExpr { terms: vec![Term::Spread { word: j as u32, bit: bit as u8, mask }], konst: 0 })
}
/// The mask of the low `n` bits, all ones for `n` of 64 or more.
pub fn low(n: usize) -> u64 {
    if n >= 64 { !0 } else { (1u64 << n) - 1 }
}
impl core::ops::BitXor for X {
    type Output = Self;
    fn bitxor(self, o: Self) -> Self {
        Self(self.0.xor(&o.0))
    }
}
impl core::ops::BitXorAssign for X {
    fn bitxor_assign(&mut self, o: Self) {
        *self = core::mem::take(self) ^ o
    }
}
impl X {
    /// Keeps the bits of `m`, in the constant and in each term.
    fn mask(&self, m: u64) -> Self {
        Self(WordExpr {
            konst: self.0.konst & m,
            terms: self
                .0
                .terms
                .iter()
                .map(|t| match *t {
                    Term::Rot { word, mask, rot } => {
                        Term::Rot { word, mask: mask & m.rotate_right(rot as u32), rot }
                    }
                    Term::Spread { word, bit, mask } => Term::Spread { word, bit, mask: mask & m },
                })
                .collect(),
        })
        .norm()
    }
    /// Rotation to the left by `r`, which may be negative.
    fn rot(&self, r: i32) -> Self {
        let r = r.rem_euclid(64) as u32;
        Self(WordExpr {
            konst: self.0.konst.rotate_left(r),
            terms: self
                .0
                .terms
                .iter()
                .map(|t| match *t {
                    Term::Rot { word, mask, rot } => {
                        Term::Rot { word, mask, rot: ((rot as u32 + r) % 64) as u8 }
                    }
                    Term::Spread { word, bit, mask } => Term::Spread { word, bit, mask: mask.rotate_left(r) },
                })
                .collect(),
        })
    }
    /// Merges terms with the same source, drops empty ones, and makes single-bit moves `Spread` terms.
    fn norm(self) -> Self {
        let mut out: Vec<Term> = vec![];
        'next: for t in self.0.terms {
            let t = match t {
                Term::Rot { word, mask, rot } if mask.count_ones() == 1 => Term::Spread {
                    word,
                    bit: mask.trailing_zeros() as u8,
                    mask: mask.rotate_left(rot as u32),
                },
                t => t,
            };
            for o in out.iter_mut() {
                match (o, t) {
                    (Term::Rot { word, mask, rot }, Term::Rot { word: w2, mask: m2, rot: r2 })
                        if *word == w2 && *rot == r2 =>
                    {
                        *mask ^= m2;
                        continue 'next;
                    }
                    (Term::Spread { word, bit, mask }, Term::Spread { word: w2, bit: b2, mask: m2 })
                        if *word == w2 && *bit == b2 =>
                    {
                        *mask ^= m2;
                        continue 'next;
                    }
                    _ => {}
                }
            }
            out.push(t);
        }
        out.retain(|t| match t {
            Term::Rot { mask, .. } | Term::Spread { mask, .. } => *mask != 0,
        });
        Self(WordExpr { terms: out, konst: self.0.konst })
    }
}
/// AND rows under construction: (a, b, c, m), with a AND b = c on the bits of the mask m.
#[derive(Default)]
struct Ands(Vec<(X, X, X, u64)>);
impl Ands {
    /// Adds a AND b = c on the bits of `m`.
    fn push(&mut self, a: X, b: X, c: X, m: u64) {
        self.0.push((a.mask(m), b.mask(m), c.mask(m), m));
    }
    /// Places e = 0 on the low `n` bits into the free top bits of AND rows, or into new rows.
    /// A row takes such bits only if at least 15 of its top bits are free.
    fn linear(&mut self, e: X, n: usize) {
        let mut at = 0;
        while at < n {
            let slot = self.0.iter().position(|x| x.3.leading_zeros() >= 15).unwrap_or_else(|| {
                self.0.push(Default::default());
                self.0.len() - 1
            });
            let free = self.0[slot].3.leading_zeros() as usize;
            let len = free.min(n - at);
            let to = 64 - free;
            self.0[slot].2 ^= e.mask(low(len) << at).rot(to as i32 - at as i32);
            self.0[slot].3 |= low(len) << to;
            at += len;
        }
    }
}
/// The (bin, offset) of each shuffle step t from 1 to TAU - 1; entry 0 is unused. Step t takes t bits.
/// Steps t and 64 - t share a bin for t from 33 up; the other steps go first-fit, longest first.
pub const PLACE: [(usize, usize); TAU] = place().0;
/// Computes `PLACE` and the count of bins.
const fn place() -> ([(usize, usize); TAU], usize) {
    let mut p = [(0, 0); TAU];
    let mut t = 33;
    let mut bins = 0;
    while t < TAU {
        p[t] = (TAU - 1 - t, 0);
        p[64 - t] = (TAU - 1 - t, t);
        t += 1;
        bins += 1;
    }
    let first = bins;
    let mut fill = [0usize; 64];
    let mut i = 0;
    while i <= 64 - TAU {
        let t = if i == 0 { 32 } else { 65 - TAU - i };
        if t >= 1 && t < TAU {
            let mut b = first;
            while fill[b] + t > 64 {
                b += 1;
            }
            p[t] = (b, fill[b]);
            fill[b] += t;
            if b + 1 > bins {
                bins = b + 1;
            }
        }
        i += 1;
    }
    (p, bins)
}
/// The bit address of table c_lev of block `blk` at butterfly stage `l`, for a stream of 2^lw bytes.
/// Past the last table it returns the total size of the tables.
pub fn th_addr(lw: usize, l: usize, blk: usize, lev: usize) -> usize {
    let mut at = 0;
    for v in (2..lw).rev() {
        for s in v..lw {
            if v == lev && s == l {
                return at + (blk << v);
            }
            at += (1 << (lw - 1 - s)) << v;
        }
    }
    at
}
/// Words of the thermometer tables for the stream of 2^8 bytes.
pub const TH_WORDS: usize = 21;
/// The position of the lower byte of butterfly pair `s` at stage `l`, whose bytes lie 2^l apart.
pub fn lower_pos(l: usize, s: usize) -> usize {
    ((s >> l) << (l + 1)) | (s & ((1 << l) - 1))
}
/// The AND word and byte of the switch of byte position `pos` at stage `l`.
/// Below stage 3, stream words 2v and 2v + 1 share AND word v, the odd one in the upper bytes of each pair.
fn sw_slot(l: usize, pos: usize) -> (usize, usize) {
    let (wd, by) = (pos / 8, pos % 8);
    if l < 3 {
        (wd / 2, by + if wd & 1 == 1 { 1 << l } else { 0 })
    } else {
        let h = l - 3;
        (((wd >> (h + 1)) << h) | (wd & ((1 << h) - 1)), by)
    }
}

/// The slot circuit for the message `m_prime` under the options `masks`, with its layout.
pub fn slot_circuit_with(m_prime: &[u8], masks: &SlotOptions) -> (Circuit, Layout) {
    build(m_prime, masks, false)
}
/// The signature circuit of specs/unregistered-keys.md, section 4, whose plane block holds mu.
/// It places five units in each run of 128 steps.
pub fn wide_signature_circuit() -> (Circuit, Layout) {
    build(&[], &SlotOptions::with_mu(28 << 8), true)
}
impl Layout {
    /// The words of SampleInBall's result and of its working rows.
    pub fn ball_words(&self) -> Vec<usize> {
        (self.ball_out..self.ball_out + 9)
            .chain([&self.d, &self.cw, &self.th, &self.sw, &self.jb, &self.eq].into_iter().flatten().copied())
            .chain([self.col, self.sp])
            .collect()
    }
    /// The (unit, lane) inputs that hold the message words, then the selector, in the order of
    /// `select_words`. The list is empty when `holds_mu` is set.
    pub fn public_lanes(&self) -> Vec<(usize, usize)> {
        if self.holds_mu {
            return vec![];
        }
        (8..RATE * 2).map(|g| (g / RATE, g % RATE)).chain([self.sel_pos]).collect()
    }
    /// The word of `lane` at step `t`.
    pub fn state(&self, lane: usize, t: usize) -> usize {
        (lane << self.tl) + t
    }
}
mod build;
pub mod expand;
pub mod masks;
mod message;
pub mod plane_block;
use build::build;
pub use masks::MaskLayout;
pub use masks::SlotOptions;
pub use message::select_words;

use masks::build_masks;
