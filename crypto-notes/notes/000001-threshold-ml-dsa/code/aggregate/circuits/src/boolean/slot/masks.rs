//! The slot circuit's masks of the challenge and its hint count, as in specs/aggregate-inner-proof.md,
//! section 2. The masks `pos` and `neg` mark the coefficients of the challenge c that equal 1 and -1, in the
//! plane block. The hint count requires that the hint has at most `omega` ones. The submodule `challenge`
//! turns SampleInBall's output into the masks, and `hint_count` counts the hint bits. In the form of
//! specs/unregistered-keys.md, section 4, the plane block holds mu in the place of tr.
use super::*;

/// Where the masks `pos` and `neg` sit in the slot, each as one bit plane of a run of words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CTarget {
    /// The first word and the plane bit of `pos`.
    pub pos: (usize, usize),
    /// The first word and the plane bit of `neg`.
    pub neg: (usize, usize),
}
impl CTarget {
    /// Gives the word and the bit of coefficient `n` of the mask of sign `s`, where 0 is `pos` and any other
    /// value is `neg`.
    pub fn at(&self, s: usize, n: usize) -> (usize, usize) {
        let (b, p) = if s == 0 { self.pos } else { self.neg };
        (b + n / 16, 4 * (n % 16) + p)
    }
}
/// Where the hint bits sit, and the bound on how many of them may be set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintSrc {
    /// Pairs of a word and a mask: each set bit of the mask is one hint bit to count.
    pub words: Vec<(usize, u64)>,
    /// The largest number of hint bits that may be set.
    pub omega: u64,
}
/// The choices that fix the masks and the hint count of a slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlotOptions {
    /// Where the masks of the challenge sit.
    pub c: CTarget,
    /// Where the hint bits sit, and their bound.
    pub hint: HintSrc,
    /// Whether words 0 to 7 of block 63 of the plane block hold mu in the place of tr.
    pub holds_mu: bool,
}
impl SlotOptions {
    /// The slot of the inner proof, with the plane block at `plane_base` and tr in block 63. The masks are
    /// planes 2 and 3 of block `B_POSNEG`. The hint bits are the bits of the mask `4 * N0` in the words
    /// `m_word(g)`.
    pub fn with_tr(plane_base: usize) -> Self {
        Self {
            c: CTarget {
                pos: (plane_base + 16 * plane_block::B_POSNEG, 2),
                neg: (plane_base + 16 * plane_block::B_POSNEG, 3),
            },
            hint: HintSrc {
                words: (0..W1_LANES).map(|g| (plane_base + plane_block::m_word(g), 4 * N0)).collect(),
                omega: MlDsa65.params().omega as u64,
            },
            holds_mu: false,
        }
    }
    /// The slot of `with_tr`, but with mu in block 63 in the place of tr.
    pub fn with_mu(plane_base: usize) -> Self {
        Self { holds_mu: true, ..Self::with_tr(plane_base) }
    }
}

/// A field of a word that one AND entry defines: `a & b` equals the field's view XOR `r` on the lanes
/// `field.rotate_right(rot)`. An entry that several fields share holds them rotated onto disjoint lanes.
#[derive(Clone, Debug)]
pub struct Def {
    /// The defined word.
    pub word: usize,
    /// The bits of the word that the entry defines.
    pub field: u64,
    /// The right rotation from the field to its view: the first bit of a pooled field, else 0.
    pub rot: u32,
    /// The first factor, masked to the lanes of the field.
    pub a: WordExpr,
    /// The second factor, masked to the lanes of the field.
    pub b: WordExpr,
    /// The term added to the view, masked to the lanes of the field.
    pub r: WordExpr,
    /// The index of the AND entry that holds this definition.
    pub entry: usize,
}
/// The definitions and constraints that the masks and the hint count add to a slot.
#[derive(Clone, Debug)]
pub struct MaskLayout {
    /// The definitions, in the order of evaluation.
    pub defs: Vec<Def>,
    /// The target words of `pos` and `neg` as the decoding defines them.
    /// The prover writes these words with the plane block, not from these definitions.
    pub sums: Vec<Def>,
}

/// The state of a build: the AND table, the source of free words and the layout so far.
struct Cx<'a> {
    ands: &'a mut Ands,
    take: &'a mut dyn FnMut(usize) -> Vec<usize>,
    out: MaskLayout,
    /// A partly used word for small fields: the word and its next free bit.
    pool: Option<(usize, usize)>,
    /// The AND entry being packed for the fields of one pooled word. It holds the word, the three
    /// expressions, the lanes used so far and the definitions that point at the entry.
    pend: Option<(usize, X, X, X, u64, Vec<usize>)>,
}
impl Cx<'_> {
    /// Takes one free word.
    fn word(&mut self) -> usize {
        (self.take)(1)[0]
    }
    /// Takes `n` bits of a pooled word and returns the word, the field and its rotation.
    fn bits(&mut self, n: usize) -> (usize, u64, u32) {
        assert!((1..=64).contains(&n));
        let (j, at) = match self.pool {
            Some((j, at)) if at + n <= 64 => (j, at),
            _ => (self.word(), 0),
        };
        self.pool = Some((j, at + n));
        (j, low(n) << at, at as u32)
    }
    /// The field of word `j`, rotated right by `rot`. A pooled field then starts at bit 0.
    fn view(j: usize, field: u64, rot: u32) -> X {
        w(j).mask(field).rot(-(rot as i32))
    }
    /// Defines a field by its own AND entry, `a & b` equal to the view XOR `r`, and returns the view.
    fn def(&mut self, (j, field, rot): (usize, u64, u32), a: X, b: X, r: X) -> X {
        let m = field.rotate_right(rot);
        let entry = self.ands.0.len();
        self.ands.push(a.clone(), b.clone(), Self::view(j, field, rot) ^ r.clone(), m);
        self.out.defs.push(Def {
            word: j,
            field,
            rot,
            a: a.mask(m).0,
            b: b.mask(m).0,
            r: r.mask(m).0,
            entry,
        });
        Self::view(j, field, rot)
    }
    /// Takes a whole free word with the field `m` at rotation 0.
    fn full(&mut self, m: u64) -> (usize, u64, u32) {
        (self.word(), m, 0)
    }
    /// Defines a pooled field as `def` does, but all fields of one word share one AND entry.
    /// Each field's constraint sits on the field's own bits, so the fields must not overlap.
    fn def_p(&mut self, (j, field, rot): (usize, u64, u32), a: X, b: X, r: X) -> X {
        let m = field.rotate_right(rot);
        if self.pend.as_ref().is_some_and(|p| p.0 != j) {
            self.flush();
        }
        let p = self.pend.get_or_insert_with(|| (j, k(0), k(0), k(0), 0, vec![]));
        assert!(p.4 & field == 0, "fields of a packed entry overlap");
        p.1 ^= a.mask(m).rot(rot as i32);
        p.2 ^= b.mask(m).rot(rot as i32);
        p.3 ^= w(j).mask(field) ^ r.mask(m).rot(rot as i32);
        p.4 |= field;
        p.5.push(self.out.defs.len());
        self.out.defs.push(Def {
            word: j,
            field,
            rot,
            a: a.mask(m).0,
            b: b.mask(m).0,
            r: r.mask(m).0,
            entry: usize::MAX,
        });
        Self::view(j, field, rot)
    }
    /// Pushes the packed AND entry of the pending word and points its definitions at it.
    fn flush(&mut self) {
        if let Some((_, a, b, c, m, ds)) = self.pend.take() {
            let e = self.ands.0.len();
            self.ands.push(a, b, c, m);
            for d in ds {
                self.out.defs[d].entry = e;
            }
        }
    }
}

/// Appends the constraints of the masks and the hint count to `ands` and returns their layout.
/// `ball_out` is the first word of SampleInBall's output, and `take` hands out free words.
pub(super) fn build_masks(
    o: &SlotOptions,
    ball_out: usize,
    ands: &mut Ands,
    take: &mut dyn FnMut(usize) -> Vec<usize>,
) -> MaskLayout {
    let mut cx = Cx { ands, take, out: MaskLayout { defs: vec![], sums: vec![] }, pool: None, pend: None };
    decode(&mut cx, o.c, ball_out);
    // The hint count starts its fields on a fresh word.
    cx.pool = None;
    count(&mut cx, &o.hint);
    // This shows that each definition names an entry. That the rows fix the masks is tested in boolean::meaning.
    assert!(
        cx.pend.is_none() && cx.out.defs.iter().chain(&cx.out.sums).all(|d| d.entry != usize::MAX),
        "a definition without its constraint"
    );
    cx.out
}

mod challenge;
mod hint_count;
use challenge::decode;
use hint_count::count;
