//! Data types of the slot circuit, the words of all slots, and constants of the Boolean half.
//! A circuit is units of Keccak rounds and generic rows of AND constraints over word expressions,
//! as in specs/aggregate-inner-proof.md, section 2.
//! Word `t + 2^tl lane` of a slot sits at lane `lane` and step `t`, and a slot has 32 lanes.
//! `GAMMA`, `DELTA`, `ALPHA` and `lagrange_s` give constants of section 8 of that file.
use crate::boolean::field::*;
use crate::boolean::simd::Buf;

/// One term of a word expression. It reads a word of the same slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    /// The word `rotl(z_word AND mask, rot)`.
    Rot {
        /// The word that the term reads.
        word: u32,
        /// The bits that it keeps.
        mask: u64,
        /// The rotation to the left.
        rot: u8,
    },
    /// The word `mask` if bit `bit` of word `word` is set, else zero.
    Spread {
        /// The word that the term reads.
        word: u32,
        /// The bit that it tests.
        bit: u8,
        /// The value of the term if the bit is set.
        mask: u64,
    },
}
/// A constant XOR a list of terms: an affine map over GF(2) from a slot's words to one word.
#[derive(Clone, Debug, Default)]
pub struct WordExpr {
    /// The terms, XORed together.
    pub terms: Vec<Term>,
    /// The constant.
    pub konst: u64,
}
impl WordExpr {
    /// The expression that is word `j` itself.
    pub fn word(j: usize) -> Self {
        Self { terms: vec![Term::Rot { word: j as u32, mask: !0, rot: 0 }], konst: 0 }
    }
    /// The expression that is the constant `k`.
    pub fn constant(k: u64) -> Self {
        Self { terms: vec![], konst: k }
    }
    /// The XOR of this expression and `o`.
    pub fn xor(mut self, o: &Self) -> Self {
        self.terms.extend_from_slice(&o.terms);
        self.konst ^= o.konst;
        self
    }
}
/// A run of Keccak rounds from input expressions.
/// The state after round `r` of the run is lanes 0 to 24 at step `t0 + r`.
#[derive(Clone, Debug)]
pub struct Unit {
    /// The step that holds the state after the first round.
    pub t0: usize,
    /// The round constants, one for each round.
    pub rc: Vec<u64>,
    /// The 25 input expressions, one for each lane.
    pub input: [WordExpr; 25],
}
/// A generic row: the two constraints `a1 AND b1 = c1` and `a2 AND b2 = c2`.
#[derive(Clone, Debug, Default)]
pub struct GenRow {
    /// The left input of the first AND.
    pub a1: WordExpr,
    /// The right input of the first AND.
    pub b1: WordExpr,
    /// The output of the first AND.
    pub c1: WordExpr,
    /// The left input of the second AND.
    pub a2: WordExpr,
    /// The right input of the second AND.
    pub b2: WordExpr,
    /// The output of the second AND.
    pub c2: WordExpr,
}
/// The slot circuit: its units, its generic rows and its committed words.
#[derive(Clone, Debug)]
pub struct Circuit {
    /// Log2 of the steps in a lane.
    pub tl: usize,
    /// The Keccak units.
    pub units: Vec<Unit>,
    /// The generic rows.
    pub gen_rows: Vec<GenRow>,
    /// The committed words, as half-open ranges of word indices.
    pub used: Vec<(usize, usize)>,
}
impl Circuit {
    /// The expression at position `p = (n, l)`. It is input lane `l` of unit `n` when `n` is below the unit
    /// count. Otherwise it is expression `l` of generic row `n` less the unit count, in the order
    /// `a1, b1, c1, a2, b2, c2`.
    pub fn public_expr(&self, p: (usize, usize)) -> &WordExpr {
        let u = self.units.len();
        if p.0 < u {
            &self.units[p.0].input[p.1]
        } else {
            let g = &self.gen_rows[p.0 - u];
            [&g.a1, &g.b1, &g.c1, &g.a2, &g.b2, &g.c2][p.1]
        }
    }
    /// The expression at position `p`, as in `public_expr`, for writing.
    pub fn public_expr_mut(&mut self, p: (usize, usize)) -> &mut WordExpr {
        let u = self.units.len();
        if p.0 < u {
            &mut self.units[p.0].input[p.1]
        } else {
            let g = &mut self.gen_rows[p.0 - u];
            [&mut g.a1, &mut g.b1, &mut g.c1, &mut g.a2, &mut g.b2, &mut g.c2].into_iter().nth(p.1).unwrap()
        }
    }
    /// Returns true if `p` names a unit's input lane or a generic row's expression.
    pub fn is_position(&self, p: (usize, usize)) -> bool {
        let u = self.units.len();
        if p.0 < u { p.1 < 25 } else { p.0 - u < self.gen_rows.len() && p.1 < 6 }
    }
    /// The index of the word at lane `lane` and step `t`.
    pub fn word(&self, lane: usize, t: usize) -> usize {
        (lane << self.tl) + t
    }
    /// Log2 of the words in a slot, for 32 lanes.
    pub fn log_words(&self) -> usize {
        self.tl + 5
    }
}
/// Public words that differ by slot, as one column for each public position.
#[derive(Default)]
pub struct BySlot {
    /// The public positions, as `Circuit::public_expr` reads them.
    at: Vec<(usize, usize)>,
    /// One column of `2^n` words for each position, in the order of `at`.
    columns: Vec<Vec<u64>>,
}
impl BySlot {
    /// Builds the columns from an array of `W` words for each of the first slots, in the order of `at`.
    /// Later slots get zeros.
    pub fn new<const W: usize>(n: usize, at: &[(usize, usize)], slots: &[[u64; W]]) -> Self {
        assert!(at.len() == W && slots.len() <= 1 << n);
        let column = |q: usize| (0..1 << n).map(|i| slots.get(i).map_or(0, |x| x[q])).collect();
        Self { at: at.to_vec(), columns: (0..W).map(column).collect() }
    }
    /// The words at public position `p`, if they differ by slot.
    #[inline(always)]
    pub fn column(&self, p: (usize, usize)) -> Option<&[u64]> {
        self.at.iter().position(|x| *x == p).map(|q| &self.columns[q][..])
    }
    /// The public positions.
    pub fn positions(&self) -> &[(usize, usize)] {
        &self.at
    }
    /// All columns, in the order of the positions.
    pub fn columns(&self) -> Vec<&[u64]> {
        self.columns.iter().map(|x| &x[..]).collect()
    }
}
/// The words of all `2^n` slots, which the slot oracle `O1` commits.
pub struct Witness {
    /// Log2 of the slot count. It is at least 6.
    pub n: usize,
    /// Log2 of the words in a slot.
    pub log_words: usize,
    /// The words: word `j` of slot `i` sits at index `j 2^n + i`.
    pub data: Buf<u64>,
    /// The circuit's constants apply only to slots below this index, which is `s`.
    /// The value `1 << n` makes all slots active.
    pub active: usize,
    /// The public words that differ by slot. It is empty if all slots share the circuit's constants.
    pub by_slot: BySlot,
}
impl Witness {
    /// An all-zero witness of `2^n` slots of `2^log_words` words, with all slots active.
    pub fn new(n: usize, log_words: usize) -> Self {
        assert!(n >= 6);
        Self {
            n,
            log_words,
            data: Buf::zeroed(1 << (n + log_words)),
            active: 1 << n,
            by_slot: BySlot::default(),
        }
    }
    /// Finds the run of slots at the end that equal the last slot in every word of `ranges`.
    /// It returns `(tail, zero)` and reads only the words in `ranges`.
    /// `tail` is the run's first slot, rounded up to a multiple of 64.
    /// If `active` is below `2^n`, the run's start is first raised to `active`.
    /// It is `2^n` if the run is too short to use.
    /// `zero` is `active` if those words are zero from `active` on, else `2^n`.
    pub fn tail_of(&self, ranges: &[(usize, usize)]) -> (usize, usize) {
        use rayon::prelude::*;
        let (n, last) = (self.n, (1usize << self.n) - 1);
        let js: Vec<usize> = ranges.iter().flat_map(|r| r.0..r.1).collect();
        let (start, nz) = js
            .par_iter()
            .map(|&j| {
                let col = &self.data[j << n..(j + 1) << n];
                let v = col[last];
                let mut i = last;
                while i > 0 && col[i - 1] == v {
                    i -= 1;
                }
                (i, v != 0)
            })
            .reduce(|| (0, false), |a, b| (a.0.max(b.0), a.1 || b.1));
        // Slots below active carry constants, so the run cannot start below active.
        let zero = if self.active < 1 << n && start <= self.active && !nz { self.active } else { 1 << n };
        let start = if self.active < 1 << n { start.max(self.active) } else { start };
        let t = start.next_multiple_of(64);
        // A run of only 64 slots counts only from active on, where an honest prover leaves the slots zero.
        let tail = if t + 128 <= 1 << n || (t + 64 <= 1 << n && self.active <= t) { t } else { 1 << n };
        (tail, zero)
    }
    /// The slots that a filler visits: `active` rounded up to a multiple of 64, at most `2^n`.
    pub fn span(&self) -> usize {
        self.active.next_multiple_of(64).min(1 << self.n)
    }
    /// Word `j` of slot `i`.
    #[inline(always)]
    pub fn get(&self, j: usize, i: usize) -> u64 {
        self.data[(j << self.n) + i]
    }
    /// Word `j` of every slot, in slot order.
    pub fn col(&self, j: usize) -> &[u64] {
        &self.data[j << self.n..(j + 1) << self.n]
    }
}
/// The bytes `x^k` for `x` the byte 2. The map `f8` takes them to the weights `g_k`
/// of specs/aggregate-inner-proof.md, section 8.
pub const GAMMA: [u8; 5] = [1, 2, 4, 8, 16];
/// The bytes whose images under `f8` are the weights `d_k = f8(x^5 / (x^k x^((k+2) mod 5)))` of section 8.
pub const DELTA: [u8; 5] = {
    let root = f8_sqrt(f8_pow(2, 10));
    let mut d = [0u8; 5];
    let mut k = 0;
    while k < 5 {
        d[k] = f8_mul(root, f8_inv(f8_mul(GAMMA[k], GAMMA[(k + 2) % 5])));
        k += 1;
    }
    d
};
/// The byte `x`, whose image `ax = f8(x)` weighs the second product of a generic row.
pub const ALPHA: u8 = 2;
/// The weights `lag` of section 8 at `rho`: the Lagrange weight of each point `f8(s)` among all 64 points.
pub fn lagrange_s(rho: E) -> [E; 64] {
    // The points form a subspace, so each denominator is the product of its non-zero elements.
    const DEN: u8 = {
        let (mut a, mut k) = (1u8, 1u8);
        while k < 64 {
            a = f8_mul(a, k);
            k += 1;
        }
        f8_inv(a)
    };
    let d: [E; 64] = crate::boolean::arr::from_fn(|s| rho + E::from_f8(s as u8));
    let mut o = [E::from_f8(DEN); 64];
    for s in 1..64 {
        o[s] = o[s - 1] * d[s - 1];
    }
    let mut suf = E::ONE;
    for s in (0..64).rev() {
        o[s] *= suf;
        suf *= d[s];
    }
    o
}
