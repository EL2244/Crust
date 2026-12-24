//! A public program on shared values, and a dealer's share of each value. It follows the computation before
//! the commit point in section 3 of specs/moulin-majority.md. The coordinator and a party that is not a dealer run
//! the program too, with no shares, to follow what is revealed.
//!
//! Each step makes a vector of new values: a sum of terms (one value), a lane-by-lane sum of vectors with
//! public factors, or a public linear map. A factor may read values that a round has not yet revealed. Such a
//! step waits, and its shares are formed when that round is received. Reveal opens a relation, a sum of
//! products of values plus a value, and the program logs all relations for the check.
use core::ops::{Neg, Range};

use crate::field::{Fp, Kp, P, weigh};
use crate::secret::Secret;
use crate::{End, Test, check};

/// A value of the program. The first wires are the dealt values, working and then output, and then comes the
/// constant 1.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Wire(pub u32);

impl zeroize::DefaultIsZeroes for Wire {}

/// A wire times a public factor.
#[derive(Clone, Copy)]
#[repr(C, packed(4))]
pub struct Term(pub Wire, pub Fp);

impl core::ops::Mul<Fp> for Wire {
    type Output = Term;
    fn mul(self, factor: Fp) -> Term {
        Term(self, factor)
    }
}

impl Neg for Wire {
    type Output = Term;
    fn neg(self) -> Term {
        Term(self, -Fp::ONE)
    }
}

impl From<Wire> for Term {
    fn from(wire: Wire) -> Self {
        Self(wire, Fp::ONE)
    }
}

/// A vector of wires. Wire i is `at + i * step`, or, if `listed` is nonzero, the i-th wire of a list that the
/// program keeps from `at` on, where `listed - 1` identifies the list. A step of 0 repeats one wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wires {
    at: u32,
    len: u32,
    step: u32,
    listed: u32,
}

impl Wires {
    /// The wires from `first` on, in a row.
    pub const fn run(first: Wire, len: usize) -> Self {
        Self { at: first.0, len: len as u32, step: 1, listed: 0 }
    }

    /// The dealt values at these places.
    pub const fn dealt(places: Range<usize>) -> Self {
        Self { at: places.start as u32, len: (places.end - places.start) as u32, step: 1, listed: 0 }
    }

    /// One wire, repeated.
    pub const fn repeat(wire: Wire, len: usize) -> Self {
        Self { at: wire.0, len: len as u32, step: 0, listed: 0 }
    }

    pub const fn len(&self) -> usize {
        self.len as usize
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The wires of this vector at the places in `range`.
    pub fn slice(&self, range: Range<usize>) -> Self {
        assert!(range.start <= range.end && range.end <= self.len(), "a slice lies in its vector");
        let at = if self.listed != 0 {
            self.at + range.start as u32
        } else {
            self.at + self.step * range.start as u32
        };
        Self { at, len: (range.end - range.start) as u32, ..*self }
    }

    /// The number of wire i, given the lists of the program that made the vector.
    #[inline]
    fn wire(&self, lists: &[Wire], i: usize) -> usize {
        if self.listed == 0 {
            (self.at + self.step * i as u32) as usize
        } else {
            lists[self.at as usize + i].0 as usize
        }
    }

    /// The first wire of a run.
    pub fn at_wire(&self) -> Wire {
        assert!(self.listed == 0 && self.len > 0, "a run has a first wire");
        Wire(self.at)
    }

    /// Every `step`-th wire from the first.
    pub fn every(&self, step: usize) -> Self {
        assert!(self.listed == 0, "a list is stepped by gathering it");
        Self { len: self.len.div_ceil(step as u32), step: self.step * step as u32, ..*self }
    }
}

/// A public factor for each lane: `scale`, times one vector of numbers from place `first` on unless `first`
/// is `NONE`. The vector lies among the revealed values, or, if the high bit of `first` is set, among the
/// numbers that the program keeps.
#[derive(Clone, Copy)]
#[repr(C, packed(4))]
pub struct By {
    scale: Fp,
    first: u32,
}

const NONE: u32 = u32::MAX;
const KEPT: u32 = 1 << 31;

impl By {
    /// The same number in each lane.
    pub const fn number(scale: Fp) -> Self {
        Self { scale, first: NONE }
    }

    pub const ONE: Self = Self::number(Fp::ONE);

    /// The revealed values from this place on, one per lane.
    pub const fn revealed_at(first: usize) -> Self {
        Self { scale: Fp::ONE, first: first as u32 }
    }

    /// `scale` times these numbers of the program's store, one per lane.
    pub const fn kept(scale: Fp, kept: Kept) -> Self {
        Self { scale, first: KEPT | kept.0 }
    }

    /// The factor of lane i.
    #[inline]
    fn lane(&self, kept: &[Fp], revealed: &[Fp], i: usize) -> Fp {
        if self.first == NONE {
            self.scale
        } else if self.first >= KEPT {
            self.scale * kept[(self.first - KEPT) as usize + i]
        } else {
            self.scale * revealed[self.first as usize + i]
        }
    }

    /// The last revealed value that the factor reads in a vector of this length, if any.
    fn reads_revealed(&self, len: usize) -> Option<usize> {
        if self.first & KEPT == 0 && len > 0 { Some(self.first as usize + len - 1) } else { None }
    }
}

/// Numbers that the program keeps for factors, from this place of its store on.
#[derive(Clone, Copy, Debug)]
pub struct Kept(u32);

/// The public linear maps of a program: the NTT of each polynomial, its inverse, the Hadamard mixing of a
/// nonce block, and the one-hot map of a mask candidate's top bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mapping {
    Slots,
    Coefficients,
    Mixer,
    OneHot,
}

impl Mapping {
    pub fn apply(self, x: &mut [Fp]) {
        match self {
            Mapping::Slots => crate::ntt::forward_each(x),
            Mapping::Coefficients => crate::ntt::inverse_each(x),
            Mapping::Mixer => crate::hadamard::on_blocks(x),
            Mapping::OneHot => crate::circuit::hot::one_hot(x),
        }
    }
}

/// What a node does. It is kept as a plain number, so that a node has no unused byte.
const TERMS: usize = 0;
const LANES: usize = 1;
const MAP: usize = 2;

/// A node's outputs are the `len` wires from `out` on. Its inputs are the `count` terms, input pairs or the
/// one input of a map from `first` on, and `map` is the place of its map. These places keep the width of the
/// lengths they come from, since nothing bounds those lengths by four bytes.
#[derive(Clone, Copy)]
struct Node {
    out: u32,
    len: u32,
    kind: usize,
    first: usize,
    count: usize,
    map: usize,
}

/// Relations of one form. Relation k is the sum of the `per` products of x and y at the places from `per * k`
/// on, plus wire k of v, or minus it if `less` is 1. An empty v adds nothing.
#[derive(Clone, Copy)]
struct Claims {
    x: Wires,
    y: Wires,
    v: Wires,
    len: u32,
    per: u32,
    less: u32,
}

/// The two kinds of dealt values: working values, of which only the dealers hold shares, and output values,
/// of which all parties of S hold shares. In a packed batch all of S hold the first, and W alone the second.
#[derive(Clone, Copy)]
pub enum Dealt {
    Plain,
    Kept,
}

/// Relations that Reveal less one fresh mask each: the places of the masks among the dealt values of their
/// kind, the places of the revealed values, and each mask plus its revealed value, which waits for the round.
pub struct Masked {
    pub masks: Range<usize>,
    pub revealed: Range<usize>,
    pub values: Wires,
}

pub struct Program {
    /// A dealer's share of each wire. Other parties hold none.
    points: Secret<Vec<Fp>>,
    /// 1 at a party that holds no shares.
    follows: usize,
    /// The count of forms of relations whose round has been received.
    received: usize,
    /// The counts of signs, whose sources come first, of working and output values, of those taken, and of
    /// all wires.
    signs: usize,
    dealt: [usize; 2],
    taken: [usize; 2],
    wires: usize,
    /// The nodes that wait for the next round, with what they read, and the least wire among their outputs.
    nodes: Vec<Node>,
    terms: Vec<Term>,
    inputs: Vec<(Wires, By)>,
    maps: Vec<Mapping>,
    floor: usize,
    lists: Vec<Wire>,
    /// The least and the greatest wire of each list, so that a list that lies below all waiting wires is seen
    /// at once.
    bounds: Vec<[u32; 2]>,
    kept: Vec<Fp>,
    /// All relations in the order of Reveal, their count, the count of their products, and the revealed
    /// values received so far.
    claims: Vec<Claims>,
    count: usize,
    products: usize,
    values: Vec<Fp>,
    /// One bit for each dealt value, set once it has served as a mask.
    used: Vec<u64>,
}

impl Program {
    /// A dealer's program on its shares of the dealt values. The vector should have room for the values that
    /// the run makes, since growth holds two copies of all shares.
    pub fn new(mut points: Secret<Vec<Fp>>, signs: usize, dealt: [usize; 2], reveals: usize) -> Self {
        let mut program = Self::public(signs, dealt, reveals);
        assert_eq!(points.len(), dealt[0] + dealt[1], "a dealer holds a share of each dealt value");
        points.push(Fp::ONE);
        (program.points, program.follows) = (points, 0);
        program
    }

    /// The program of a party that holds no shares and follows what is revealed, on this many working and
    /// output values and with room for this many revealed ones. The first working values are the sources of
    /// signs, whose squares the first round reveals.
    pub fn public(signs: usize, dealt: [usize; 2], reveals: usize) -> Self {
        let mut program = Self {
            points: Secret::default(),
            follows: 1,
            received: 0,
            signs,
            dealt,
            taken: [0; 2],
            wires: dealt[0] + dealt[1] + 1,
            nodes: Vec::new(),
            terms: Vec::new(),
            inputs: Vec::new(),
            maps: Vec::new(),
            floor: usize::MAX,
            lists: Vec::new(),
            bounds: Vec::new(),
            kept: Vec::new(),
            claims: Vec::new(),
            count: 0,
            products: 0,
            values: Vec::with_capacity(reveals),
            used: vec![0; (dealt[0] + dealt[1]).div_ceil(64)],
        };
        let a = program.take(Dealt::Plain, signs);
        program.claim(Claims { x: a, y: a, v: Wires::dealt(0..0), len: signs as u32, per: 1, less: 0 });
        program
    }

    /// Applies Test::SquareOrBit to the squares once received: each must be a nonzero square. A dealer keeps
    /// 1/s for each, with s the root below P/2.
    pub fn test_squares(&mut self) -> Result<(), End> {
        assert!(self.kept.is_empty(), "the roots are the first numbers that the program keeps");
        let roots = Fp::inverse_roots(&self.values[..self.signs]);
        let mut none = false;
        for i in 0..roots.len() {
            none = none || roots[i] == Fp::ZERO;
        }
        check(Test::SquareOrBit, !none)?;
        if self.follows == 0 {
            self.kept = roots;
        }
        Ok(())
    }

    /// The kept inverse roots 1/s of these sources, which lie in a row among the signs.
    pub fn roots(&self, a: Wires) -> Kept {
        let fits = a.listed == 0 && a.step == 1 && (a.at + a.len) as usize <= self.signs;
        assert!(fits && self.received > 0, "a sign's a has a square that was revealed");
        Kept(a.at)
    }

    /// The next dealt values of a kind, so that each is taken once.
    pub fn take(&mut self, kind: Dealt, count: usize) -> Wires {
        let k = kind.index();
        let first = if k == 0 { 0 } else { self.dealt[0] };
        self.taken[k] += count;
        assert!(self.taken[k] <= self.dealt[k], "the deal gave this many values");
        Wires::dealt(first + self.taken[k] - count..first + self.taken[k])
    }

    /// The constant 1, which each dealer holds whole as its share.
    pub fn one(&self) -> Wire {
        Wire((self.dealt[0] + self.dealt[1]) as u32)
    }

    /// Keeps public numbers for factors. A party with no shares stores none.
    pub fn keep(&mut self, numbers: &[Fp]) -> Kept {
        let first = self.kept.len() as u32;
        if self.follows == 0 {
            self.kept.extend_from_slice(numbers);
        }
        assert!(self.kept.len() < KEPT as usize, "the store of numbers has room");
        Kept(first)
    }

    /// Keeps a list of wires and returns it as a vector.
    pub fn list(&mut self, wires: &[Wire]) -> Wires {
        let at = self.lists.len() as u32;
        if wires.is_empty() {
            // An empty vector has no bounds, so it adds none. Each bound then has a wire of its own in the
            // lists, and the number of a list fits in four bytes.
            return Wires { at, len: 0, step: 1, listed: 1 };
        }
        self.lists.extend_from_slice(wires);
        let mut bounds = [u32::MAX, 0];
        for i in 0..wires.len() {
            bounds = [bounds[0].min(wires[i].0), bounds[1].max(wires[i].0)];
        }
        self.bounds.push(bounds);
        Wires { at, len: self.lists.len() as u32 - at, step: 1, listed: self.bounds.len() as u32 }
    }

    /// The wire at place i of a vector.
    pub fn at(&self, wires: Wires, i: usize) -> Wire {
        assert!(i < wires.len(), "a vector has no such wire");
        Wire(wires.wire(&self.lists, i) as u32)
    }

    /// A list of the wires of several vectors in turn.
    pub fn concat(&mut self, parts: &[Wires]) -> Wires {
        let mut all = Vec::new();
        for p in 0..parts.len() {
            for i in 0..parts[p].len() {
                all.push(self.at(parts[p], i));
            }
        }
        self.list(&all)
    }

    /// Whether a wire is an output of a waiting node.
    fn waits_at(&self, wire: Wire) -> bool {
        if (wire.0 as usize) < self.floor {
            return false;
        }
        // Waiting nodes rise in their outputs, so a binary search finds the first node whose outputs start
        // above the wire.
        let (mut low, mut high) = (0, self.nodes.len());
        while low < high {
            let middle = low + (high - low) / 2;
            if self.nodes[middle].out <= wire.0 {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low > 0 && wire.0 < self.nodes[low - 1].out + self.nodes[low - 1].len
    }

    /// Whether a vector reads a wire that waits.
    fn waits(&self, wires: Wires) -> bool {
        if wires.is_empty() || self.nodes.is_empty() {
            return false;
        }
        let greatest = match wires.listed {
            0 => self.at(wires, 0).0.max(self.at(wires, wires.len() - 1).0),
            list => self.bounds[list as usize - 1][1],
        };
        if (greatest as usize) < self.floor {
            return false;
        }
        for i in 0..wires.len() {
            if self.waits_at(self.at(wires, i)) {
                return true;
            }
        }
        false
    }

    /// Adds a node with `len` outputs, and forms its shares now or when the next round is received.
    fn node(&mut self, len: usize, kind: usize, first: usize, count: usize, waits: bool) -> Wires {
        let map = if self.maps.is_empty() { 0 } else { self.maps.len() - 1 };
        let out = self.wires as u32;
        let node = Node { out, len: len as u32, kind, first, count, map };
        self.wires += len;
        assert!(self.wires < NONE as usize, "a wire has a number of four bytes");
        if self.follows == 0 {
            self.points.extend_from_slice(&vec![Fp::ZERO; len]);
        }
        if waits {
            self.nodes.push(node);
            self.floor = self.floor.min(out as usize);
        } else {
            clearing_near!(self.evaluate(node));
            // No later step reads what a formed node has read.
            if kind == TERMS {
                self.terms.truncate(first);
            } else {
                self.inputs.truncate(first);
            }
            if kind == MAP {
                self.maps.truncate(self.maps.len() - 1);
            }
        }
        Wires::run(Wire(out), len)
    }

    /// A new wire for a sum of terms. Terms with the factor 0 are left out.
    pub fn sum(&mut self, terms: &[Term]) -> Wire {
        let first = self.terms.len();
        let mut waits = false;
        for i in 0..terms.len() {
            let Term(wire, factor) = terms[i];
            if factor != Fp::ZERO {
                self.terms.push(Term(wire, factor));
                waits = waits || self.waits_at(wire);
            }
        }
        let count = self.terms.len() - first;
        Wire(self.node(1, TERMS, first, count, waits).at)
    }

    /// A new vector whose lane i sums, over the inputs, lane i of the factor times wire i of the vector. Each
    /// input has the length of the output, and a constant is the wire `one` repeated.
    pub fn lanes(&mut self, inputs: &[(Wires, By)]) -> Wires {
        assert!(!inputs.is_empty(), "a sum has an input");
        let len = inputs[0].0.len();
        let (mut waits, mut most) = (false, None);
        for i in 0..inputs.len() {
            let (wires, by) = inputs[i];
            assert!(wires.len() == len, "the inputs of a sum have one length");
            if let Some(last) = by.reads_revealed(len) {
                if last >= self.values.len() {
                    waits = true;
                }
                most = Some(match most {
                    Some(most) if most >= last => most,
                    _ => last,
                });
            }
            waits = waits || self.waits(wires);
        }
        if let Some(last) = most {
            assert!(last < self.count, "a factor reads only values that a Show has named");
        }
        let first = self.inputs.len();
        self.inputs.extend_from_slice(inputs);
        self.node(len, LANES, first, inputs.len(), waits)
    }

    /// The vector x times a number, plus the vector y times another.
    pub fn combine(&mut self, x: Wires, a: Fp, y: Wires, b: Fp) -> Wires {
        self.lanes(&[(x, By::number(a)), (y, By::number(b))])
    }

    /// A public linear map of a vector.
    pub fn map(&mut self, input: Wires, map: Mapping) -> Wires {
        let waits = self.waits(input);
        let first = self.inputs.len();
        self.inputs.push((input, By::ONE));
        self.maps.push(map);
        self.node(input.len(), MAP, first, 1, waits)
    }

    /// Forms the shares of a node's outputs, which are 0 until then, from those of earlier wires.
    fn evaluate(&mut self, node: Node) {
        if self.follows == 1 {
            return;
        }
        // A node reads only wires below its outputs.
        let (out, len) = (node.out as usize, node.len as usize);
        if node.kind == TERMS {
            let mut sum = Fp::ZERO;
            for t in node.first..node.first + node.count {
                let Term(wire, factor) = self.terms[t];
                assert!((wire.0 as usize) < out, "a node reads earlier wires");
                sum = sum + self.points[wire.0 as usize] * factor;
            }
            self.points[out] = sum;
        } else if node.kind == LANES {
            for input in node.first..node.first + node.count {
                let (wires, by) = self.inputs[input];
                for i in 0..len {
                    let wire = wires.wire(&self.lists, i);
                    assert!(wire < out, "a node reads earlier wires");
                    self.points[out + i] =
                        self.points[out + i] + self.points[wire] * by.lane(&self.kept, &self.values, i);
                }
            }
        } else {
            let input = self.inputs[node.first].0;
            for i in 0..len {
                let wire = input.wire(&self.lists, i);
                assert!(wire < out, "a node reads earlier wires");
                self.points[out + i] = self.points[wire];
            }
            self.maps[node.map].apply(&mut self.points[out..out + len]);
        }
    }

    /// Marks masks as used. A mask hides one revealed value alone, so a second use is an error of the caller.
    fn use_once(&mut self, masks: Wires) {
        for i in 0..masks.len() {
            let mask = self.at(masks, i);
            let (bit, word) = (1 << (mask.0 % 64), mask.0 as usize / 64);
            assert!(word < self.used.len() && mask < self.one(), "a mask is dealt");
            let before = self.used[word];
            self.used[word] = before | bit;
            assert!(before & bit == 0, "a mask serves once");
        }
    }

    /// Puts relations into the next round, and returns their places among the revealed values.
    fn claim(&mut self, claims: Claims) -> Range<usize> {
        let waits = self.waits(claims.x) || self.waits(claims.y) || self.waits(claims.v);
        assert!(!waits, "a value that waits for a round cannot be revealed in it");
        // A form with no relation adds nothing to the round and is not kept, so the forms are at most the
        // relations.
        if claims.len > 0 {
            self.claims.push(claims);
        }
        (self.count, self.products) = (self.count + claims.len as usize, self.products + claims.x.len());
        self.count - claims.len as usize..self.count
    }

    /// Reveals a vector as it is.
    pub fn reveal(&mut self, v: Wires) -> Range<usize> {
        let none = Wires::dealt(0..0);
        self.claim(Claims { x: none, y: none, v, len: v.len, per: 0, less: 0 })
    }

    /// Reveals one relation for each mask and uses the masks up: the next products of x and y, place by place
    /// and equally many per relation, plus a value of v if given, less the mask. It returns the places of the
    /// revealed values.
    pub fn reveal_less(&mut self, [x, y]: [Wires; 2], v: Option<Wires>, masks: Wires) -> Range<usize> {
        let per = if masks.len == 0 { 0 } else { x.len / masks.len };
        assert!(x.len == y.len && x.len == per * masks.len, "each mask hides as many products as each other");
        self.use_once(masks);
        let (v, less) = match v {
            None => (masks, 1),
            Some(v) => (self.combine(v, Fp::ONE, masks, -Fp::ONE), 0),
        };
        self.claim(Claims { x, y, v, len: masks.len, per, less })
    }

    /// Reveals relations with no mask of their own: the next products of x and y, equally many for each of
    /// `count` relations, plus a value of v if given. It returns the places of the revealed values. A packed
    /// batch hides them under its full-degree masks, and key generation opens its cubes with no mask.
    pub fn reveal_products(&mut self, [x, y]: [Wires; 2], v: Option<Wires>, count: usize) -> Range<usize> {
        let per = if count == 0 { 0 } else { x.len() / count };
        assert!(x.len == y.len && x.len() == per * count, "each claim has as many products as each other");
        let v = match v {
            None => Wires::dealt(0..0),
            Some(v) => v,
        };
        assert!(v.is_empty() || v.len() == count, "a claim adds one value");
        self.claim(Claims { x, y, v, len: count as u32, per: per as u32, less: 0 })
    }

    /// Values that a round returned to each party as shares of its own, as new wires. A party with no shares
    /// makes the wires alone.
    pub fn given(&mut self, count: usize, points: &[Fp]) -> Wires {
        let first = self.wires;
        self.wires += count;
        assert!(self.wires < NONE as usize, "a wire has a number of four bytes");
        if self.follows == 0 {
            assert!(points.len() == count, "a party takes one returned share for each wire");
            self.points.extend_from_slice(points);
        }
        Wires::run(Wire(first as u32), count)
    }

    /// The party's shares of a vector's wires, empty at a party with no shares. A wire that waits for a round
    /// has the share 0 until the round is received.
    pub fn points_at(&self, wires: Wires) -> Secret<Vec<Fp>> {
        let mut out = Secret::new(Vec::with_capacity(wires.len()));
        if self.follows == 0 {
            for i in 0..wires.len() {
                out.push(self.points[wires.wire(&self.lists, i)]);
            }
        }
        out
    }

    /// The count of products of each relation of form `form`, where form 0 holds the squares.
    pub fn per(&self, form: usize) -> usize {
        self.claims[form].per as usize
    }

    /// A dealer's shares of product p of relation i of form `form`: x, then y.
    pub fn product(&self, form: usize, i: usize, p: usize) -> [Fp; 2] {
        let (claims, at) = (self.claims[form], self.claims[form].per as usize * i + p);
        [self.points[claims.x.wire(&self.lists, at)], self.points[claims.y.wire(&self.lists, at)]]
    }

    /// A dealer's share of the value that relation i of form `form` adds to its products, less its mask if it
    /// has one.
    pub fn added_at(&self, form: usize, i: usize) -> Fp {
        self.added(&self.claims[form], i)
    }

    /// The length and the count of products of each form of relations that waits for the next round.
    pub fn forms_waiting(&self) -> Vec<[usize; 2]> {
        let mut forms = Vec::with_capacity(self.claims.len() - self.received);
        for c in self.received..self.claims.len() {
            forms.push([self.claims[c].len as usize, self.claims[c].x.len()]);
        }
        forms
    }

    /// Each mask plus the value revealed at its place, which waits for the round.
    pub fn unmasked(&mut self, masks: Wires, revealed: &Range<usize>) -> Wires {
        let one = Wires::repeat(self.one(), masks.len());
        self.lanes(&[(masks, By::ONE), (one, By::revealed_at(revealed.start))])
    }

    /// This many such relations on fresh masks of a kind.
    pub fn masked(&mut self, kind: Dealt, count: usize, products: [Wires; 2], v: Option<Wires>) -> Masked {
        let masks = self.take(kind, count);
        let (revealed, end) = (self.reveal_less(products, v, masks), self.taken[kind.index()]);
        Masked { values: self.unmasked(masks, &revealed), masks: end - count..end, revealed }
    }

    /// The products of x and y, place by place, as in Mul. They wait for the next round.
    pub fn times(&mut self, x: Wires, y: Wires) -> Wires {
        self.masked(Dealt::Plain, x.len(), [x, y], None).values
    }

    /// Keep: ties values to fresh output masks, so that all parties of S hold shares of them.
    pub fn tie(&mut self, x: Wires) -> Masked {
        self.masked(Dealt::Kept, x.len(), [Wires::dealt(0..0); 2], Some(x))
    }

    /// The values revealed at these places, once their round is received. The squares have the first places.
    pub fn revealed(&self, places: Range<usize>) -> &[Fp] {
        &self.values[places]
    }

    /// The count of relations that wait for the next round.
    pub fn waiting(&self) -> usize {
        self.count - self.values.len()
    }

    /// The shared value that relation k adds to its products.
    #[inline]
    fn added(&self, claims: &Claims, k: usize) -> Fp {
        if claims.v.len == 0 {
            Fp::ZERO
        } else if claims.less == 0 {
            self.points[claims.v.wire(&self.lists, k)]
        } else {
            -self.points[claims.v.wire(&self.lists, k)]
        }
    }

    /// A dealer's Reveal message: the value of each relation that waits for the next round, on its shares. It
    /// is empty at another party.
    pub fn outbound(&self) -> Secret<Vec<Fp>> {
        if self.follows == 1 {
            return Secret::default();
        }
        let mut outbound = Secret::new(Vec::with_capacity(self.waiting()));
        clearing!({
            for c in self.received..self.claims.len() {
                let (claims, per) = (self.claims[c], self.claims[c].per as usize);
                for k in 0..claims.len as usize {
                    let mut sum = 0u128;
                    for at in per * k..per * (k + 1) {
                        let (x, y) = (claims.x.wire(&self.lists, at), claims.y.wire(&self.lists, at));
                        sum = sum.wrapping_add(self.points[x].times(self.points[y]));
                    }
                    outbound.push(Fp::reduce_sum(sum) + self.added(&claims, k));
                }
            }
        });
        outbound
    }

    /// Takes the sums that the round returns, and forms the shares of each node that waited for it, in the
    /// order made.
    pub fn receive(&mut self, sums: &[Fp]) {
        self.values.extend_from_slice(sums);
        assert!(self.values.len() == self.count, "a round returns one sum for each revealed value");
        (self.received, self.floor) = (self.claims.len(), usize::MAX);
        let nodes = core::mem::take(&mut self.nodes);
        clearing!({
            for i in 0..nodes.len() {
                self.evaluate(nodes[i]);
            }
        });
        (self.terms, self.inputs, self.maps) = (Vec::new(), Vec::new(), Vec::new());
    }

    /// A dealer's shares of the working values, empty at another party.
    pub fn plain(&self) -> &[Fp] {
        let end = if self.points.len() < self.dealt[0] { 0 } else { self.dealt[0] };
        &self.points[..end]
    }

    /// The count of products in all relations, once the program is closed: all relations have been received,
    /// and each dealt value is taken.
    pub fn closed(&self) -> usize {
        assert!(self.waiting() == 0 && self.taken == self.dealt, "the check starts on a whole program");
        self.products
    }

    /// The weighing of the check (Algorithm 2, step 1 of specs/moulin-majority.md): relation k, from 1, weighs r^k.
    /// It returns x and y, padded with zeros to `length`, and z as one element on the heap so that no stack
    /// frame keeps a copy. It consumes the program with all its shares.
    #[allow(clippy::type_complexity)]
    pub fn weigh(mut self, r: Kp, length: usize) -> (Secret<Vec<Kp>>, Secret<Vec<Fp>>, Secret<Vec<Kp>>) {
        assert!(length >= self.closed(), "x and y hold all products");
        // The roots and the revealed values are freed before x needs their room.
        self.kept = Vec::new();
        let mut left = Secret::new(core::mem::take(&mut self.values));
        let mut place = 0;
        for c in 0..self.claims.len() {
            for k in 0..self.claims[c].len as usize {
                left[place] = left[place] - self.added(&self.claims[c], k);
                place += 1;
            }
        }
        let z = Secret::new(vec![weigh(r, &left, &[])]);
        drop(left);
        let (mut x, mut y) = (Secret::new(vec![Kp::zero(); length]), Secret::new(vec![Fp::ZERO; length]));
        let (matrix, mut power, mut place) = (r.matrix(), r, 0);
        for c in 0..self.claims.len() {
            let (claims, per) = (self.claims[c], self.claims[c].per as usize);
            for k in 0..claims.len as usize {
                for at in per * k..per * (k + 1) {
                    x[place] = power.scale(self.points[claims.x.wire(&self.lists, at)]);
                    y[place] = self.points[claims.y.wire(&self.lists, at)];
                    place += 1;
                }
                power = power.under(&matrix);
            }
        }
        (x, y, z)
    }
}

impl Dealt {
    /// 0 for working values and 1 for output values.
    pub fn index(self) -> usize {
        match self {
            Dealt::Plain => 0,
            Dealt::Kept => 1,
        }
    }
}

/// 1/2 mod P.
pub const HALF: Fp = Fp::from_i64((P as i64 + 1) / 2);
