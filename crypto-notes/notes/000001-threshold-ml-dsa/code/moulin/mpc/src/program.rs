//! The public program that the parties run on preprocessed values before the final check.
//!
//! The engine gives each party additive shares mod P of random values (the slots of its ciphertexts) and of products
//! of pairs of them. Every other value is a public linear form in these, whose factors may read opened values. The
//! program records each form, so that the final check can trace every opened value back to the slots, and it keeps this
//! party's share of each value. The coordinator runs the same program with no shares, to follow what is opened.
//!
//! A node makes a vector of new values: one sum of terms, a sum of vectors lane by lane, or a public linear map. A
//! factor may read a value whose opening is still under way. Such a node waits, and its shares are formed when the
//! opening returns, so one round carries the masked openings of many products.
use moulin_core::field::{Fp, P};
use moulin_core::hash::{Stream, draws_into};
use moulin_core::secret::Secret;

use crate::layout::Layout;
use crate::maps::Map;

/// A value of the program. The first wires are the slots at their places in the layout, and then comes the constant 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub u32);

impl Wire {
    /// The slot at a place of the layout.
    pub const fn slot(place: usize) -> Self {
        Self(place as u32)
    }

    /// The wire times a public factor.
    pub const fn times(self, factor: Fp) -> Term {
        Term { wire: self, factor }
    }
}

/// A wire times a public factor.
#[derive(Clone, Copy)]
pub struct Term {
    wire: Wire,
    factor: Fp,
}

/// A vector of wires. Wire i is at + i step, or, if the vector is listed, entry at + i of the program's lists, where
/// listed - 1 numbers the list. A step of 0 repeats one wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wires {
    at: u32,
    len: u32,
    step: u32,
    listed: u32,
}

impl Wires {
    /// The empty vector.
    pub const NONE: Self = Self { at: 0, len: 0, step: 1, listed: 0 };

    /// The wires from this one on, in a row.
    pub const fn run(first: Wire, len: usize) -> Self {
        Self { at: first.0, len: len as u32, step: 1, listed: 0 }
    }

    /// One wire, repeated.
    pub const fn repeat(wire: Wire, len: usize) -> Self {
        Self { at: wire.0, len: len as u32, step: 0, listed: 0 }
    }

    /// The number of wires.
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    /// Whether there is none.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The wires from start up to end.
    pub fn slice(&self, start: usize, end: usize) -> Self {
        assert!(start <= end && end <= self.len(), "a slice lies in its vector");
        let step = if self.listed != 0 { 1 } else { self.step };
        Self {
            at: self.at + step * start as u32,
            len: (end - start) as u32,
            step: self.step,
            listed: self.listed,
        }
    }

    /// The number of wire i.
    #[inline]
    fn wire(&self, lists: &[Wire], i: usize) -> usize {
        if self.listed == 0 {
            (self.at + self.step * i as u32) as usize
        } else {
            lists[self.at as usize + i].0 as usize
        }
    }

    /// Every second wire from the first, for a vector that is not listed.
    pub fn every_other(&self) -> Self {
        assert!(self.listed == 0, "a list has no step");
        Self { at: self.at, len: self.len.div_ceil(2), step: 2 * self.step, listed: 0 }
    }
}

/// Where a vector of opened values lies: lane i reads the opened value first + i step.
#[derive(Clone, Copy, Debug)]
pub struct Opened {
    /// The place of lane 0.
    pub first: usize,
    /// The step between lanes.
    pub step: usize,
}

impl Opened {
    /// The place of a vector that has not opened yet.
    pub const NOWHERE: Self = Self { first: usize::MAX, step: 0 };
}

/// Public numbers that the program stores for factors, from this place of its store on.
#[derive(Clone, Copy, Debug)]
pub struct Stored(u32);

/// A reference of a factor: nothing, a vector of opened values, or a vector of stored numbers. Each form has two words,
/// since an unset word would take old bytes of the stack along. Zeros fill the words that no call reads.
#[derive(Clone, Copy)]
#[allow(dead_code)]
enum Source {
    Nothing(u32, u32),
    Opened(u32, u32),
    Stored(u32, u32),
}

impl Source {
    /// x times the number of lane i.
    #[inline]
    fn times(self, x: Fp, stored: &[Fp], opened: &[Fp], i: usize) -> Fp {
        match self {
            Self::Nothing(_, _) => x,
            Self::Opened(first, step) => x * opened[first as usize + step as usize * i],
            Self::Stored(first, _) => x * stored[first as usize + i],
        }
    }

    /// One more than the place of the last opened value that a vector of this length reads, and 0 if it reads none.
    fn reach(self, len: usize) -> usize {
        match self {
            Self::Opened(first, step) if len > 0 => first as usize + step as usize * (len - 1) + 1,
            _ => 0,
        }
    }
}

/// A public factor for each lane: a number times up to two vectors of public numbers.
#[derive(Clone, Copy)]
pub struct Factor {
    scale: Fp,
    first: Source,
    second: Source,
}

impl Factor {
    /// The number 1 in each lane.
    pub const ONE: Self = Self::number(Fp::ONE);

    /// The same number in each lane.
    pub const fn number(scale: Fp) -> Self {
        Self { scale, first: Source::Nothing(0, 0), second: Source::Nothing(0, 0) }
    }

    /// A number times opened values.
    pub const fn opened(scale: Fp, at: Opened) -> Self {
        Self { scale, first: Source::Opened(at.first as u32, at.step as u32), second: Source::Nothing(0, 0) }
    }

    /// The product of two vectors of opened values.
    pub const fn both_opened(x: Opened, y: Opened) -> Self {
        let second = Source::Opened(y.first as u32, y.step as u32);
        Self { scale: Fp::ONE, first: Source::Opened(x.first as u32, x.step as u32), second }
    }

    /// A number times stored numbers.
    pub const fn stored(scale: Fp, at: Stored) -> Self {
        Self { scale, first: Source::Stored(at.0, 0), second: Source::Nothing(0, 0) }
    }

    /// Opened values times stored numbers.
    pub const fn opened_and_stored(x: Opened, y: Stored) -> Self {
        Self {
            scale: Fp::ONE,
            first: Source::Opened(x.first as u32, x.step as u32),
            second: Source::Stored(y.0, 0),
        }
    }

    #[inline]
    fn lane(&self, stored: &[Fp], opened: &[Fp], i: usize) -> Fp {
        self.second.times(self.first.times(self.scale, stored, opened, i), stored, opened, i)
    }

    fn reach(&self, len: usize) -> usize {
        let (first, second) = (self.first.reach(len), self.second.reach(len));
        if first > second { first } else { second }
    }
}

/// One input of a sum lane by lane.
#[derive(Clone, Copy)]
pub struct Input {
    /// The vector.
    pub wires: Wires,
    /// Its factor.
    pub factor: Factor,
}

/// What a node does: a sum of terms, a sum lane by lane, or a linear map of one input.
#[derive(Clone, Copy)]
enum Kind {
    Terms,
    Lanes,
    Mapped(Map),
}

/// A node's outputs are len wires from out on. Its inputs are count terms or inputs from first on.
#[derive(Clone, Copy)]
struct Node {
    out: u32,
    len: u32,
    kind: Kind,
    first: u32,
    count: u32,
}

/// A layout of K attempts gets room at once for this many values times K + 4, since growth holds two copies
/// of all shares. A program that makes more values, as Graupel's key generation does, grows all the same.
const MADE: usize = 50_000;

/// 1/2 mod P.
pub const HALF: Fp = Fp::from_i64((P as i64 + 1) / 2);

/// The program, with this party's shares.
pub struct Program {
    /// The layout of the slots.
    pub layout: Layout,
    /// The share of each wire at a party, until it sheds them. The coordinator holds none and reads each as 0.
    shares: Secret<Vec<Fp>>,
    holds_shares: bool,
    wires: usize,
    nodes: Vec<Node>,
    terms: Vec<Term>,
    inputs: Vec<Input>,
    lists: Vec<Wire>,
    /// The greatest wire of each list, so that a list below all waiting wires is seen at once.
    greatest: Vec<u32>,
    stored: Vec<Fp>,
    /// Each opened vector in order, how many of them have returned, the count of their wires, and the returned values.
    opening: Vec<Wires>,
    returned: usize,
    count: usize,
    values: Vec<Fp>,
    /// The nodes that wait for the next return, rising, and the least wire among their outputs.
    waiting: Vec<u32>,
    floor: usize,
    /// One bit for each slot of a ciphertext, set once the slot has masked an opened value.
    used: Vec<u64>,
    /// The nodes whose maps a design supplies.
    outside: Vec<outside::Outside>,
}

impl Program {
    /// A program on these shares of the slots of all ciphertexts. Public terms enter the share of the least party.
    pub fn new(layout: &Layout, shares: Secret<Vec<Fp>>, least: bool) -> Self {
        assert!(shares.len() == layout.fresh().end, "one share for each slot of a ciphertext");
        let end = layout.products().end;
        let mut all = Secret::new(Vec::with_capacity(end + 1 + MADE * (layout.attempts + 4)));
        all.extend_from_slice(&shares);
        for _ in shares.len()..end {
            all.push(Fp::ZERO);
        }
        all.push(if least { Fp::ONE } else { Fp::ZERO });
        let mut program = Self::public(layout);
        program.shares = all;
        program.holds_shares = true;
        program
    }

    /// The coordinator's program, which follows what is opened and holds no share.
    pub fn public(layout: &Layout) -> Self {
        let wires = layout.products().end + 1;
        let used = vec![0; layout.fresh().end / 64];
        Self {
            layout: layout.clone(),
            shares: Secret::new(Vec::new()),
            holds_shares: false,
            wires,
            nodes: Vec::new(),
            terms: Vec::new(),
            inputs: Vec::new(),
            lists: Vec::new(),
            greatest: Vec::new(),
            stored: Vec::new(),
            opening: Vec::new(),
            returned: 0,
            count: 0,
            values: Vec::new(),
            waiting: Vec::new(),
            floor: usize::MAX,
            used,
            outside: Vec::new(),
        }
    }

    /// Wipes all shares, once the party has kept its outputs. The final check reads forms and opened values alone.
    pub fn shed(&mut self) {
        self.shares = Secret::new(Vec::new());
        self.holds_shares = false;
    }

    /// Takes the engine's products: a share for each slot of a pair, and the products that the engine opened.
    pub fn take_products(&mut self, shares: &[Fp], opened: &[Fp]) {
        assert!(self.opening.is_empty(), "the engine's openings come first");
        if self.holds_shares {
            let products = self.layout.products();
            self.shares[products].copy_from_slice(shares);
        }
        for i in 0..self.layout.shown_ranges().len() {
            let (start, end) = (self.layout.shown_ranges()[i].start, self.layout.shown_ranges()[i].end);
            self.open(Wires::run(Wire::slot(start), end - start));
        }
        self.receive(opened);
    }

    /// The constant 1.
    pub fn one(&self) -> Wire {
        Wire::slot(self.layout.products().end)
    }

    /// The constant 1 in each of len lanes.
    pub fn ones(&self, len: usize) -> Wires {
        Wires::repeat(self.one(), len)
    }

    /// Stores public numbers for factors.
    pub fn store(&mut self, numbers: &[Fp]) -> Stored {
        let first = self.stored.len() as u32;
        self.stored.extend_from_slice(numbers);
        Stored(first)
    }

    /// A vector of these wires: a run if they rise by one, and else a list.
    pub fn list(&mut self, wires: &[Wire]) -> Wires {
        let (mut greatest, mut rising) = (0, true);
        for i in 0..wires.len() {
            if wires[i].0 > greatest {
                greatest = wires[i].0;
            }
            if wires[i].0 != wires[0].0 + i as u32 {
                rising = false;
            }
        }
        if rising && !wires.is_empty() {
            return Wires::run(wires[0], wires.len());
        }
        let at = self.lists.len() as u32;
        self.lists.extend_from_slice(wires);
        self.greatest.push(greatest);
        Wires { at, len: wires.len() as u32, step: 1, listed: self.greatest.len() as u32 }
    }

    /// The wire at place i of a vector.
    pub fn at(&self, wires: Wires, i: usize) -> Wire {
        assert!(i < wires.len(), "a vector has such a wire");
        Wire::slot(wires.wire(&self.lists, i))
    }

    /// The wires first, first + step and so on of a vector, count of them.
    pub fn stride(&mut self, wires: Wires, first: usize, step: usize, count: usize) -> Wires {
        let mut picked = Vec::with_capacity(count);
        for i in 0..count {
            picked.push(self.at(wires, first + step * i));
        }
        self.list(&picked)
    }

    /// The wires of several vectors in turn.
    pub fn concat(&mut self, parts: &[Wires]) -> Wires {
        let mut all = Vec::new();
        for p in 0..parts.len() {
            for i in 0..parts[p].len() {
                all.push(self.at(parts[p], i));
            }
        }
        self.list(&all)
    }

    /// This party's share of a wire that no longer waits.
    pub fn share(&self, wire: Wire) -> Fp {
        if self.holds_shares { self.shares[wire.0 as usize] } else { Fp::ZERO }
    }

    /// This party's shares of a vector.
    pub fn shares_of(&self, wires: Wires) -> Secret<Vec<Fp>> {
        let mut shares = Secret::new(Vec::with_capacity(wires.len()));
        for i in 0..wires.len() {
            shares.push(self.share(self.at(wires, i)));
        }
        shares
    }

    /// Whether a wire is an output of a waiting node. Waiting nodes rise in their outputs, so a search finds the one.
    fn wire_waits(&self, wire: usize) -> bool {
        if wire < self.floor {
            return false;
        }
        let (mut low, mut high) = (0, self.waiting.len());
        while low < high {
            let middle = (low + high) / 2;
            if self.nodes[self.waiting[middle] as usize].out as usize <= wire {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        let node = self.nodes[self.waiting[low - 1] as usize];
        wire < (node.out + node.len) as usize
    }

    /// Whether a vector holds a wire that waits.
    fn waits(&self, wires: Wires) -> bool {
        if wires.is_empty() || self.waiting.is_empty() {
            return false;
        }
        let greatest = if wires.listed == 0 {
            wires.wire(&self.lists, wires.len() - 1)
        } else {
            self.greatest[wires.listed as usize - 1] as usize
        };
        if greatest < self.floor {
            return false;
        }
        let mut waits = false;
        for i in 0..wires.len() {
            waits = waits || self.wire_waits(wires.wire(&self.lists, i));
        }
        waits
    }

    /// Adds a node with len outputs, and forms its shares now or at the next return.
    fn node(&mut self, len: usize, kind: Kind, first: usize, count: usize, waits: bool) -> Wires {
        let out = self.wires as u32;
        let node = Node { out, len: len as u32, kind, first: first as u32, count: count as u32 };
        self.nodes.push(node);
        self.wires += len;
        if self.holds_shares {
            for _ in 0..len {
                self.shares.push(Fp::ZERO);
            }
        }
        if waits {
            self.waiting.push(self.nodes.len() as u32 - 1);
            if (out as usize) < self.floor {
                self.floor = out as usize;
            }
        } else {
            self.evaluate(node);
        }
        Wires::run(Wire(out), len)
    }

    /// A new wire for a sum of terms. Terms with the factor 0 are left out.
    pub fn sum(&mut self, terms: &[Term]) -> Wire {
        let (first, mut waits) = (self.terms.len(), false);
        for i in 0..terms.len() {
            if terms[i].factor != Fp::ZERO {
                self.terms.push(terms[i]);
                waits = waits || self.wire_waits(terms[i].wire.0 as usize);
            }
        }
        let count = self.terms.len() - first;
        Wire(self.node(1, Kind::Terms, first, count, waits).at)
    }

    /// A new vector whose lane i is the sum over the inputs of the factor's lane i times the vector's wire i.
    pub fn lanes(&mut self, inputs: &[Input]) -> Wires {
        let (len, mut waits) = (inputs[0].wires.len(), false);
        for j in 0..inputs.len() {
            let reach = inputs[j].factor.reach(len);
            assert!(
                inputs[j].wires.len() == len && reach <= self.count,
                "inputs of one length, on values that open"
            );
            waits = waits || reach > self.values.len() || self.waits(inputs[j].wires);
        }
        let first = self.inputs.len();
        self.inputs.extend_from_slice(inputs);
        self.node(len, Kind::Lanes, first, inputs.len(), waits)
    }

    /// a x + b y, lane by lane.
    pub fn combine(&mut self, x: Wires, a: Fp, y: Wires, b: Fp) -> Wires {
        self.lanes(&[
            Input { wires: x, factor: Factor::number(a) },
            Input { wires: y, factor: Factor::number(b) },
        ])
    }

    /// A public linear map of a vector.
    pub fn map(&mut self, input: Wires, map: Map) -> Wires {
        let waits = self.waits(input);
        let first = self.inputs.len();
        self.inputs.push(Input { wires: input, factor: Factor::ONE });
        self.node(input.len(), Kind::Mapped(map), first, 1, waits)
    }

    /// Forms the shares of a node's outputs, which are 0 until then, from those of earlier wires.
    fn evaluate(&mut self, node: Node) {
        if !self.holds_shares {
            return;
        }
        let (out, len, first) = (node.out as usize, node.len as usize, node.first as usize);
        match node.kind {
            Kind::Terms => {
                let mut sum = Fp::ZERO;
                for j in first..first + node.count as usize {
                    sum = sum + self.shares[self.terms[j].wire.0 as usize] * self.terms[j].factor;
                }
                self.shares[out] = sum;
            }
            Kind::Lanes => {
                for j in first..first + node.count as usize {
                    self.add_input(out, self.inputs[j]);
                }
            }
            Kind::Mapped(map) => {
                self.add_input(out, self.inputs[first]);
                map.apply(&mut self.shares[out..out + len]);
            }
        }
    }

    /// Adds one input's lanes to the shares from out on.
    fn add_input(&mut self, out: usize, input: Input) {
        let shares: &mut [Fp] = &mut self.shares;
        for i in 0..input.wires.len() {
            let term =
                shares[input.wires.wire(&self.lists, i)] * input.factor.lane(&self.stored, &self.values, i);
            shares[out + i] = shares[out + i] + term;
        }
    }

    /// Each value less its mask. A random value hides one opened value alone, so a second use is a fault of the
    /// program.
    pub fn less_masks(&mut self, values: Wires, masks: Wires) -> Wires {
        for i in 0..masks.len() {
            let slot = masks.wire(&self.lists, i);
            let bit = 1u64 << (slot % 64);
            assert!(self.used[slot / 64] & bit == 0, "a mask serves once");
            self.used[slot / 64] |= bit;
        }
        self.combine(values, Fp::ONE, masks, -Fp::ONE)
    }

    /// Tie: each value less its mask opens in the next round, and the mask then carries the value.
    pub fn open_masked(&mut self, values: Wires, masks: Wires) -> Opened {
        let masked = self.less_masks(values, masks);
        self.open(masked)
    }

    /// Puts a vector into the next round of openings, and gives its place among the opened values.
    pub fn open(&mut self, wires: Wires) -> Opened {
        assert!(!self.waits(wires), "a value that waits for a round cannot open in it");
        self.opening.push(wires);
        self.count += wires.len();
        Opened { first: self.count - wires.len(), step: 1 }
    }

    /// Opens vectors of one length lane by lane: lane 0 of each, then lane 1 of each, and so on. Vector k lies at the
    /// returned place plus k, with the count of vectors as its step.
    pub fn open_zipped(&mut self, vectors: &[Wires]) -> Opened {
        let len = vectors[0].len();
        let mut zipped = Vec::with_capacity(len * vectors.len());
        for i in 0..len {
            for k in 0..vectors.len() {
                zipped.push(self.at(vectors[k], i));
            }
        }
        let wires = self.list(&zipped);
        Opened { first: self.open(wires).first, step: vectors.len() }
    }

    /// The opened value at this place, once it has returned. The engine's openings have the first places.
    pub fn opened(&self, place: usize) -> Fp {
        self.values[place]
    }

    /// The product at this place of the layout, which the engine opened.
    pub fn opened_product(&self, place: usize) -> Fp {
        match self.layout.shown_index(place) {
            Some(at) => self.values[at],
            None => panic!("the engine opens this product"),
        }
    }

    /// count opened values from this place on.
    pub fn opened_run(&self, first: usize, count: usize) -> &[Fp] {
        &self.values[first..first + count]
    }

    /// This party's shares of the values that open in the next round.
    pub fn pending(&self) -> Secret<Vec<Fp>> {
        let mut shares = Secret::new(Vec::with_capacity(self.count - self.values.len()));
        for v in self.returned..self.opening.len() {
            let wires = self.opening[v];
            for i in 0..wires.len() {
                shares.push(self.share(Wire::slot(wires.wire(&self.lists, i))));
            }
        }
        shares
    }

    /// Takes the sums of that round, and forms the shares of each node that waited for them, in the order made.
    pub fn receive(&mut self, sums: &[Fp]) {
        assert!(self.values.len() + sums.len() == self.count, "one sum for each value that opens");
        self.values.extend_from_slice(sums);
        self.returned = self.opening.len();
        self.floor = usize::MAX;
        for i in 0..self.waiting.len() {
            self.evaluate(self.nodes[self.waiting[i] as usize]);
        }
        self.waiting = Vec::new();
    }

    /// One random combination of all opened values, for the final check. It draws one weight for each opened value in
    /// order. It gives the weight of each slot in the weighted sum of the values' forms, and the weighted sum of the
    /// opened values less the forms' constant part. The two agree on true values.
    pub fn weigh(&self, stream: Stream) -> (Vec<Fp>, Fp) {
        assert!(self.count == self.values.len(), "all openings have returned");
        let mut drawn = vec![Fp::ZERO; self.count];
        draws_into(vec![stream], self.count, &mut drawn, &[0], &[true]);
        let (mut weights, mut total, mut place) = (vec![Fp::ZERO; self.wires], Fp::ZERO, 0);
        for v in 0..self.opening.len() {
            let wires = self.opening[v];
            for i in 0..wires.len() {
                let (weight, wire) = (drawn[place], wires.wire(&self.lists, i));
                weights[wire] = weights[wire] + weight;
                total = total + weight * self.values[place];
                place += 1;
            }
        }
        // A node reads earlier wires alone, so one pass from the last node hands each weight down to the slots.
        let mut n = self.nodes.len();
        while n > 0 {
            n -= 1;
            self.hand_down(self.nodes[n], &mut weights);
            self.hand_outside(n, &mut weights);
        }
        let one = self.one().0 as usize;
        let constant = weights[one];
        weights.truncate(one);
        (weights, total - constant)
    }

    /// Adds the weights of a node's outputs to those of its inputs, by the transpose of what the node does.
    fn hand_down(&self, node: Node, weights: &mut [Fp]) {
        let (out, len, first) = (node.out as usize, node.len as usize, node.first as usize);
        match node.kind {
            Kind::Terms => {
                for j in first..first + node.count as usize {
                    let wire = self.terms[j].wire.0 as usize;
                    weights[wire] = weights[wire] + weights[out] * self.terms[j].factor;
                }
            }
            Kind::Lanes => {
                for j in first..first + node.count as usize {
                    self.hand_input(out, self.inputs[j], weights);
                }
            }
            Kind::Mapped(map) => {
                map.transpose(&mut weights[out..out + len]);
                self.hand_input(out, self.inputs[first], weights);
            }
        }
    }

    fn hand_input(&self, out: usize, input: Input, weights: &mut [Fp]) {
        for i in 0..input.wires.len() {
            let wire = input.wires.wire(&self.lists, i);
            weights[wire] =
                weights[wire] + weights[out + i] * input.factor.lane(&self.stored, &self.values, i);
        }
    }
}

/// Products of shared values, as in Beaver's method: each factor opens under a mask whose product the engine gave. The
/// products wait for the round that opens the masked factors.
impl Program {
    /// The engine's products of two vectors of slots, lane by lane. Each two slots lie at one index of two ciphertexts
    /// that a pair joins.
    pub fn products_of(&mut self, a: Wires, b: Wires) -> Wires {
        let mut places = Vec::with_capacity(a.len());
        for i in 0..a.len() {
            places.push(Wire::slot(self.layout.product(self.at(a, i).0 as usize, self.at(b, i).0 as usize)));
        }
        self.list(&places)
    }

    /// Square: z^2 under a square mask r: (z - r)^2 + 2 (z - r) r + r^2.
    pub fn square(&mut self, z: Wires, r: Wires) -> Wires {
        let opened = self.open_masked(z, r);
        let rr = self.products_of(r, r);
        let ones = self.ones(z.len());
        self.lanes(&[
            Input { wires: rr, factor: Factor::ONE },
            Input { wires: r, factor: Factor::opened(Fp::from_i64(2), opened) },
            Input { wires: ones, factor: Factor::both_opened(opened, opened) },
        ])
    }

    /// And: x y for bits x and y, by one Square: ((x + y)^2 - x - y)/2.
    pub fn and(&mut self, x: Wires, y: Wires, r: Wires) -> Wires {
        let sum = self.combine(x, Fp::ONE, y, Fp::ONE);
        let square = self.square(sum, r);
        self.lanes(&[
            Input { wires: square, factor: Factor::number(HALF) },
            Input { wires: x, factor: Factor::number(-HALF) },
            Input { wires: y, factor: Factor::number(-HALF) },
        ])
    }

    /// BySign: y times the sign a/s, for a source a, the stored inverses 1/s of the roots of a^2, and the twin (a, r):
    /// (a (y - r) + a r)/s.
    pub fn times_sign(&mut self, a: Wires, inverses: Stored, y: Wires, r: Wires) -> Wires {
        let opened = self.open_masked(y, r);
        let ar = self.products_of(a, r);
        self.lanes(&[
            Input { wires: a, factor: Factor::opened_and_stored(opened, inverses) },
            Input { wires: ar, factor: Factor::stored(Fp::ONE, inverses) },
        ])
    }

    /// Product: x y on the twin (r, r2). It opens x - r and y - r2, lane by lane in turn.
    pub fn product(&mut self, x: Wires, y: Wires, r: Wires, r2: Wires) -> Wires {
        let dx = self.less_masks(x, r);
        let dy = self.less_masks(y, r2);
        let at = self.open_zipped(&[dx, dy]);
        self.carried_product(r, r2, at, Opened { first: at.first + 1, step: 2 })
    }

    /// Product on two ties: x y for values that the masks r and r2 already carry, from the opened x - r and y - r2:
    /// (x - r)(y - r2) + (x - r) r2 + (y - r2) r + r r2.
    pub fn carried_product(&mut self, r: Wires, r2: Wires, x: Opened, y: Opened) -> Wires {
        let rr = self.products_of(r, r2);
        let ones = self.ones(r.len());
        self.lanes(&[
            Input { wires: ones, factor: Factor::both_opened(x, y) },
            Input { wires: r2, factor: Factor::opened(Fp::ONE, x) },
            Input { wires: r, factor: Factor::opened(Fp::ONE, y) },
            Input { wires: rr, factor: Factor::ONE },
        ])
    }
}

#[cfg(any(test, feature = "testing"))]
pub mod audit;
pub mod outside;

#[cfg(test)]
mod tests {
    use super::*;

    /// A slice of a listed vector reads the list, and a slice of a run steps through the wires.
    #[test]
    fn slices_of_lists_and_runs() {
        let mut program = Program::public(&Layout::new(2, &[[0, 1]], &[], 0, 0));
        let listed = program.list(&[Wire(5), Wire(9), Wire(2), Wire(7)]);
        let part = listed.slice(1, 3);
        assert_eq!([program.at(part, 0), program.at(part, 1)], [Wire(9), Wire(2)]);
        let run = Wires::run(Wire(4), 6).every_other();
        let part = run.slice(1, 3);
        assert_eq!([program.at(part, 0), program.at(part, 1)], [Wire(6), Wire(8)]);
    }

    #[test]
    fn a_sum_waits_for_each_of_its_terms() {
        let mut world = crate::testing::World::new(&Layout::new(1, &[], &[], 0, 0), 2, "sum");
        let sum = world.each(|program| {
            let opened = program.open(Wires::run(Wire(0), 1));
            let input = Input { wires: Wires::run(Wire(1), 1), factor: Factor::opened(Fp::ONE, opened) };
            let scaled = program.lanes(&[input]);
            program.sum(&[program.at(scaled, 0).times(Fp::ONE), Wire(2).times(Fp::ONE)])
        });
        world.open();
        assert!(world.value(sum[0]) == world.slots[0] * world.slots[1] + world.slots[2]);
    }
}
