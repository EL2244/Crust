//! Programs: vectors of wires, the places that make them, and the words that a batch deals for them.
use crate::Abort;
use crate::base::RINGS;
use crate::base::Ring;
use crate::hash;
use crate::hash::Digest;
use crate::points::Terms;

/// A vector of wires of one ring and shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub(crate) usize);

/// The degree and the domain of a wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// Packed, with the image of in in each slot.
    Lanes,
    /// Packed, with any element in each slot.
    Whole,
    /// Packed, with one value in all slots.
    Equal,
    /// Packed, with one value in each slot.
    Plain,
    /// Packed, with one element in all slots modulo the narrower ring.
    Level,
    /// Packed modulo q, with zeros in all slots but this many first ones.
    Low(usize),
    /// Single, with the image of in.
    OneLanes,
    /// Single, with any element.
    OneWhole,
    /// Single, with one value.
    OnePlain,
    /// Single, with trace zero.
    OneTrace,
}

impl Shape {
    /// Whether the degree is f.
    pub fn single(self) -> bool {
        matches!(self, Shape::OneLanes | Shape::OneWhole | Shape::OnePlain | Shape::OneTrace)
    }

    /// Whether forms, sums and picks read it.
    fn laned(self) -> bool {
        matches!(self, Shape::Lanes | Shape::Equal)
    }
}

/// A code of the dealing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Code {
    /// One wire.
    Source(Ring, Shape),
    /// A wire with lanes, and then a cover whose slots give it through out and in.
    Gate(Ring),
    /// A cover whose slots lie in the kernel of out, or are zero if it is whole.
    Zero(Ring, bool),
    /// A wire with lanes over the ring, and then a cover over bits on its parities.
    Lift(Ring),
}

/// The words at..at + count of pool number pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Words {
    pub pool: usize,
    pub at: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    /// The wires of these words, which take their slices in Deal.
    Drawn(Words),
    /// Lasting points from the caller.
    Given,
    /// Sums of chosen wires, which take their slices in Deal. Runs of this many lanes have the same dealers.
    Chosen(usize),
    /// The new wire of a gate or of a place by values.
    Kept(usize),
    /// The root and iota of a lift.
    Root(usize),
    Iota(usize),
    /// A sum with public factors, and a constant in each lane.
    Sum(Vec<(Wire, u64)>, u64),
    /// The points modulo 2.
    Parity(Wire),
    /// The points in the next narrower ring.
    Cast(Wire),
    /// The lanes from this one on.
    Part(Wire, usize),
    /// Vectors one after another.
    Join(Vec<Wire>),
    /// These lanes, each with the sign minus if it says so.
    Pick(Wire, Vec<(usize, bool)>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Node {
    pub ring: Ring,
    pub count: usize,
    pub shape: Shape,
    pub op: Op,
    /// The round after whose reply the points stand.
    pub ready: usize,
}

/// A sum of products of packed wires, lane by lane, and a linear part. In a star (x, s, p), s has runs of p lanes with
/// equal slots or with lanes, and x has sets of as many lanes as s, or s is as long as x and has the same sets. Lane t of
/// a set is the sum over runs l and places i of x[l][i + t] s[l][i], with indices modulo p and the sign minus where they
/// wrap.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    /// Pairs of factors.
    pub products: Vec<(Wire, Wire)>,
    /// The linear part.
    pub linear: Option<Wire>,
    /// A star, with the lanes of one set or of all sets in s. A form with a star has no other part.
    pub star: Option<Star>,
}

/// See Form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Star {
    /// The left factors.
    pub x: Wire,
    /// The right factors.
    pub s: Wire,
    /// The period p, 128 or 256.
    pub period: usize,
    /// The runs of a set.
    pub runs: usize,
}

/// Where value v = 4 s + b (slot s, lane b; v = s on residues) of lane t of a form with count lanes goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    /// To lane t mod 4 of single wire (v count + t) / 4.
    Rows,
    /// To the plain single wire v count + t.
    Plain,
    /// To lane b of single wire s count + t.
    Slots,
    /// To wire v count + t, with equal slots.
    Equal,
    /// All values of lane t are equal, and value 0 alone is sent. It goes to wire t, plain and single or with equal
    /// slots, and the rows of all values read this wire.
    Same(Shape),
    /// The form is one single wire. Its lane b goes to wire b count + t, with equal slots.
    Load,
    /// To slot s of the wire b count + t, which is plain.
    Packed,
    /// To a whole wire of the wider ring, with 1 or 8 values in a slot: coordinate t mod per of slot s of the wire
    /// (b count + t) / per, where coordinate i of y is Tr(z^i y). All other digits are uniform plus a shift
    /// that the coordinator picks, slot by slot.
    Coordinates(usize),
    /// The form is one plain single wire. Lane t goes to coordinate t mod 8 of wire t / 8 of the wider ring, which has
    /// one element in all slots on the digits of the value. Above them the coordinator may shift each slot.
    Level,
}

impl To {
    /// Whether the masks lie in the wider ring.
    pub(crate) fn wide(self) -> bool {
        matches!(self, To::Coordinates(_) | To::Level)
    }

    /// Whether all values of a lane are equal.
    fn same(self) -> bool {
        matches!(self, To::Same(_))
    }

    /// Whether it takes a form over this ring with count lanes.
    fn takes(self, ring: Ring, count: usize) -> bool {
        match self {
            To::Rows => ring != Ring::Q && count.is_multiple_of(4),
            To::Slots | To::Packed => ring != Ring::Q,
            To::Coordinates(per) => {
                ring.wider().is_some() && (per == 1 || per == 8) && count.is_multiple_of(per)
            }
            To::Level => ring.wider().is_some() && count.is_multiple_of(8),
            To::Same(shape) => shape == Shape::OnePlain || shape == Shape::Equal,
            _ => true,
        }
    }

    /// The shape and the count of the new wires.
    fn gives(self, terms: &Terms, ring: Ring, count: usize) -> (Shape, usize) {
        let (slots, values) = (terms.slots, terms.values(ring));
        match self {
            To::Rows => (Shape::OneLanes, values * count / 4),
            To::Plain => (Shape::OnePlain, values * count),
            To::Slots => (Shape::OneLanes, slots * count),
            To::Equal => (Shape::Equal, values * count),
            To::Same(shape) => (shape, count),
            To::Load => (Shape::Equal, ring.lanes() * count),
            To::Packed => (Shape::Plain, 4 * count),
            To::Coordinates(per) => (Shape::Whole, 4 * count / per.max(1)),
            To::Level => (Shape::Level, count / 8),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A kept place by elements on a bundle, or by values under drawn masks.
    Gate(Words),
    /// A lift modulo 2^m: rho, whether it has a form, and by elements the zero cover of its square. The words of rho
    /// then hold the cover of the form.
    Lift { m: usize, rho: Wire, formed: bool, words: Words, zero: Option<Words>, iota: Wire },
    /// A kept place by values, from all holders, under these masks.
    Values(To, Words),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Step {
    pub round: usize,
    pub kind: Kind,
    /// The ring of the place. A lift has its form over bits, and a wide place its new wire in the wider ring.
    pub ring: Ring,
    /// The lanes of the form.
    pub count: usize,
    pub form: Form,
    /// The new wire, or the root.
    pub out: Wire,
}

/// What the check draws for a ring, and its levels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Test {
    pub ring: Ring,
    /// The blind of the test of form.
    pub form: Wire,
    /// The rest, if the ring has rows.
    pub rows: Option<Rows>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Rows {
    /// The block counts.
    pub blocks: Vec<usize>,
    pub x0: Wire,
    pub y0: Wire,
    /// For each level the masks of its 2 b - 2 nodes: node i + 1 lies in slot i mod kappa of whole value i / kappa.
    pub masks: Vec<Wire>,
    pub beta: Wire,
    pub last: Wire,
    /// The whole zero covers of Open.
    pub cover: Words,
}

/// The sums of a test of form in a ring with no row.
pub(crate) const SUMS: usize = 32;

/// A finished program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub(crate) terms: Terms,
    pub(crate) nodes: Vec<Node>,
    pub(crate) steps: Vec<Step>,
    /// Each code in use, with the count of its words.
    pub(crate) pools: Vec<(Code, usize)>,
    /// The last round r_0 of the program.
    pub(crate) last: usize,
    pub(crate) tests: Vec<Test>,
    /// Whether wires are dealt on keys of three.
    pub(crate) groups: bool,
    pub(crate) values: bool,
}

/// The result of a lift.
#[derive(Clone, Copy, Debug)]
pub struct Lifted {
    /// The bit, over bits.
    pub bit: Wire,
    /// iota and rho - rho_1, whose product is the lifted value modulo 2^m.
    pub(crate) factors: (Wire, Wire),
    /// n - m, the digits of the ring that the product does not fix.
    pub(crate) loose: usize,
}

impl Lifted {
    /// The two factors of the lifted value, for one product of a kept form. None unless the lift fills its ring.
    pub fn factors(&self) -> Option<(Wire, Wire)> {
        if self.loose == 0 { Some(self.factors) } else { None }
    }
}

/// n - m, and under 64 also where the lift is refused.
fn loose(ring: Ring, m: usize) -> usize {
    ring.bits().saturating_sub(m).min(63)
}

/// A program in work. All its programs are sealed. A call that breaks a rule marks it as refused.
pub struct Program {
    plan: Plan,
    refused: bool,
}

impl Program {
    /// An empty program.
    pub fn new(terms: &Terms) -> Program {
        let plan = Plan {
            terms: *terms,
            nodes: Vec::new(),
            steps: Vec::new(),
            pools: Vec::new(),
            last: 2,
            tests: Vec::new(),
            groups: false,
            values: false,
        };
        Program { plan, refused: !terms.valid() }
    }

    fn need(&mut self, good: bool) {
        self.refused |= !good;
    }

    fn node(&mut self, ring: Ring, count: usize, shape: Shape, op: Op, ready: usize) -> Wire {
        self.need(count > 0);
        self.plan.nodes.push(Node { ring, count, shape, op, ready });
        Wire(self.plan.nodes.len() - 1)
    }

    /// The node of a wire. A wire that this program lacks, rho or rho_1 of a lift, or none, marks it as refused.
    fn at(&mut self, w: Option<Wire>) -> Node {
        match w {
            Some(w) if w.0 < self.plan.nodes.len() => {
                self.refused |= !self.plan.open(w);
                self.plan.nodes[w.0].clone()
            }
            _ => {
                self.refused = true;
                Node { ring: Ring::Bit, count: 1, shape: Shape::Lanes, op: Op::Given, ready: 0 }
            }
        }
    }

    fn words(&mut self, code: Code, count: usize) -> Words {
        let mut pool = 0;
        while pool < self.plan.pools.len() && self.plan.pools[pool].0 != code {
            pool += 1;
        }
        if pool == self.plan.pools.len() {
            self.plan.pools.push((code, 0));
        }
        self.plan.pools[pool].1 += count;
        Words { pool, at: self.plan.pools[pool].1 - count }
    }

    fn admits(&self, ring: Ring, shape: Shape) -> bool {
        match shape {
            _ if ring == Ring::Huge => shape == Shape::Whole,
            Shape::Level => false,
            Shape::Plain => ring != Ring::Q,
            Shape::Low(k) => ring == Ring::Q && k >= 1 && k <= self.plan.terms.slots,
            Shape::OneTrace => ring != Ring::Q,
            _ => true,
        }
    }

    /// Deals pooled wires on keys of three if M > degree + 3: not small pools, nor Plain, Level or Huge ones.
    pub fn on_groups(&mut self) {
        self.plan.groups = true;
    }

    /// Sends gates and lifts by values, which pays on few slots. It comes before all places.
    pub fn by_values(&mut self) {
        self.need(self.plan.steps.is_empty());
        self.plan.values = true;
    }

    /// The lanes of a vector.
    pub fn count(&self, w: Wire) -> usize {
        if w.0 < self.plan.nodes.len() { self.plan.nodes[w.0].count } else { 1 }
    }

    /// Drawn wires.
    pub fn source(&mut self, ring: Ring, shape: Shape, count: usize) -> Wire {
        self.need(self.admits(ring, shape));
        let words = self.words(Code::Source(ring, shape), count);
        self.node(ring, count, shape, Op::Drawn(words), 1)
    }

    /// Lasting wires, whose points the caller gives.
    pub fn given(&mut self, ring: Ring, shape: Shape, count: usize) -> Wire {
        let good = self.admits(ring, shape) && ring != Ring::Huge;
        self.need(good);
        self.node(ring, count, shape, Op::Given, 0)
    }

    /// Wires with lanes or equal slots. Each is the sum of f + 1 wires whose values their dealers choose, plus a value of
    /// the domain that the coordinator may add. So it is a mask and no input.
    pub fn chosen(&mut self, ring: Ring, shape: Shape, count: usize, run: usize) -> Wire {
        let good = shape.laned() && run > 0 && self.plan.terms.slots > 1;
        self.need(good);
        self.need(ring != Ring::Huge);
        self.node(ring, count, shape, Op::Chosen(run), 1)
    }

    /// A sum of one or more vectors with lanes or equal slots, with public factors and a constant.
    pub fn sum(&mut self, parts: &[(Wire, u64)], constant: u64) -> Wire {
        let head = if parts.is_empty() { None } else { Some(parts[0].0) };
        let (first, mut ready, mut shape) = (self.at(head), 0, Shape::Equal);
        let most = if first.ring == Ring::Q { mldsa::Q as u64 - 1 } else { u64::MAX };
        self.need(constant <= most);
        for i in 0..parts.len() {
            let node = self.at(Some(parts[i].0));
            ready = ready.max(node.ready);
            shape = if node.shape == Shape::Equal { shape } else { Shape::Lanes };
            let good = node.ring == first.ring && node.count == first.count && parts[i].1 <= most;
            self.need(good & node.shape.laned());
        }
        self.node(first.ring, first.count, shape, Op::Sum(parts.to_vec(), constant), ready)
    }

    /// The lanes from..from + count.
    pub fn part(&mut self, w: Wire, from: usize, count: usize) -> Wire {
        let node = self.at(Some(w));
        let good = from <= node.count && count <= node.count - from;
        self.need(good);
        self.node(node.ring, count, node.shape, Op::Part(w, from), node.ready)
    }

    /// Vectors of one ring and shape, one after another.
    pub fn join(&mut self, parts: &[Wire]) -> Wire {
        let head = if parts.is_empty() { None } else { Some(parts[0]) };
        let (first, mut ready, mut count) = (self.at(head), 0, 0);
        for i in 0..parts.len() {
            let node = self.at(Some(parts[i]));
            (ready, count) = (ready.max(node.ready), count + node.count);
            let good = node.ring == first.ring && node.shape == first.shape;
            self.need(good);
        }
        self.node(first.ring, count, first.shape, Op::Join(parts.to_vec()), ready)
    }

    /// These lanes of a vector with lanes or equal slots, each with the sign minus if it says so.
    pub fn pick(&mut self, w: Wire, lanes: Vec<(usize, bool)>) -> Wire {
        let node = self.at(Some(w));
        for i in 0..lanes.len() {
            self.need(lanes[i].0 < node.count);
        }
        self.need(node.shape.laned());
        self.node(node.ring, lanes.len(), node.shape, Op::Pick(w, lanes), node.ready)
    }

    /// Ring, lanes and round of a form, whose wires have equal slots if the place asks it.
    fn read(&mut self, form: &Form, equal: bool) -> (Ring, usize, usize) {
        let mut all = Vec::new();
        for i in 0..form.products.len() {
            all.extend_from_slice(&[form.products[i].0, form.products[i].1]);
        }
        if let Some(w) = form.linear {
            all.push(w);
        }
        if let Some(star) = form.star {
            let (x, s, set) = (self.count(star.x), self.count(star.s), star.period.saturating_mul(star.runs));
            let sizes = set > 0 && x.is_multiple_of(set) && (s == set || s == x);
            let good = all.is_empty() && sizes && (star.period == 128 || star.period == 256);
            self.need(good);
            let ring = self.at(Some(star.x)).ring;
            self.need(ring != Ring::Q);
            all.extend_from_slice(&[star.x, star.s]);
        }
        self.need(!all.is_empty());
        let (mut ring, mut count, mut ready) = (Ring::Bit, 1, 1);
        for i in 0..all.len() {
            let node = self.at(Some(all[i]));
            let same = i == 0 || (node.ring == ring && (node.count == count || form.star.is_some()));
            let good = same && (node.shape == Shape::Equal || (node.shape == Shape::Lanes && !equal));
            (ring, count, ready) = (node.ring, node.count, ready.max(node.ready));
            self.need(good);
        }
        if let Some(star) = form.star {
            count = self.count(star.x) / star.runs.max(1);
        }
        (ring, count, ready + 1)
    }

    fn step(&mut self, round: usize, kind: Kind, ring: Ring, count: usize, form: Form, out: Wire) {
        self.plan.last = self.plan.last.max(round);
        self.plan.steps.push(Step { round, kind, ring, count, form, out });
    }

    /// A gate: a kept place by elements, or by values under drawn masks after by_values.
    pub fn keep(&mut self, form: Form) -> Wire {
        let (ring, count, round) = self.read(&form, false);
        self.need(form.star.is_none());
        let code = if self.plan.values { Code::Source(ring, Shape::Lanes) } else { Code::Gate(ring) };
        let words = self.words(code, count);
        let out = self.node(ring, count, Shape::Lanes, Op::Kept(self.plan.steps.len()), round);
        self.step(round, Kind::Gate(words), ring, count, form, out);
        out
    }

    /// Ring, lanes and round of a form that is one single wire.
    fn single(&mut self, form: &Form, to: To) -> (Ring, usize, usize) {
        let node = self.at(form.linear);
        let shape = if node.ring == Ring::Q || to == To::Level { Shape::OnePlain } else { Shape::OneLanes };
        let good = form.products.is_empty() && form.star.is_none() && node.shape == shape;
        self.need(good);
        (node.ring, node.count, node.ready.max(1) + 1)
    }

    /// A kept place by values.
    pub fn keep_values(&mut self, form: Form, to: To) -> Wire {
        let loads = to == To::Load || to == To::Level;
        let (ring, count, round) = if loads { self.single(&form, to) } else { self.read(&form, to.same()) };
        self.need(to.takes(ring, count));
        let (shape, wires) = to.gives(&self.plan.terms, ring, count);
        let held = if to.wide() { ring.wider().unwrap_or(ring) } else { ring };
        let words = self.words(Code::Source(held, shape), wires);
        let out = self.node(held, wires, shape, Op::Kept(self.plan.steps.len()), round);
        if to.wide() {
            self.cast(out);
        }
        self.step(round, Kind::Values(to, words), ring, count, form, out);
        out
    }

    /// The image of a whole vector in the next narrower ring. After a place under wide masks it is the next vector.
    pub fn cast(&mut self, w: Wire) -> Wire {
        let node = self.at(Some(w));
        let wide = node.ring == Ring::Wide || node.ring == Ring::Huge;
        let whole = node.shape == Shape::Whole || node.shape == Shape::Level;
        self.need(wide & whole);
        let ring = if node.ring == Ring::Huge { Ring::Wide } else { Ring::Small };
        self.node(ring, node.count, node.shape, Op::Cast(w), node.ready)
    }

    /// rho - rho_1.
    fn less(&mut self, ring: Ring, count: usize, (rho, root): (Wire, Wire), round: usize) -> Wire {
        self.node(ring, count, Shape::Lanes, Op::Sum([(rho, 1), (root, u64::MAX)].to_vec(), 0), round)
    }

    /// A lift modulo 2^m of the bits of a form, or of count fresh bits if there is none.
    pub fn lift(&mut self, ring: Ring, m: usize, form: Option<Form>, count: usize) -> Lifted {
        let good = (ring == Ring::Small || ring == Ring::Wide) && m >= 1 && m <= ring.bits();
        self.need(good);
        let (mut round, formed, at) = (2, form.is_some(), self.plan.steps.len());
        if let Some(form) = &form {
            let read = self.read(form, false);
            let good = read.0 == Ring::Bit && read.1 == count && form.star.is_none();
            self.need(good);
            round = read.2;
        }
        let code =
            if formed && !self.plan.values { Code::Lift(ring) } else { Code::Source(ring, Shape::Lanes) };
        let words = self.words(code, count);
        let rho = self.node(ring, count, Shape::Lanes, Op::Drawn(words), 1);
        let zero = if self.plan.values { None } else { Some(self.words(Code::Zero(ring, false), count)) };
        let root = self.node(ring, count, Shape::Lanes, Op::Root(at), round);
        let iota = self.node(ring, count, Shape::Lanes, Op::Iota(at), round);
        self.step(
            round,
            Kind::Lift { m, rho, formed, words, zero, iota },
            ring,
            count,
            form.unwrap_or_default(),
            root,
        );
        let gap = self.less(ring, count, (rho, root), round);
        let bit = self.node(Ring::Bit, count, Shape::Lanes, Op::Parity(gap), round);
        Lifted { bit, factors: (iota, gap), loose: loose(ring, m) }
    }

    /// The two factors of weight times a lifted value, for one product of a kept form. The weight must be a multiple of
    /// 2^(n - m), since the coordinator picks the digits of the product from m on. The value must come from this program.
    pub fn weighed(&mut self, value: Lifted, weight: u64) -> (Wire, Wire) {
        self.need(weight & ((1 << value.loose) - 1) == 0);
        (value.factors.0, self.sum(&[(value.factors.1, weight)], 0))
    }

    /// Adds what the check draws. Order if a rule was broken.
    pub fn finish(mut self) -> Result<Plan, Abort> {
        if self.refused || self.plan.steps.is_empty() {
            return Err(Abort::Order);
        }
        for r in 0..RINGS.len() {
            if self.uses(RINGS[r]) {
                self.test(RINGS[r]);
            }
        }
        if self.uses(Ring::Huge) {
            let form = self.source(Ring::Huge, Shape::Whole, SUMS);
            self.plan.tests.push(Test { ring: Ring::Huge, form, rows: None });
        }
        Ok(self.plan)
    }

    /// Whether a vector lies in this ring.
    fn uses(&self, ring: Ring) -> bool {
        let mut used = false;
        for i in 0..self.plan.nodes.len() {
            used |= self.plan.nodes[i].ring == ring;
        }
        used
    }

    /// Adds what the check draws for a ring in use.
    fn test(&mut self, ring: Ring) {
        if ring == Ring::Wide && self.masks_only() {
            let form = self.source(ring, Shape::Whole, SUMS);
            self.plan.tests.push(Test { ring, form, rows: None });
        } else {
            self.rows(ring);
        }
    }

    /// The same for a ring with rows.
    fn rows(&mut self, ring: Ring) {
        let (degree, blocks) = (ring.degree(), crate::check::blocks(&self.plan, ring));
        let (whole, slots, mut masks) = (degree / ring.planes(), self.plan.terms.slots, Vec::new());
        let (x0, y0) = (self.source(ring, Shape::Whole, degree), self.source(ring, Shape::Whole, degree));
        for l in 0..blocks.len() {
            masks.push(self.source(ring, Shape::Whole, whole * (2 * blocks[l] - 2).div_ceil(slots)));
        }
        let (beta, last) =
            (self.source(ring, Shape::Equal, degree), self.source(ring, Shape::OneWhole, whole));
        let cover = self.words(Code::Zero(ring, true), degree);
        let form = self.source(ring, Shape::Whole, whole);
        let rows = Some(Rows { blocks, x0, y0, masks, beta, last, cover });
        self.plan.tests.push(Test { ring, form, rows });
    }

    /// Whether the ring modulo 2^64 holds whole wires under a narrower place and nothing that needs a row.
    fn masks_only(&self) -> bool {
        let (mut wide, mut good) = (false, true);
        for i in 0..self.plan.steps.len() {
            let step = &self.plan.steps[i];
            wide |= step.ring == Ring::Small && self.plan.nodes[step.out.0].ring == Ring::Wide;
            good &= step.ring != Ring::Wide;
        }
        for i in 0..self.plan.nodes.len() {
            let node = &self.plan.nodes[i];
            let kept = node.shape == Shape::Level && matches!(node.op, Op::Kept(_));
            good &= node.ring != Ring::Wide || node.shape == Shape::Whole || kept;
        }
        wide && good
    }
}

/// Whether holder j deals lane i of chosen wires with runs of this length: f + 1 holders in a circle do.
pub fn deals(terms: &Terms, run: usize, i: usize, j: usize) -> bool {
    (j + terms.n - i / run.max(1) * (terms.f + 1) % terms.n) % terms.n <= terms.f
}

fn number(out: &mut Vec<u8>, x: usize) {
    out.extend_from_slice(&(x as u64).to_le_bytes());
}

fn numbers(out: &mut Vec<u8>, x: &[usize]) {
    for i in 0..x.len() {
        number(out, x[i]);
    }
}

impl Shape {
    fn number(self) -> usize {
        match self {
            Shape::Lanes => 0,
            Shape::Whole => 1,
            Shape::Equal => 2,
            Shape::OneLanes => 3,
            Shape::OneWhole => 4,
            Shape::OnePlain => 5,
            Shape::OneTrace => 6,
            Shape::Low(k) => 7 + k,
            Shape::Plain => 300,
            Shape::Level => 301,
        }
    }
}

impl Node {
    fn put(&self, out: &mut Vec<u8>) {
        numbers(out, &[self.ring as usize, self.count, self.shape.number()]);
        match &self.op {
            Op::Drawn(words) => numbers(out, &[0, words.pool]),
            Op::Given => number(out, 1),
            Op::Chosen(run) => numbers(out, &[2, *run]),
            Op::Kept(step) => numbers(out, &[3, *step]),
            Op::Root(step) => numbers(out, &[4, *step]),
            Op::Iota(step) => numbers(out, &[5, *step]),
            Op::Parity(w) => numbers(out, &[6, w.0]),
            Op::Cast(w) => numbers(out, &[11, w.0]),
            Op::Part(w, from) => numbers(out, &[7, w.0, *from]),
            Op::Sum(parts, constant) => {
                numbers(out, &[8, parts.len()]);
                out.extend_from_slice(&constant.to_le_bytes());
                for i in 0..parts.len() {
                    number(out, parts[i].0.0);
                    out.extend_from_slice(&parts[i].1.to_le_bytes());
                }
            }
            Op::Join(parts) => {
                numbers(out, &[9, parts.len()]);
                for i in 0..parts.len() {
                    number(out, parts[i].0);
                }
            }
            Op::Pick(w, lanes) => {
                numbers(out, &[10, w.0]);
                for i in 0..lanes.len() {
                    number(out, 2 * lanes[i].0 + lanes[i].1 as usize);
                }
            }
        }
    }
}

impl Step {
    fn put(&self, out: &mut Vec<u8>) {
        match &self.kind {
            Kind::Gate(_) => numbers(out, &[0, 0]),
            Kind::Lift { m, formed, .. } => numbers(out, &[1 + *formed as usize, *m]),
            Kind::Values(To::Rows, _) => numbers(out, &[3, 0]),
            Kind::Values(To::Plain, _) => numbers(out, &[3, 1]),
            Kind::Values(To::Slots, _) => numbers(out, &[3, 2]),
            Kind::Values(To::Equal, _) => numbers(out, &[3, 3]),
            Kind::Values(To::Same(_), _) => numbers(out, &[3, 4]),
            Kind::Values(To::Load, _) => numbers(out, &[3, 5]),
            Kind::Values(To::Packed, _) => numbers(out, &[3, 6]),
            Kind::Values(To::Level, _) => numbers(out, &[3, 7]),
            Kind::Values(To::Coordinates(per), _) => numbers(out, &[3, 8 + *per]),
        }
        number(out, self.form.products.len());
        for i in 0..self.form.products.len() {
            numbers(out, &[self.form.products[i].0.0, self.form.products[i].1.0]);
        }
        number(out, if let Some(w) = self.form.linear { w.0 + 1 } else { 0 });
        match self.form.star {
            Some(star) => numbers(out, &[star.period, star.runs, star.x.0, star.s.0]),
            None => number(out, 0),
        }
    }
}

impl Plan {
    /// The digest of all calls.
    pub fn digest(&self) -> Digest {
        let mut out = self.terms.encode();
        numbers(&mut out, &[self.groups as usize + 2 * self.values as usize, self.nodes.len()]);
        for i in 0..self.nodes.len() {
            self.nodes[i].put(&mut out);
        }
        for i in 0..self.steps.len() {
            self.steps[i].put(&mut out);
        }
        hash::digest("large-engine/plan", &[&out])
    }

    /// The terms.
    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    /// Whether vector i is the root of a lift.
    fn root(&self, i: usize) -> bool {
        i < self.nodes.len() && matches!(self.nodes[i].op, Op::Root(_))
    }

    /// The first vector that the check draws, or the count of all vectors if it has drawn none.
    fn supply(&self) -> usize {
        if self.tests.is_empty() {
            return self.nodes.len();
        }
        match &self.tests[0].rows {
            Some(rows) => rows.x0.0,
            None => self.tests[0].form.0,
        }
    }

    /// Whether a caller may read this vector. It may not read rho or rho_1 of a lift, which stand side by side, nor a
    /// wire of the check. Numbers of another program can name these, and the factors of a lift, which this test lets pass.
    pub(crate) fn open(&self, w: Wire) -> bool {
        w.0 < self.nodes.len() && w.0 < self.supply() && !self.root(w.0) && !self.root(w.0 + 1)
    }

    /// The levels of the check: the most of any ring.
    pub(crate) fn levels(&self) -> usize {
        let mut out = 0;
        for i in 0..self.tests.len() {
            if let Some(rows) = &self.tests[i].rows {
                out = out.max(rows.blocks.len());
            }
        }
        out
    }

    /// The messages that a party sends: Deal, the program, notes, levels, the second echo, Form, Blind and the last list.
    pub fn rounds(&self) -> usize {
        self.last + 1 + self.levels() + 4
    }
}
