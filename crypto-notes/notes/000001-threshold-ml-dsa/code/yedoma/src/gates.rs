//! What the binary circuits ask of a program, and the small circuits that all others use.
use seed_engine::Set;
use seed_engine::keys::Terms;
use seed_engine::program::Dot;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Picks;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::View;
use seed_engine::program::Wire;

#[cfg(any(test, feature = "lab"))]
pub mod clear;

/// One side of a dot, as View in the engine.
#[derive(Clone, Copy)]
pub struct Side<W> {
    /// The vector.
    pub wire: W,
    /// The first entry.
    pub start: isize,
    /// The distance between two rows or columns.
    pub row: isize,
    /// The distance between two terms.
    pub step: isize,
}

/// The sizes of a dot, as in the engine.
#[derive(Clone, Copy)]
pub struct Sizes {
    /// Lanes of an entry.
    pub outer: usize,
    /// Rows.
    pub rows: usize,
    /// Columns.
    pub cols: usize,
    /// Terms of each sum.
    pub inner: usize,
}

/// A program on vectors of bits. Tests run the circuits on bits in the clear.
pub trait Gates {
    /// A vector of bits.
    type Wire: Copy;
    /// A public vector of bits.
    type Shown;
    /// The lanes of a vector.
    fn count(&self, a: Self::Wire) -> usize;
    /// The round after which a vector stands.
    fn ready(&self, a: Self::Wire) -> usize;
    /// a + b.
    fn xor(&mut self, a: Self::Wire, b: Self::Wire) -> Self::Wire;
    /// 1 + a.
    fn not(&mut self, a: Self::Wire) -> Self::Wire;
    /// a times public bits.
    fn and(&mut self, a: Self::Wire, p: Self::Shown) -> Self::Wire;
    /// Zeros.
    fn zeros(&mut self, count: usize) -> Self::Wire;
    /// Runs of lanes (vector, first lane, count), one after another.
    fn concat(&mut self, parts: &[(Self::Wire, usize, usize)]) -> Self::Wire;
    /// A kept sum of products and a linear part.
    fn keep(&mut self, products: Vec<(Self::Wire, Self::Wire)>, linear: Option<Self::Wire>) -> Self::Wire;
    /// The same, for a digit of w_1, whose lanes may also be held in other slots.
    fn keep_top(&mut self, products: Vec<(Self::Wire, Self::Wire)>, linear: Option<Self::Wire>)
    -> Self::Wire;
    /// A kept dot.
    fn dot(&mut self, left: Side<Self::Wire>, right: Side<Self::Wire>, sizes: Sizes) -> Self::Wire;
    /// Opens a vector after round after.
    fn open(&mut self, a: Self::Wire, after: usize) -> Self::Shown;
}

/// A program of the engine, with its panels.
pub struct Builder {
    /// The program.
    pub program: Program,
    /// The preparers, who send all kept places.
    pub preparers: Set,
    /// The size of a panel that opens a vector: f + 1, or all preparers on slots.
    pub narrow: usize,
    /// The turn of the next such panel.
    pub turn: usize,
    /// The fixed lists, which a party gives after Join.
    pub lists: Vec<(Picks, Vec<u32>)>,
    /// The present slot.
    pub slot: usize,
    slots: usize,
    /// Runs of lanes (first lane, count) that cover the digits of w_1. Run s is also held in slot s, and a run past the
    /// last slot in no other.
    pub runs: Vec<(usize, usize)>,
    /// For each digit of w_1 so far, run s in slot s.
    pub tops: Vec<Vec<Wire>>,
    /// The guards of a sealed program on one slot, who open short vectors.
    #[cfg(feature = "sealed")]
    pub guards: Set,
}

impl Builder {
    /// An empty program, in which residues follow the slot.
    pub fn new(terms: &Terms, parties: Parties) -> Builder {
        let (mut program, preparers) = (Program::new(terms, parties), parties.preparers);
        let narrow = if terms.slots > 1 { preparers.count_ones() as usize } else { terms.f + 1 };
        program.follow();
        let (lists, runs, tops) = (Vec::new(), Vec::new(), Vec::new());
        Builder {
            program,
            preparers,
            narrow,
            turn: 0,
            lists,
            slot: 0,
            slots: terms.slots,
            runs,
            tops,
            #[cfg(feature = "sealed")]
            guards: 0,
        }
    }

    /// Turns to a slot.
    pub fn turn_to(&mut self, slot: usize) {
        self.program.turn_to(slot);
        self.slot = slot;
    }

    fn cut(&mut self, a: Wire, (from, len): (usize, usize)) -> Wire {
        if len == self.program.count(a) { a } else { self.program.concat(&[(a, from, len)]) }
    }

    /// A form on one run of lanes.
    fn cut_form(&mut self, products: &[(Wire, Wire)], linear: Option<Wire>, run: (usize, usize)) -> Form {
        let mut form = Form { products: Vec::new(), linear: None, star: None };
        for i in 0..products.len() {
            let left = self.cut(products[i].0, run);
            let right = self.cut(products[i].1, run);
            form.products.push((left, right));
        }
        if let Some(a) = linear {
            form.linear = Some(self.cut(a, run));
        }
        form
    }

    /// Keeps the form of run s. It gives the wire in the present slot and the one in slot s, which may be the same.
    fn keep_run(&mut self, form: Form, s: usize) -> (Wire, Wire) {
        if s == self.slot || s >= self.slots {
            let kept = self.program.keep(form, self.preparers, 0);
            (kept, kept)
        } else {
            let both = self.program.keep_in(form, self.preparers, 0, 1 << s);
            (both[0], both[both.len() - 1])
        }
    }

    /// A list of lanes that the program fixes.
    pub fn fixed(&mut self, lanes: Vec<u32>) -> Picks {
        let out = self.program.picks(lanes.len(), 0);
        self.lists.push((out, lanes));
        out
    }

    /// The next panel in turn.
    pub fn panel(&mut self) -> Set {
        self.turn += self.narrow;
        crate::profile::panel(self.preparers, self.turn - self.narrow, self.narrow)
    }
}

fn view(side: Side<Wire>) -> View {
    View { wire: side.wire, start: side.start, row: side.row, step: side.step }
}

impl Gates for Builder {
    type Wire = Wire;
    type Shown = Public;

    fn count(&self, a: Wire) -> usize {
        self.program.count(a)
    }

    fn ready(&self, a: Wire) -> usize {
        self.program.ready(a)
    }

    fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        self.program.xor(a, b)
    }

    fn not(&mut self, a: Wire) -> Wire {
        self.program.not(a)
    }

    fn and(&mut self, a: Wire, p: Public) -> Wire {
        self.program.and(a, p)
    }

    fn zeros(&mut self, count: usize) -> Wire {
        self.program.zeros(count)
    }

    fn concat(&mut self, parts: &[(Wire, usize, usize)]) -> Wire {
        self.program.concat(parts)
    }

    fn keep(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        self.program.keep(Form { products, linear, star: None }, self.preparers, 0)
    }

    fn keep_top(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        let (mut here, mut there) = (Vec::new(), Vec::new());
        for s in 0..self.runs.len() {
            let run = self.runs[s];
            let form = self.cut_form(&products, linear, run);
            let (first, last) = self.keep_run(form, s);
            here.push((first, 0, run.1));
            there.push(last);
            self.program.output(last);
        }
        self.tops.push(there);
        if here.len() == 1 { here[0].0 } else { self.program.concat(&here) }
    }

    fn dot(&mut self, left: Side<Wire>, right: Side<Wire>, s: Sizes) -> Wire {
        let (outer, rows, cols, inner) = (s.outer, s.rows, s.cols, s.inner);
        self.program.keep_dot(
            Dot { left: view(left), right: view(right), outer, rows, cols, inner },
            self.preparers,
            0,
        )
    }

    fn open(&mut self, a: Wire, after: usize) -> Public {
        let panel = self.panel();
        #[cfg(feature = "sealed")]
        let panel = if self.guards != 0 && self.count(a) <= 64 * self.narrow * self.narrow {
            self.guards
        } else {
            panel
        };
        self.program.open(Form::linear(a), panel, after)
    }
}

/// A vector of bits, or a constant.
#[derive(Clone, Copy)]
pub enum Bit<W> {
    /// Zeros.
    Zero,
    /// Ones.
    One,
    /// A vector.
    Is(W),
}

/// Ones or zeros.
fn constant<W>(one: bool) -> Bit<W> {
    if one { Bit::One } else { Bit::Zero }
}

/// The round after which it stands.
pub fn ready<C: Gates>(c: &C, a: Bit<C::Wire>) -> usize {
    if let Bit::Is(w) = a { c.ready(w) } else { 0 }
}

/// The vector itself, or count zeros or ones.
pub fn wire<C: Gates>(c: &mut C, a: Bit<C::Wire>, count: usize) -> C::Wire {
    match a {
        Bit::Is(w) => w,
        Bit::Zero => c.zeros(count),
        Bit::One => {
            let zeros = c.zeros(count);
            c.not(zeros)
        }
    }
}

/// The same for a list.
pub fn wires<C: Gates>(c: &mut C, digits: &[Bit<C::Wire>], count: usize) -> Vec<C::Wire> {
    let mut out = Vec::with_capacity(digits.len());
    for i in 0..digits.len() {
        out.push(wire(c, digits[i], count));
    }
    out
}

/// Adds a vector to a sum. Constants are left out.
fn joins<C: Gates>(c: &mut C, sum: Option<C::Wire>, a: Bit<C::Wire>) -> Option<C::Wire> {
    match a {
        Bit::Is(w) => match sum {
            Some(x) => Some(c.xor(x, w)),
            None => Some(w),
        },
        _ => sum,
    }
}

/// The sum of a list.
pub fn xor<C: Gates>(c: &mut C, list: &[Bit<C::Wire>]) -> Bit<C::Wire> {
    let (mut sum, mut flip) = (None, false);
    for i in 0..list.len() {
        let a = list[i];
        sum = joins(c, sum, a);
        flip ^= matches!(a, Bit::One);
    }
    match sum {
        Some(w) if flip => Bit::Is(c.not(w)),
        Some(w) => Bit::Is(w),
        None if flip => Bit::One,
        None => Bit::Zero,
    }
}

/// 1 + a.
pub fn no<C: Gates>(c: &mut C, a: Bit<C::Wire>) -> Bit<C::Wire> {
    xor(c, &[a, Bit::One])
}

/// Lists a b as a product of vectors, or as linear if a factor is one.
fn term<W: Copy>(a: Bit<W>, b: Bit<W>, plain: &mut Vec<Bit<W>>, products: &mut Vec<(W, W)>) {
    match a {
        Bit::Zero => {}
        Bit::One => plain.push(b),
        Bit::Is(x) => match b {
            Bit::Zero => {}
            Bit::One => plain.push(a),
            Bit::Is(y) => products.push((x, y)),
        },
    }
}

/// The linear parts and the products of vectors.
#[allow(clippy::type_complexity)]
fn terms<W: Copy>(pairs: &[(Bit<W>, Bit<W>)], linear: &[Bit<W>]) -> (Vec<Bit<W>>, Vec<(W, W)>) {
    let (mut plain, mut products) = (linear.to_vec(), Vec::new());
    for i in 0..pairs.len() {
        term(pairs[i].0, pairs[i].1, &mut plain, &mut products);
    }
    (plain, products)
}

/// A sum of products and of a list. Products with a constant are linear, and a sum with no product left is free.
#[allow(clippy::type_complexity)]
pub fn place<C: Gates>(
    c: &mut C,
    pairs: &[(Bit<C::Wire>, Bit<C::Wire>)],
    linear: &[Bit<C::Wire>],
) -> Bit<C::Wire> {
    let (plain, products) = terms(pairs, linear);
    let sum = xor(c, &plain);
    if products.is_empty() {
        return sum;
    }
    match sum {
        Bit::Is(w) => Bit::Is(c.keep(products, Some(w))),
        Bit::Zero => Bit::Is(c.keep(products, None)),
        Bit::One => {
            let kept = c.keep(products, None);
            Bit::Is(c.not(kept))
        }
    }
}

/// a b.
pub fn mul<C: Gates>(c: &mut C, a: Bit<C::Wire>, b: Bit<C::Wire>) -> Bit<C::Wire> {
    place(c, &[(a, b)], &[])
}

/// Takes out the first of the vectors that stand first.
fn first<C: Gates>(c: &C, list: &mut Vec<Bit<C::Wire>>) -> Bit<C::Wire> {
    let mut at = 0;
    for i in 1..list.len() {
        if ready(c, list[i]) < ready(c, list[at]) {
            at = i;
        }
    }
    list.remove(at)
}

/// The product of a list, where the two that stand first meet first.
pub fn every<C: Gates>(c: &mut C, list: &[Bit<C::Wire>]) -> Bit<C::Wire> {
    let mut left = list.to_vec();
    while left.len() > 1 {
        let (a, b) = (first(c, &mut left), first(c, &mut left));
        left.push(mul(c, a, b));
    }
    if left.is_empty() { Bit::One } else { left[0] }
}

/// Whether all bits of a list agree.
pub fn equal<C: Gates>(c: &mut C, list: &[Bit<C::Wire>]) -> Bit<C::Wire> {
    let mut same = Vec::new();
    for i in 1..list.len() {
        same.push(xor(c, &[list[i - 1], list[i], Bit::One]));
    }
    every(c, &same)
}

/// How an addition treats its top.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Top {
    /// The carry into the top digit is one place for its whole column.
    Joined,
    /// One carry reaches the top digit, by ordinary adders.
    Whole,
    /// The carries out of the top digit are kept one by one.
    Spilled,
}

/// A digit, and the carries out of its column.
type Column<W> = (Bit<W>, Vec<Bit<W>>);

/// The vectors of column i, and the count of its ones.
fn sift<W: Copy>(columns: &[Vec<Bit<W>>], i: usize) -> (Vec<Bit<W>>, usize) {
    let (mut live, mut ones) = (Vec::new(), 0);
    let count = if i < columns.len() { columns[i].len() } else { 0 };
    for k in 0..count {
        let a = columns[i][k];
        match a {
            Bit::Zero => {}
            Bit::One => ones += 1,
            Bit::Is(_) => live.push(a),
        }
    }
    (live, ones)
}

/// Takes out the first vector, or gives the constant if none is left.
fn next<C: Gates>(c: &C, list: &mut Vec<Bit<C::Wire>>, constant: Bit<C::Wire>) -> Bit<C::Wire> {
    if list.is_empty() { constant } else { first(c, list) }
}

/// The column below the top, whose size members give one carry.
fn joined<C: Gates>(c: &mut C, mut here: Vec<Bit<C::Wire>>, size: usize) -> Column<C::Wire> {
    let (mut run, mut pairs) = (Bit::Zero, Vec::new());
    for _ in 0..size {
        let x = next(c, &mut here, Bit::One);
        pairs.push((x, run));
        run = xor(c, &[run, x]);
    }
    let carry = place(c, &pairs, &[]);
    (run, vec![carry])
}

/// One adder on a column with two or more vectors. It tells whether the constant one is left.
fn adder<C: Gates>(c: &mut C, here: &mut Vec<Bit<C::Wire>>, up: &mut Vec<Bit<C::Wire>>, one: bool) -> bool {
    let (x, y) = (first(c, here), first(c, here));
    let left_over = one && !here.is_empty();
    let z = next(c, here, constant(one));
    let (left, right) = (xor(c, &[x, z]), xor(c, &[y, z]));
    up.push(place(c, &[(left, right)], &[z]));
    here.push(xor(c, &[left, y]));
    left_over
}

/// A column by ordinary adders.
fn adders<C: Gates>(c: &mut C, mut here: Vec<Bit<C::Wire>>, mut one: bool) -> Column<C::Wire> {
    let mut up = Vec::new();
    while here.len() > 1 {
        one = adder(c, &mut here, &mut up, one);
    }
    if here.is_empty() {
        (constant(one), up)
    } else if one {
        up.push(here[0]);
        (no(c, here[0]), up)
    } else {
        (here[0], up)
    }
}

/// One column, where left counts it and those above it.
fn column<C: Gates>(
    c: &mut C,
    mut here: Vec<Bit<C::Wire>>,
    one: bool,
    left: usize,
    top: Top,
) -> Column<C::Wire> {
    let size = here.len() + one as usize;
    if left == 1 && top != Top::Spilled {
        assert!(top != Top::Whole || size <= 2);
        here.push(constant(one));
        (xor(c, &here), Vec::new())
    } else if left == 2 && top == Top::Joined && size > 3 {
        joined(c, here, size)
    } else {
        adders(c, here, one)
    }
}

/// Adds column i at the weight 2^i, modulo 2^width. It gives the digits and the spilled carries.
#[allow(clippy::type_complexity)]
pub fn add<C: Gates>(
    c: &mut C,
    columns: &[Vec<Bit<C::Wire>>],
    width: usize,
    top: Top,
) -> (Vec<Bit<C::Wire>>, Vec<Bit<C::Wire>>) {
    let (mut out, mut up, mut ones) = (Vec::new(), Vec::new(), 0);
    for i in 0..width {
        let (mut here, count) = sift(columns, i);
        here.extend_from_slice(&up);
        ones = ones / 2 + count;
        let (digit, carries) = column(c, here, ones % 2 == 1, width - i, top);
        out.push(digit);
        up = carries;
    }
    for _ in 0..ones / 2 {
        up.push(Bit::One);
    }
    (out, up)
}

/// The entries with the low part a, for a from 1 on.
fn crossed<C: Gates>(c: &mut C, out: &mut [Bit<C::Wire>], a: usize, halves: &Halves<C::Wire>) {
    let (x, size) = (halves.low[a], halves.low.len());
    let mut column = vec![mul(c, halves.root, x)];
    for b in 1..halves.high.len() {
        let entry = mul(c, x, halves.high[b]);
        out[b * size + a] = entry;
        column.push(entry);
    }
    out[a] = xor(c, &column);
}

/// The tables of the low and of the high bits, where only the second one has the factor root.
struct Halves<W> {
    low: Vec<Bit<W>>,
    high: Vec<Bit<W>>,
    root: Bit<W>,
}

/// The table of all bits.
fn cross<C: Gates>(c: &mut C, halves: &Halves<C::Wire>) -> Vec<Bit<C::Wire>> {
    let size = halves.low.len();
    let mut out = vec![Bit::Zero; size * halves.high.len()];
    for a in 1..size {
        crossed(c, &mut out, a, halves);
    }
    for b in 0..halves.high.len() {
        out[b * size] = halves.high[b];
        out[b * size] = xor(c, &out[b * size..(b + 1) * size]);
    }
    out
}

/// root times [bits = k] for all k, by halves.
pub fn onehot<C: Gates>(c: &mut C, bits: &[Bit<C::Wire>], root: Bit<C::Wire>) -> Vec<Bit<C::Wire>> {
    if bits.is_empty() {
        return vec![root];
    }
    if bits.len() == 1 {
        let x = mul(c, root, bits[0]);
        return vec![xor(c, &[root, x]), x];
    }
    let half = bits.len() / 2;
    let (low, high) = (onehot(c, &bits[..half], Bit::One), onehot(c, &bits[half..], root));
    cross(c, &Halves { low, high, root })
}
