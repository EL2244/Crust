//! Codes, information sets, the dealing, the mix and slices.
#[cfg(all(test, feature = "lab"))]
#[path = "supply/tests/hiding.rs"]
mod hiding;

use crate::Abort;
use crate::base::Base;
use crate::base::Bit;
use crate::base::Data;
use crate::base::Held;
use crate::base::Matrix;
use crate::base::Planes;
use crate::base::Q;
use crate::base::Ring;
use crate::base::on_any;
use crate::base::seen;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::huge;
use crate::points;
use crate::points::Element;
use crate::points::Terms;
use crate::program::Code;
use crate::program::Shape;
use crate::rule;
use crate::text::Text;
use crate::wedge;
use mldsa::keccak::Stream;
use seed_engine::small::Small as Field;

/// What a polynomial of a word is, and what is free in its slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A wire with its slots in the domain.
    Wire(Shape),
    /// A wire with given values in its slots.
    Aimed(Shape),
    /// A cover whose slots lie in the kernel of out, beside given values, or are zero if it is whole.
    Zero(bool),
    /// The wire of a gate, whose slots read the point of the cover at the last holder.
    Gate,
}

/// The columns of a polynomial. Holders stand in a circle from a start on. The points of the first ones are free, and
/// extra columns of the others fix what is free in the slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Frame {
    pub kind: Kind,
    pub start: usize,
    pub free: usize,
    /// Rank among the others, and coordinate. At a gate the last rank names the cover.
    pub extra: Vec<(usize, usize)>,
    /// For each of the others one bit for each coordinate that is no extra column.
    pub left: Vec<u8>,
}

/// The field of the points modulo 2, with logarithms of its public elements.
struct Logs {
    log: [usize; 256],
    exp: [u8; 255],
}

impl Logs {
    fn new() -> Logs {
        let (e, mut out, mut x) = (Field::of(16), Logs { log: [0; 256], exp: [0; 255] }, 1u8);
        for i in 0..255 {
            (out.exp[i], out.log[x as usize]) = (x, i);
            x ^= e.double(x);
        }
        out
    }

    fn mul(&self, a: u8, b: u8) -> u8 {
        if a == 0 || b == 0 { 0 } else { self.exp[(self.log[a as usize] + self.log[b as usize]) % 255] }
    }

    /// The logarithm of the product of x - n over the nodes n other than x.
    fn product(&self, nodes: &[u8], x: u8) -> usize {
        let mut out = 0;
        for i in 0..nodes.len() {
            out += self.log[(nodes[i] ^ x) as usize];
        }
        out % 255
    }

    /// The point at x of the polynomial with these elements in its slots and zeros at the other nodes.
    fn value(&self, below: &[usize], unknown: &[(usize, Element)], x: u8, above: usize) -> u8 {
        let mut out = 0;
        for k in 0..unknown.len() {
            let s = unknown[k].0;
            let weight = self.exp[(above + 510 - self.log[(x ^ s as u8) as usize] - below[s]) % 255];
            out ^= self.mul(weight, byte(&unknown[k].1));
        }
        out
    }

    /// The rows of the eight columns at x on the first count unknowns, or those of the cover of a gate.
    fn rows(
        &self,
        (nodes, below): (&[u8], &[usize]),
        unknowns: &[Vec<(usize, Element)>],
        (x, cover): (u8, bool),
        count: usize,
    ) -> Vec<Vec<u64>> {
        let (above, mut out) = (self.product(nodes, x), vec![vec![0u64; unknowns.len().div_ceil(64)]; 8]);
        for u in 0..count {
            let mut value = self.value(below, &unknowns[u], x, above);
            if cover {
                value = 1 << u;
            }
            for c in 0..8 {
                out[c][u / 64] |= (value as u64 >> c & 1) << (u % 64);
            }
        }
        out
    }
}

fn byte(a: &Element) -> u8 {
    let mut out = 0;
    for c in 0..8 {
        out |= ((a[c] & 1) as u8) << c;
    }
    out
}

fn unit(c: usize) -> Element {
    let mut out = [0; 8];
    out[c] = 1;
    out
}

/// in of out.
fn aim<B: Base>(a: &Element) -> Element {
    let mut out = [0; 8];
    for b in 0..B::RING.lanes() {
        let (row, image, mut value) = (points::lane_out::<B>(b), points::lane_in::<B>(b), 0);
        for c in 0..B::RING.planes() {
            value = B::add(value, B::mul(row[c], a[c]));
        }
        for c in 0..B::RING.planes() {
            out[c] = B::add(out[c], B::mul(value, image[c]));
        }
    }
    out
}

/// in of each lane.
fn images<B: Base>() -> Vec<Element> {
    let mut out = Vec::new();
    for b in 0..B::RING.lanes() {
        out.push(points::lane_in::<B>(b));
    }
    out
}

fn units(w: usize) -> Vec<Element> {
    let mut out = Vec::new();
    for c in 0..w {
        out.push(unit(c));
    }
    out
}

/// A basis of what one slot may hold.
fn basis<B: Base>(kind: Kind) -> Vec<Element> {
    let (w, mut out) = (B::RING.planes(), Vec::new());
    match kind {
        Kind::Wire(Shape::Lanes | Shape::OneLanes) | Kind::Aimed(Shape::Lanes | Shape::OneLanes) => {
            out = images::<B>();
        }
        Kind::Wire(Shape::OneTrace) => {
            let t = points::traces::<B>();
            for c in 0..w {
                let mut x = unit(c);
                x[5] = B::neg(B::mul(t[c], B::inverse(t[5])));
                if c != 5 {
                    out.push(x);
                }
            }
        }
        Kind::Wire(Shape::Whole | Shape::OneWhole) => out = units(w),
        Kind::Zero(false) => {
            for c in 0..if w == 1 { 0 } else { KERNEL.len() } {
                out.push(points::sub::<B>(&unit(KERNEL[c]), &aim::<B>(&unit(KERNEL[c]))));
            }
        }
        Kind::Zero(true) | Kind::Gate => {}
        _ => out.push(unit(0)),
    }
    out
}

/// The coordinates c whose e_c - in(out(e_c)) span the kernel of out.
const KERNEL: [usize; 4] = [1, 2, 4, 5];

impl Kind {
    /// The slots of the polynomial.
    pub fn slots(self, terms: &Terms) -> usize {
        match self {
            Kind::Wire(shape) | Kind::Aimed(shape) if shape.single() => 1,
            _ => terms.slots,
        }
    }

    /// What is free in the slots: for each unknown the slots that it enters, with its elements there. last holds the
    /// weights of the last holder at the slots.
    pub fn unknowns<B: Base>(self, terms: &Terms, last: &[Element]) -> Vec<Vec<(usize, Element)>> {
        let (each, mut out) = (basis::<B>(self), Vec::new());
        let slots = if let Kind::Wire(Shape::Low(k)) = self { k } else { self.slots(terms) };
        if matches!(self, Kind::Gate | Kind::Wire(Shape::Equal | Shape::Level)) {
            for c in 0..if self == Kind::Wire(Shape::Equal) { 1 } else { B::RING.planes() } {
                let mut all = Vec::with_capacity(slots);
                for s in 0..slots {
                    let gate = self == Kind::Gate;
                    all.push((
                        s,
                        if gate { aim::<B>(&points::mul::<B>(&last[s], &unit(c))) } else { unit(c) },
                    ));
                }
                out.push(all);
            }
        } else if !matches!(self, Kind::Aimed(_)) {
            for s in 0..slots {
                for i in 0..each.len() {
                    out.push(vec![(s, each[i])]);
                }
            }
        }
        out
    }
}

/// The weights of one holder at all slots, in interpolation from all holders.
pub(crate) fn weights<B: Base>(terms: &Terms, j: usize) -> Vec<Element> {
    let (mut below, mut out) = (points::constant(1), Vec::with_capacity(terms.slots));
    for l in 0..terms.n {
        if l != j {
            below = points::mul::<B>(&below, &points::sub::<B>(&terms.point::<B>(j), &terms.point::<B>(l)));
        }
    }
    below = points::inverse::<B>(&below);
    for s in 0..terms.slots {
        let mut above = below;
        for l in 0..terms.n {
            if l != j {
                above =
                    points::mul::<B>(&above, &points::sub::<B>(&terms.slot::<B>(s), &terms.point::<B>(l)));
            }
        }
        out.push(above);
    }
    out
}

/// The rows out of these weights of one holder: value 4 s + b of the term of a point.
pub(crate) fn reader<B: Base>(terms: &Terms, weights: &[Element]) -> Matrix {
    let (w, lanes, all) =
        (B::RING.planes(), B::RING.lanes(), points::expand::<B>(weights, weights.len() / terms.slots));
    let mut out = Matrix::new(terms.slots * lanes, all.cols);
    for v in 0..out.rows {
        let row = points::lane_out::<B>(v % lanes);
        for c in 0..w {
            for k in 0..all.cols {
                let at = v * all.cols + k;
                out.at[at] = B::add(out.at[at], B::mul(row[c], all.at[(v / lanes * w + c) * all.cols + k]));
            }
        }
    }
    out
}

/// Adds a row to a basis in echelon form, if it is independent.
pub(crate) fn independent(base: &mut Vec<(usize, Vec<u64>)>, mut row: Vec<u64>) -> bool {
    for i in 0..base.len() {
        if (row[base[i].0 / 64] >> (base[i].0 % 64)) & 1 == 1 {
            for k in 0..row.len() {
                row[k] ^= base[i].1[k];
            }
        }
    }
    let mut k = 0;
    while k < row.len() && row[k] == 0 {
        k += 1;
    }
    if k == row.len() {
        return false;
    }
    base.push((64 * k + row[k].trailing_zeros() as usize, row));
    true
}

/// The point of the polynomial modulo q with these values in its slots and zeros at the other nodes.
fn residue(nodes: &[Element], at: &[Element], unknown: &[(usize, Element)]) -> u64 {
    let (weights, mut out) = (points::lagrange::<Q>(nodes, at), 0);
    for k in 0..unknown.len() {
        out = Q::add(out, Q::mul(weights[unknown[k].0][0], unknown[k].1[0]));
    }
    out
}

impl Frame {
    /// The holder with this place in the circle.
    pub fn holder(&self, terms: &Terms, place: usize) -> usize {
        (self.start + place) % terms.n
    }

    /// The rank of a holder among those whose points are not free.
    pub fn rank(&self, terms: &Terms, j: usize) -> Option<usize> {
        ((j + terms.n - self.start) % terms.n).checked_sub(self.free)
    }

    /// Adds the slices of a holder on its left columns to len lanes of x.
    fn take<B: Base>(
        &self,
        (terms, me): (&Terms, usize),
        (from, len): (usize, usize),
        text: &mut Text,
        x: &mut Planes<B>,
    ) -> Result<(), Abort> {
        let (Some(rank), mut good) = (self.rank(terms, me), Ok(())) else { return Ok(()) };
        for c in 0..x.planes {
            if good.is_ok() && (self.left[rank] >> c) & 1 == 1 {
                good = text.take::<B>(x.plane_mut(c), from, len, B::RING.bits());
            }
        }
        good
    }

    fn nodes<B: Base>(&self, terms: &Terms) -> (Vec<Element>, Vec<Element>) {
        let (mut nodes, mut rest) = (Vec::new(), Vec::new());
        for s in 0..self.kind.slots(terms) {
            nodes.push(terms.slot::<B>(s));
        }
        for i in 0..terms.n {
            let point = terms.point::<B>(self.holder(terms, i));
            if i < self.free { nodes.push(point) } else { rest.push(point) }
        }
        (nodes, rest)
    }

    /// The frame from a start on. Extra columns are the first ones that are independent modulo 2 or q.
    pub fn new(terms: &Terms, ring: Ring, kind: Kind, start: usize) -> Frame {
        let free = if let Kind::Zero(_) = kind { terms.n - terms.slots } else { terms.f };
        let (rest, all) = (terms.n - free, ((1u16 << ring.planes()) - 1) as u8);
        let mut out = Frame { kind, start, free, extra: Vec::new(), left: vec![all; rest] };
        if ring == Ring::Q {
            out.pick_residues(terms)
        } else {
            out.pick_bits(terms)
        }
        for i in 0..out.extra.len() {
            out.left[out.extra[i].0] &= !(1 << out.extra[i].1);
        }
        out
    }

    fn pick_residues(&mut self, terms: &Terms) {
        let last = if self.kind == Kind::Gate {
            weights::<Q>(terms, self.holder(terms, terms.n - 1))
        } else {
            Vec::new()
        };
        let (unknowns, (nodes, rest)) = (self.kind.unknowns::<Q>(terms, &last), self.nodes::<Q>(terms));
        for i in 0..rest.len() {
            let tested = unknowns.len() == 1 && i + 1 < rest.len() && self.extra.is_empty();
            let sum = if tested { residue(&nodes, &rest[i..i + 1], &unknowns[0]) } else { 1 };
            if sum != 0 && self.extra.len() < unknowns.len() {
                self.extra.push((i, 0));
            }
        }
    }

    /// The weights of the last holder at the slots modulo 2, at a gate.
    fn last_bits(&self, terms: &Terms, logs: &Logs, p: u8) -> Vec<Element> {
        let (mut all, mut last) = (Vec::new(), Vec::new());
        for j in 0..terms.n {
            all.push(byte(&terms.point::<Bit>(j)));
        }
        for s in 0..terms.slots {
            let log =
                logs.product(&all, s as u8) + 510 - logs.log[(p ^ s as u8) as usize] - logs.product(&all, p);
            last.push(points::digits(logs.exp[log % 255] as usize));
        }
        last
    }

    fn pick_bits(&mut self, terms: &Terms) {
        let (logs, (long, rest), mut nodes) = (Logs::new(), self.nodes::<Bit>(terms), Vec::new());
        let mut last = Vec::new();
        if self.kind == Kind::Gate {
            last = self.last_bits(terms, &logs, byte(&rest[rest.len() - 1]));
        }
        let (unknowns, mut base, mut below) =
            (self.kind.unknowns::<Bit>(terms, &last), Vec::new(), Vec::new());
        for i in 0..long.len() {
            nodes.push(byte(&long[i]));
        }
        for s in 0..self.kind.slots(terms) {
            below.push(logs.product(&nodes, s as u8));
        }
        let whole = matches!(self.kind, Kind::Wire(Shape::Whole | Shape::OneWhole));
        for i in 0..rest.len() {
            let (x, d, cover) =
                (byte(&rest[i]), unknowns.len(), self.kind == Kind::Gate && i + 1 == rest.len());
            let count = if self.extra.len() < d && !whole { d } else { 0 };
            let mut rows = logs.rows((&nodes, &below), &unknowns, (x, cover), count);
            for c in 0..8 {
                let row = core::mem::take(&mut rows[c]);
                if self.extra.len() < d && (whole || independent(&mut base, row)) {
                    self.extra.push((i, c));
                }
            }
        }
    }
}

/// The maps that complete a word from its information set.
pub(crate) struct Fit {
    pub frame: Frame,
    /// From the free points, from given values and from the unknowns to the points of the others.
    from_free: Matrix,
    from_values: Matrix,
    from_unknowns: Matrix,
    /// From the extra columns to the unknowns.
    solve: Matrix,
}

/// The points of the others that each entry of a list gives, one column for each entry.
fn columns<B: Base>(
    all: &[Element],
    (rest, nodes): (usize, usize),
    list: &[Vec<(usize, Element)>],
) -> Matrix {
    let w = B::RING.planes();
    let mut out = Matrix::new(rest * w, list.len());
    for i in 0..rest * list.len() {
        let (r, u) = (i / list.len(), i % list.len());
        for k in 0..list[u].len() {
            let term = points::mul::<B>(&all[r * nodes + list[u][k].0], &list[u][k].1);
            for c in 0..w {
                let at = (r * w + c) * out.cols + u;
                out.at[at] = B::add(out.at[at], term[c]);
            }
        }
    }
    out
}

impl Fit {
    pub fn new<B: Base>(terms: &Terms, kind: Kind, start: usize) -> Fit {
        let (frame, w) = (Frame::new(terms, B::RING, kind, start), B::RING.planes());
        if B::RING == Ring::Huge {
            return Fit::huge(terms, frame);
        }
        let (nodes, rest) = frame.nodes::<B>(terms);
        let (all, slots, mut free) = (points::lagrange::<B>(&nodes, &rest), kind.slots(terms), Vec::new());
        for i in 0..rest.len() {
            free.extend_from_slice(&all[i * nodes.len() + slots..(i + 1) * nodes.len()]);
        }
        let last = if kind == Kind::Gate {
            weights::<B>(terms, frame.holder(terms, terms.n - 1))
        } else {
            Vec::new()
        };
        let given = match kind {
            Kind::Aimed(shape) => Kind::Wire(shape).unknowns::<B>(terms, &last),
            Kind::Gate | Kind::Zero(false) => Kind::Wire(Shape::Lanes).unknowns::<B>(terms, &last),
            _ => Vec::new(),
        };
        let from_values = columns::<B>(&all, (rest.len(), nodes.len()), &given);
        let from_unknowns = columns::<B>(&all, (rest.len(), nodes.len()), &kind.unknowns::<B>(terms, &last));
        let mut square = Matrix::new(frame.extra.len(), frame.extra.len());
        for i in 0..square.rows {
            let (r, c) = frame.extra[i];
            if kind == Kind::Gate && r + 1 == rest.len() {
                square.at[i * square.cols + c] = 1;
            } else {
                square.at[i * square.cols..(i + 1) * square.cols]
                    .copy_from_slice(from_unknowns.row(r * w + c));
            }
        }
        let solve = square.inverse::<B>().expect("an information set");
        Fit { from_free: points::expand::<B>(&free, frame.free), frame, from_values, from_unknowns, solve }
    }

    /// The same modulo 2^128, for whole wires.
    fn huge(terms: &Terms, frame: Frame) -> Fit {
        let ((nodes, rest), slots) = (frame.nodes::<Bit>(terms), terms.slots);
        let (all, mut free) = (huge::lagrange(&nodes, &rest), Vec::new());
        for i in 0..rest.len() {
            free.extend_from_slice(&all[i * nodes.len() + slots..(i + 1) * nodes.len()]);
        }
        let (given, shape) = match frame.kind {
            Kind::Aimed(shape) => (true, shape),
            Kind::Wire(shape) => (false, shape),
            _ => (false, Shape::Whole),
        };
        let list = Kind::Wire(shape).unknowns::<Bit>(terms, &[]);
        let (d, mut map) = (list.len(), vec![0u128; 8 * rest.len() * list.len()]);
        for i in 0..rest.len() * d {
            let (r, u) = (i / d, i % d);
            for k in 0..list[u].len() {
                let term = huge::mul(&all[r * nodes.len() + list[u][k].0], &huge::big(&list[u][k].1));
                for c in 0..8 {
                    map[(r * 8 + c) * d + u] = map[(r * 8 + c) * d + u].wrapping_add(term[c]);
                }
            }
        }
        let mut square = Vec::with_capacity(d * frame.extra.len());
        for i in 0..frame.extra.len() {
            square.extend_from_slice(&map[(8 * frame.extra[i].0 + frame.extra[i].1) * d..][..d]);
        }
        let (map, none) = (huge::matrix(&map, d), Matrix::new(8 * rest.len(), 0));
        let solve = huge::matrix(&huge::invert(&square, frame.extra.len()), frame.extra.len());
        let (from_values, from_unknowns) = if given { (map, none) } else { (none, map) };
        Fit { from_free: huge::expand(&free, frame.free), frame, from_values, from_unknowns, solve }
    }

    /// The points of the others on the word that has these values and meets x on the information set, and its
    /// unknowns. x holds the columns of all holders, or zeros if it is missing.
    fn complete<B: Base>(
        &self,
        terms: &Terms,
        x: Option<&Planes<B>>,
        values: Option<&Planes<B>>,
        count: usize,
    ) -> (Planes<B>, Planes<B>) {
        let (w, mut word) = (B::RING.planes(), Planes::new(self.from_free.rows, count));
        let mut gap = Planes::<B>::new(self.solve.rows, count);
        if let Some(values) = values {
            self.from_values.apply(values, &mut word);
        }
        if let Some(x) = x {
            let mut free = Planes::<B>::new(self.from_free.cols, count);
            for k in 0..free.planes {
                free.plane_mut(k).copy_from_slice(x.plane(self.frame.holder(terms, k / w) * w + k % w));
            }
            self.from_free.apply(&free, &mut word);
            for i in 0..gap.planes {
                let (r, c) = self.frame.extra[i];
                let j = self.frame.holder(terms, self.frame.free + r);
                gap.plane_mut(i).copy_from_slice(x.plane(j * w + c));
                if self.frame.kind != Kind::Gate || r + 1 < self.frame.left.len() {
                    B::add_scaled(gap.plane_mut(i), word.plane(r * w + c), B::neg(1));
                }
            }
        }
        let unknowns = self.solve.times(&gap);
        self.from_unknowns.apply(&unknowns, &mut word);
        (word, unknowns)
    }

    /// Subtracts x on the left columns.
    fn less<B: Base>(&self, terms: &Terms, word: &mut Planes<B>, x: &Planes<B>) {
        let w = B::RING.planes();
        for i in 0..word.planes {
            let j = self.frame.holder(terms, self.frame.free + i / w);
            if (self.frame.left[i / w] >> (i % w)) & 1 == 1 {
                B::add_scaled(word.plane_mut(i), x.plane(j * w + i % w), B::neg(1));
            }
        }
    }

    /// Appends word less x on the left columns of each holder, and gives the unknowns.
    fn slices<B: Base>(
        &self,
        terms: &Terms,
        x: Option<&Planes<B>>,
        values: Option<&Planes<B>>,
        count: usize,
        out: &mut [Text],
    ) -> Planes<B> {
        let (w, (mut word, unknowns)) = (B::RING.planes(), self.complete(terms, x, values, count));
        if let Some(x) = x {
            self.less(terms, &mut word, x);
        }
        for i in 0..word.planes {
            let j = self.frame.holder(terms, self.frame.free + i / w);
            if (self.frame.left[i / w] >> (i % w)) & 1 == 1 {
                out[j].put::<B>(word.plane(i), count, B::RING.bits());
            }
        }
        unknowns
    }
}

/// The fits that a party or the coordinator has built.
#[derive(Default)]
pub(crate) struct Fits(Vec<(Ring, Fit)>);

impl Fits {
    fn holds(&self, at: usize, ring: Ring, kind: Kind, start: usize) -> bool {
        self.0[at].0 == ring && self.0[at].1.frame.kind == kind && self.0[at].1.frame.start == start
    }

    /// The place of the fit, which it builds if it is missing.
    pub fn of<B: Base>(&mut self, terms: &Terms, kind: Kind, start: usize) -> usize {
        let mut at = 0;
        while at < self.0.len() && !self.holds(at, B::RING, kind, start) {
            at += 1;
        }
        if at == self.0.len() {
            self.0.push((B::RING, Fit::new::<B>(terms, kind, start)));
        }
        at
    }
}

/// The parts of the words of a code. The cover of a gate has no frame, since all its columns are free.
pub(crate) fn parts(code: Code) -> Vec<(Ring, Option<Kind>)> {
    match code {
        Code::Source(ring, shape) => vec![(ring, Some(Kind::Wire(shape)))],
        Code::Gate(ring) => vec![(ring, Some(Kind::Gate)), (ring, None)],
        Code::Zero(ring, whole) => vec![(ring, Some(Kind::Zero(whole)))],
        Code::Lift(ring) => {
            vec![(ring, Some(Kind::Wire(Shape::Lanes))), (Ring::Bit, Some(Kind::Zero(false)))]
        }
    }
}

/// The groups G that a pool of count words takes. Each dealer deals w G words.
pub(crate) fn groups(terms: &Terms, ring: Ring, count: usize) -> usize {
    count.div_ceil((terms.n - terms.f) * ring.planes())
}

/// The dealers of a pool: one for each w rows of the mix that its words read, and f more.
fn dealers(terms: &Terms, ring: Ring, count: usize) -> usize {
    count.div_ceil(groups(terms, ring, count) * ring.planes()) + terms.f
}

/// The first dealer of a pool. The dealers of the pools of a ring follow each other in a circle, from a holder on that the
/// name of the batch picks.
pub(crate) fn first(terms: &Terms, rid: &Digest, pools: &[(Code, usize)], pool: usize) -> usize {
    let mut out = rid[0] as usize;
    for i in 0..pool {
        if ring(pools[i].0) == ring(pools[pool].0) {
            out += dealers(terms, ring(pools[i].0), pools[i].1);
        }
    }
    out % terms.n
}

/// 1 / (a - b).
fn reciprocal(ring: Ring, a: usize, b: usize) -> Element {
    if ring == Ring::Q {
        points::constant(Q::inverse(Q::add(a as u64, Q::neg(b as u64))))
    } else {
        points::digits(Field::of(16).inverse((a ^ b) as u8) as usize)
    }
}

/// The part V of the mix, on the words of the last f dealers.
fn cauchy<B: Base>(terms: &Terms, rows: usize, without: u64) -> Matrix {
    let (outputs, w, mut all) = (terms.n - terms.f, B::RING.planes(), Vec::new());
    for i in 0..rows.div_ceil(w) * terms.f {
        let (a, b) = (i / terms.f, outputs + i % terms.f);
        all.push(reciprocal(B::RING, a, b));
        if a == 0 && rule::off(without, rule::MIX) {
            all[i] = [0; 8];
        }
    }
    let mut out = if B::RING == Ring::Q {
        points::expand::<Q>(&all, terms.f)
    } else {
        points::expand::<Bit>(&all, terms.f)
    };
    out.keep(rows);
    out
}

/// The words of all dealers for one part of a pool, before the mix. Plane w p + t holds word t of each group of the
/// dealer with rank p, column by column.
pub(crate) struct Dealt<B: Base> {
    head: Planes<B>,
    tail: Planes<B>,
    groups: usize,
    count: usize,
    first: usize,
}

impl<B: Base> Dealt<B> {
    pub fn new(terms: &Terms, columns: usize, (count, first): (usize, usize)) -> Dealt<B> {
        let (w, groups) = (B::RING.planes(), groups(terms, B::RING, count));
        let head = Planes::new(count.div_ceil(groups), columns * groups);
        Dealt { head, tail: Planes::new(terms.f * w, columns * groups), groups, count, first }
    }

    /// The words of a dealer.
    pub fn words(&self) -> usize {
        B::RING.planes() * self.groups
    }

    /// Whether holder p deals.
    pub fn deals(&self, terms: &Terms, p: usize) -> bool {
        (p + terms.n - self.first) % terms.n < dealers(terms, B::RING, self.count)
    }

    /// The number of word t of dealer p, and that of the first word of the last f dealers.
    fn place(&self, terms: &Terms, p: usize, t: usize) -> (usize, usize) {
        let (w, rank) = (B::RING.planes(), (p + terms.n - self.first) % terms.n);
        (w * rank + t, w * (dealers(terms, B::RING, self.count) - terms.f))
    }

    /// Puts all columns of word t of dealer p, if a word of the pool reads it.
    fn put(&mut self, terms: &Terms, p: usize, t: usize, x: &[B::Word]) {
        let (at, head) = self.place(terms, p, t);
        if at >= head {
            self.tail.plane_mut(at - head).copy_from_slice(x);
        } else if at < self.head.planes {
            self.head.plane_mut(at).copy_from_slice(x);
        }
    }

    /// Adds one column of all words of a dealer.
    pub fn add(&mut self, terms: &Terms, p: usize, column: usize, x: &[B::Word]) {
        let g = self.groups;
        for t in 0..B::RING.planes() {
            let (at, head) = self.place(terms, p, t);
            if at >= head {
                B::add_lanes(self.tail.plane_mut(at - head), column * g, x, t * g, g);
            } else if at < self.head.planes {
                B::add_lanes(self.head.plane_mut(at), column * g, x, t * g, g);
            }
        }
    }

    /// Adds all columns.
    fn add_all(&mut self, terms: &Terms, p: usize, x: &Planes<B>) {
        for k in 0..x.planes {
            self.add(terms, p, k, x.plane(k));
        }
    }

    /// The columns of the words of the pool.
    pub fn mix(mut self, terms: &Terms, without: u64) -> Planes<B> {
        let (g, columns) = (self.groups, self.head.count / self.groups);
        cauchy::<B>(terms, self.head.planes, without).apply(&self.tail, &mut self.head);
        let mut out = Planes::new(columns, self.count);
        for c in 0..columns {
            for r in 0..self.head.planes {
                B::add_lanes(out.plane_mut(c), r * g, self.head.plane(r), c * g, g.min(self.count - r * g));
            }
        }
        out
    }
}

/// The streams of a batch at one party: toward each receiver, with the own key at the own place, and from each dealer.
pub(crate) struct Streams {
    pub to: Vec<Stream>,
    from: Vec<Stream>,
    /// Those of the keys of three, if the plan deals on them.
    pub groups: Vec<Stream>,
}

impl Streams {
    pub fn new((terms, me): (&Terms, usize), pairs: &[Key], own: &Key, rid: &Digest) -> Streams {
        let (mut to, mut from) = (Vec::with_capacity(pairs.len()), Vec::with_capacity(pairs.len()));
        for l in 0..pairs.len() {
            let key = if l == me { own } else { &pairs[l] };
            to.push(hash::prf(key, "large-engine/deal", &[rid, &terms.ends(me, l)]));
            from.push(hash::prf(key, "large-engine/deal", &[rid, &terms.ends(l, me)]));
        }
        Streams { to, from, groups: Vec::new() }
    }

    /// The values toward all holders for one part, by columns, and those from all other dealers.
    fn read<B: Base>(&mut self, terms: &Terms, me: usize, pool: (usize, usize)) -> (Planes<B>, Dealt<B>) {
        let (w, mut drafts) = (B::RING.planes(), Dealt::<B>::new(terms, B::RING.planes(), pool));
        let g = drafts.groups;
        let (mut sent, mut one) = (Planes::<B>::new(terms.n * w, w * g), Planes::<B>::new(1, w * g));
        for l in 0..terms.n {
            for t in 0..if drafts.deals(terms, me) { w } else { 0 } {
                B::draw(&mut self.to[l], &mut one.data, w * g, B::RING.bits());
                for c in 0..w {
                    B::add_lanes(sent.plane_mut(l * w + c), t * g, &one.data, c * g, g);
                }
            }
            for t in 0..if l != me && drafts.deals(terms, l) { w } else { 0 } {
                B::draw(&mut self.from[l], &mut one.data, w * g, B::RING.bits());
                drafts.put(terms, l, t, &one.data);
            }
        }
        (sent, drafts)
    }
}

/// Lists stream less word, and gives the drafts of the part with the unknowns.
fn list<B: Base>(
    terms: &Terms,
    me: usize,
    (sent, mut drafts): (Planes<B>, Dealt<B>),
    (kind, values): (Kind, Option<&Planes<B>>),
    out: &mut Text,
    without: u64,
) -> (Planes<B>, Planes<B>) {
    if !drafts.deals(terms, me) {
        let none = Planes::new(terms.values(B::RING), sent.count);
        return (drafts.mix(terms, without), none);
    }
    let (w, fit) = (B::RING.planes(), Fit::new::<B>(terms, kind, (me + 1) % terms.n));
    let (mut word, unknowns) = fit.complete(terms, Some(&sent), values, sent.count);
    let last = fit.frame.left.len() - 1;
    for c in 0..w {
        drafts.add(terms, me, c, word.plane(last * w + c));
    }
    for k in 0..last * w {
        if (fit.frame.left[k / w] >> (k % w)) & 1 == 1 {
            let (j, plane) = (fit.frame.holder(terms, fit.frame.free + k / w), word.plane_mut(k));
            B::add_scaled(plane, sent.plane(j * w + k % w), B::neg(1));
            let mut minus = Planes::<B>::new(1, sent.count);
            B::add_scaled(&mut minus.data, plane, B::neg(1));
            out.put_all(&minus, B::RING.bits());
        }
    }
    (drafts.mix(terms, without), unknowns)
}

/// All weights at all slots, in interpolation from all holders.
pub(crate) fn all_weights<B: Base>(terms: &Terms) -> Vec<Element> {
    let (mut nodes, mut slots) = (Vec::new(), Vec::new());
    for j in 0..terms.n {
        nodes.push(terms.point::<B>(j));
    }
    for s in 0..terms.slots {
        slots.push(terms.slot::<B>(s));
    }
    points::lagrange::<B>(&nodes, &slots)
}

/// The dealing of a pool whose wire takes the wedge.
fn on_groups<B: Held>(
    (terms, me): (&Terms, usize),
    streams: &mut Streams,
    (code, count): (Code, (usize, usize)),
    (kind, mut wire): (Kind, Dealt<B>),
    out: &mut Text,
    without: u64,
) -> Vec<Data> {
    let w = B::RING.planes();
    let slots = wedge::deal((terms, me), &mut streams.groups, (kind, &mut wire), out);
    let (mut unknowns, mut all) = (Planes::new(terms.values(B::RING), wire.words()), Vec::with_capacity(2));
    all.push(B::hold(wire.mix(terms, without)));
    if let Code::Gate(_) = code {
        let (mut cover, mut drafts) = streams.read::<B>(terms, me, count);
        if let Some(slots) = slots {
            let own = cover.rows(me * w, w);
            for c in 0..w {
                cover.plane_mut(me * w + c).fill(B::Word::default());
            }
            let values = reader::<B>(terms, &all_weights::<B>(terms)).times(&cover);
            unknowns = wedge::list((terms, me), (kind, slots), Some((&values, &own)), out);
            for c in 0..w {
                drafts.add(terms, me, c, unknowns.plane(c));
            }
        }
        all.push(B::hold(drafts.mix(terms, without)));
    } else if let Some(slots) = slots {
        unknowns = wedge::list((terms, me), (kind, slots), None, out);
    }
    if let Code::Lift(_) = code {
        let (second, values) = (streams.read::<Bit>(terms, me, count), parity(&unknowns));
        all.push(Data::Bit(list(terms, me, second, (Kind::Zero(false), Some(&values)), out, without).0));
    }
    all
}

/// The dealing of a pool on pair keys.
fn on_pairs<B: Held>(
    (terms, me): (&Terms, usize),
    streams: &mut Streams,
    (code, count): (Code, (usize, usize)),
    out: &mut Text,
    without: u64,
) -> Vec<Data> {
    let (w, mut first) = (B::RING.planes(), streams.read::<B>(terms, me, count));
    match code {
        Code::Source(_, shape) => {
            vec![B::hold(list(terms, me, first, (Kind::Wire(shape), None), out, without).0)]
        }
        Code::Zero(_, whole) => {
            vec![B::hold(list(terms, me, first, (Kind::Zero(whole), None), out, without).0)]
        }
        Code::Gate(_) => {
            let (mut cover, mut drafts) = streams.read::<B>(terms, me, count);
            for c in 0..w {
                first.0.plane_mut(me * w + c).copy_from_slice(cover.plane(me * w + c));
                cover.plane_mut(me * w + c).fill(B::Word::default());
            }
            let values = reader::<B>(terms, &all_weights::<B>(terms)).times(&cover);
            let (wire, own) = list(terms, me, first, (Kind::Gate, Some(&values)), out, without);
            for c in 0..if drafts.deals(terms, me) { w } else { 0 } {
                drafts.add(terms, me, c, own.plane(c));
            }
            vec![B::hold(wire), B::hold(drafts.mix(terms, without))]
        }
        Code::Lift(_) => {
            let (wire, values) = list(terms, me, first, (Kind::Wire(Shape::Lanes), None), out, without);
            let second = streams.read::<Bit>(terms, me, count);
            let cover = list(terms, me, second, (Kind::Zero(false), Some(&parity(&values))), out, without).0;
            vec![B::hold(wire), Data::Bit(cover)]
        }
    }
}

fn deal_on<B: Held>(
    terms: &Terms,
    me: usize,
    streams: &mut Streams,
    (code, count): (Code, (usize, usize)),
    out: &mut Text,
    without: u64,
) -> Vec<Data> {
    let (w, kind) = (B::RING.planes(), parts(code)[0].1.unwrap_or(Kind::Gate));
    let wire = Dealt::<B>::new(terms, w, count);
    if !streams.groups.is_empty() && B::RING != Ring::Huge && wedge::serves(terms, kind, wire.words()) {
        on_groups((terms, me), streams, (code, count), (kind, wire), out, without)
    } else {
        on_pairs::<B>((terms, me), streams, (code, count), out, without)
    }
}

/// The ring of the first part of a code.
pub(crate) fn ring(code: Code) -> Ring {
    parts(code)[0].0
}

/// Deals the words of a pool with this count and first dealer, appends the lists, and gives the own drafts of each part.
pub(crate) fn deal(
    terms: &Terms,
    me: usize,
    streams: &mut Streams,
    pool: (Code, (usize, usize)),
    out: &mut Text,
    without: u64,
) -> Vec<Data> {
    on_any!(ring(pool.0), B, deal_on::<B>(terms, me, streams, pool, out, without))
}

/// The runs of lanes that one holder deals, and their sum.
pub(crate) type Runs = (Vec<(usize, usize)>, usize);

/// Deals the own runs of a chosen vector with these values, appends the list, and gives the drafts. runs holds the runs
/// and the lanes of each dealer.
pub(crate) fn choose<B: Base>(
    (terms, me): (&Terms, usize),
    streams: &mut Streams,
    (shape, runs): (Shape, &[Runs]),
    values: &Planes<B>,
    out: &mut Text,
) -> Planes<B> {
    let (w, bits, mut drafts) =
        (B::RING.planes(), B::RING.bits(), Planes::<B>::new(B::RING.planes(), values.count));
    let (mut sent, mut own) =
        (Planes::<B>::new(terms.n * w, runs[me].1), Planes::<B>::new(values.planes, runs[me].1));
    for l in 0..terms.n {
        let mut got = Planes::<B>::new(w, runs[l].1);
        for c in 0..if l == me { 0 } else { w } {
            B::draw(&mut streams.to[l], sent.plane_mut(l * w + c), runs[me].1, bits);
            B::draw(&mut streams.from[l], got.plane_mut(c), runs[l].1, bits);
        }
        spread(&mut drafts, &got, &runs[l].0);
    }
    if sent.count > 0 {
        let (fit, mut at) = (Fit::new::<B>(terms, Kind::Aimed(shape), (me + 1) % terms.n), 0);
        for i in 0..runs[me].0.len() {
            own.add_at(at, &values.part(runs[me].0[i].0, runs[me].0[i].1));
            at += runs[me].0[i].1;
        }
        let word = fit.complete(terms, Some(&sent), Some(&own), sent.count).0;
        spread(&mut drafts, &word.rows(word.planes - w, w), &runs[me].0);
        for k in 0..word.planes - w {
            let mut gap = sent.rows(fit.frame.holder(terms, terms.f + k / w) * w + k % w, 1);
            B::add_scaled(&mut gap.data, word.plane(k), B::neg(1));
            out.put_all(&gap, bits);
        }
    }
    drafts
}

/// Adds the lanes of x, one run after another, at the places of the runs.
fn spread<B: Base>(to: &mut Planes<B>, x: &Planes<B>, runs: &[(usize, usize)]) {
    let mut at = 0;
    for i in 0..runs.len() {
        to.add_at(runs[i].0, &x.part(at, runs[i].1));
        at += runs[i].1;
    }
}

/// Adds the list of dealer p for a chosen vector to the corrections at all holders.
pub(crate) fn chosen<B: Base>(
    terms: &Terms,
    (p, runs): (usize, &Runs),
    text: &mut Text,
    to: &mut Planes<B>,
) -> Result<(), Abort> {
    let w = B::RING.planes();
    let (mut all, mut good) = (Planes::<B>::new(to.planes, runs.1), Ok(()));
    for k in 0..(terms.n - terms.f - 1) * w {
        let j = (p + 1 + terms.f + k / w) % terms.n;
        if good.is_ok() {
            good = text.take::<B>(all.plane_mut(j * w + k % w), 0, runs.1, B::RING.bits());
        }
    }
    good?;
    spread(to, &all, &runs.0);
    Ok(())
}

/// The values modulo 2.
pub(crate) fn parity<B: Base>(x: &Planes<B>) -> Planes<Bit> {
    let mut out = Planes::<Bit>::new(x.planes, x.count);
    for c in 0..x.planes {
        let (from, to) = (x.plane(c), out.plane_mut(c));
        for i in 0..x.count {
            Bit::put(to, i, B::get(from, i));
        }
    }
    out
}

/// The coordinator's work on the lists for one part of a pool. It keeps the corrections of a wire at all holders, and of
/// a cover only what read makes of them: the values, or the slots if it is whole.
pub(crate) struct Merge<B: Base> {
    kind: Kind,
    read: Option<Matrix>,
    /// Whether the part is dealt on keys of three. Then the corrections of the slots follow those of the holders.
    wedge: bool,
    dealt: Dealt<B>,
}

/// These columns of a matrix.
fn chosen_columns(read: &Matrix, columns: &[usize]) -> Matrix {
    let mut out = Matrix::new(read.rows, columns.len());
    for i in 0..out.at.len() {
        out.at[i] = read.row(i / out.cols)[columns[i % out.cols]];
    }
    out
}

impl<B: Held> Merge<B> {
    pub fn new(terms: &Terms, kind: Kind, count: (usize, usize), groups: bool) -> Merge<B> {
        let read = match kind {
            Kind::Zero(true) => Some(points::expand::<B>(&all_weights::<B>(terms), terms.n)),
            Kind::Zero(false) => Some(reader::<B>(terms, &all_weights::<B>(terms))),
            _ => None,
        };
        let w = B::RING.planes();
        let wedge = groups
            && B::RING != Ring::Huge
            && wedge::serves(terms, kind, w * self::groups(terms, B::RING, count.0));
        let points = terms.n + if wedge { kind.slots(terms) } else { 0 };
        let columns = if let Some(read) = &read { read.rows } else { points * w };
        Merge { kind, read, wedge, dealt: Dealt::new(terms, columns, count) }
    }

    /// Reads the list of dealer p.
    pub fn take(&mut self, terms: &Terms, p: usize, text: &mut Text) -> Result<(), Abort> {
        if !self.dealt.deals(terms, p) {
            return Ok(());
        }
        if self.wedge {
            let all = wedge::take::<B>(terms, (self.kind, p, self.dealt.words()), text)?;
            self.dealt.add_all(terms, p, &all);
            return Ok(());
        }
        let (w, frame, mut columns) =
            (B::RING.planes(), Frame::new(terms, B::RING, self.kind, (p + 1) % terms.n), Vec::new());
        for k in 0..(frame.left.len() - 1) * w {
            if (frame.left[k / w] >> (k % w)) & 1 == 1 {
                columns.push(frame.holder(terms, frame.free + k / w) * w + k % w);
            }
        }
        let list = text.take_all::<B>(columns.len(), w * self.dealt.groups, B::RING.bits())?;
        if let Some(read) = &self.read {
            self.dealt.add_all(terms, p, &chosen_columns(read, &columns).times(&list));
        } else {
            for k in 0..list.planes {
                self.dealt.add(terms, p, columns[k], list.plane(k));
            }
        }
        Ok(())
    }

    pub fn end(self, terms: &Terms, without: u64) -> Data {
        let (w, all) = (B::RING.planes(), self.dealt.mix(terms, without));
        if !self.wedge {
            return B::hold(all);
        }
        let whole = if self.kind.slots(terms) == 1 { Shape::OneWhole } else { Shape::Whole };
        let (mut out, free) = (all.rows(0, terms.n * w), terms.f * w * all.words());
        let slots = all.rows(terms.n * w, all.planes - terms.n * w);
        let moved = Fit::new::<B>(terms, Kind::Aimed(whole), 0).from_values.times(&slots);
        B::add_scaled(&mut out.data[free..], &moved.data, 1);
        B::hold(out)
    }
}

/// The pieces of a vector: first lane, lanes and the start of the frame. Starts lie evenly in the circle, and shift moves
/// them from vector to vector. Their number is the least t up to 16 and n with the greatest floor(idle t / n) / t.
fn pieces<B: Base>(terms: &Terms, kind: Kind, count: usize, shift: usize) -> Vec<(usize, usize, usize)> {
    let idle = terms.f + kind.unknowns::<B>(terms, &[]).len() / B::RING.planes();
    let (mut turns, mut out) = (1, Vec::new());
    for t in 2..terms.n.min(16) + 1 {
        if idle * t / terms.n * turns > idle * turns / terms.n * t {
            turns = t;
        }
    }
    let parts = (count / 32).clamp(1, turns);
    for k in 0..parts {
        let (from, to) = (count * k / parts, count * (k + 1) / parts);
        out.push((from, to - from, terms.n * ((k * turns / parts + shift) % turns) / turns));
    }
    out
}

/// The lanes from..from + len of a vector, if there is one.
fn lanes<B: Base>(x: Option<&Planes<B>>, from: usize, len: usize) -> Option<Planes<B>> {
    match x {
        Some(x) => Some(x.part(from, len)),
        None => None,
    }
}

/// Appends the slices of a vector of count wires for all holders, from their corrections and the values that their
/// slots take. It gives the shifts by which it has moved drawn values inside their domain.
pub(crate) fn hand<B: Base>(
    terms: &Terms,
    fits: &mut Fits,
    (kind, count, shift): (Kind, usize, usize),
    (corrections, values): (Option<&Planes<B>>, Option<&Planes<B>>),
    out: &mut [Text],
) -> Planes<B> {
    let all = pieces::<B>(terms, kind, count, shift);
    let first = fits.of::<B>(terms, kind, all[0].2);
    let mut shifts = Planes::new(fits.0[first].1.solve.rows, count);
    for k in 0..all.len() {
        let (from, len, start) = all[k];
        let at = fits.of::<B>(terms, kind, start);
        let (x, y) = (lanes(corrections, from, len), lanes(values, from, len));
        shifts.add_at(from, &fits.0[at].1.slices(terms, x.as_ref(), y.as_ref(), len, out));
    }
    if let Kind::Wire(_) = kind {
        fits.0.clear();
    }
    shifts
}

/// The frames of the turns that a party has built.
#[derive(Default)]
pub(crate) struct Turns(Vec<(bool, Frame)>);

impl Turns {
    fn holds(&self, at: usize, prime: bool, kind: Kind, start: usize) -> bool {
        self.0[at].0 == prime && self.0[at].1.kind == kind && self.0[at].1.start == start
    }

    /// The place of the frame, which it builds if it is missing.
    fn of(&mut self, terms: &Terms, ring: Ring, kind: Kind, start: usize) -> usize {
        let (prime, mut at) = (ring == Ring::Q, 0);
        while at < self.0.len() && !self.holds(at, prime, kind, start) {
            at += 1;
        }
        if at == self.0.len() {
            self.0.push((prime, Frame::new(terms, ring, kind, start)));
        }
        at
    }

    /// Adds the own slices of a vector to its drafts.
    pub fn take<B: Base>(
        &mut self,
        (terms, me): (&Terms, usize),
        (kind, shift): (Kind, usize),
        text: &mut Text,
        x: &mut Planes<B>,
    ) -> Result<(), Abort> {
        let (all, mut good) = (pieces::<B>(terms, kind, x.count, shift), Ok(()));
        for k in 0..all.len() {
            if good.is_ok() {
                let at = self.of(terms, B::RING, kind, all[k].2);
                good = self.0[at].1.take((terms, me), (all[k].0, all[k].1), text, x);
            }
        }
        good
    }
}

/// The words at..at + count of a part, at lane to of out.
pub(crate) fn gather<B: Held>(out: &mut Planes<B>, to: usize, part: &Data, at: usize, count: usize) {
    let part = seen::<B>(part);
    for c in 0..out.planes {
        B::add_lanes(out.plane_mut(c), to, part.plane(c), at, count);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{Small, Wide};

    #[test]
    fn the_kernel_and_the_trace_have_their_bases() {
        let mut base = Vec::new();
        assert!(basis::<Bit>(Kind::Zero(false)).iter().all(|x| independent(&mut base, vec![byte(x) as u64])));
        assert!(basis::<Wide>(Kind::Zero(false)).iter().all(|x| aim::<Wide>(x) == [0; 8]));
        assert_eq!(points::traces::<Small>()[5] & 1, 1);
    }

    /// The rows of a mix keep full rank without the words of any f dealers, here of windows of them.
    #[test]
    fn no_f_dealers_fix_a_drawn_word() {
        for (n, f, rows) in [(7, 2, 40), (25, 8, 136), (25, 8, 20), (100, 33, 536)] {
            let (t, dealers) = (Terms::most(n, f), rows / 8 + (rows % 8 > 0) as usize + f);
            let rank = |rules, from: usize| {
                let (v, mut base) = (cauchy::<Bit>(&t, rows, rules), Vec::new());
                let column = |k: usize| {
                    let bit = |r: usize| {
                        if k < 8 * (dealers - f) { (r == k) as u64 } else { v.row(r)[k - 8 * (dealers - f)] }
                    };
                    (0..rows.div_ceil(64))
                        .map(|w| (64 * w..rows.min(64 * w + 64)).fold(0, |s, r| s | bit(r) << (r % 64)))
                        .collect()
                };
                let kept = (0..8 * dealers).filter(|k| (k / 8 + dealers - from) % dealers >= f);
                kept.filter(|k| independent(&mut base, column(*k))).count()
            };
            assert!((0..dealers).step_by(3).all(|from| rank(0, from) == rows));
            assert!(!cfg!(feature = "lab") || rank(rule::MIX, 0) == rows - 8);
        }
    }

    /// A string of zeros with a residue from q on at this bit, if there is one.
    fn spoiled(at: Option<usize>) -> Text {
        let mut b = vec![0u8; 1 << 14];
        for i in at.map_or(0..0, |at| at..at + 23) {
            b[i / 8] |= 1 << (i % 8);
        }
        Text::of(&b)
    }

    #[test]
    fn a_fault_before_the_last_value_is_kept() {
        let (t, kind) = (Terms::most(25, 8), Kind::Wire(Shape::Lanes));
        let chosen = |at| chosen(&t, (3, &(vec![(0, 2)], 2)), &mut spoiled(at), &mut Planes::<Q>::new(25, 2));
        let slices = |at| {
            let mut x = Planes::<Q>::new(1, 512);
            Turns::default().take((&t, 0), (Kind::Aimed(Shape::Lanes), 1), &mut spoiled(at), &mut x)
        };
        let lists = |at| wedge::take::<Q>(&t, (kind, 3, 22), &mut spoiled(at)).map(|_| ());
        let aimed =
            |at| wedge::take::<Q>(&t, (Kind::Wire(Shape::Equal), 3, 22), &mut spoiled(at)).map(|_| ());
        assert!(wedge::serves(&t, kind, 22));
        let all: [&dyn Fn(Option<usize>) -> Result<(), Abort>; 4] = [&chosen, &slices, &lists, &aimed];
        for (read, at) in all.iter().zip([0, 0, 0, 23 * 110]) {
            assert_eq!((read(None), read(Some(at))), (Ok(()), Err(Abort::Malformed)));
        }
    }

    #[test]
    fn lists_have_the_lengths_of_the_proof() {
        for (n, f) in [(7, 2), (25, 8), (50, 16), (100, 33), (200, 66)] {
            let t = Terms::most(n, f);
            for start in 0..n {
                let listed = |ring, kind| {
                    let frame = Frame::new(&t, ring, kind, start);
                    frame.left[..frame.left.len() - 1].iter().map(|x| x.count_ones() as usize).sum::<usize>()
                };
                let (gate, wire) =
                    (listed(Ring::Bit, Kind::Gate), listed(Ring::Bit, Kind::Wire(Shape::Lanes)));
                let zero = listed(Ring::Bit, Kind::Zero(false));
                assert!(
                    n < 25 || (gate, wire) == (8 * (n - f - 2), 8 * (n - f - 1) - 4 * t.slots),
                    "{n} {start}"
                );
                assert!(n < 25 || zero == 4 * t.slots - 8, "{n} {start} {zero}");
                assert_eq!(listed(Ring::Q, Kind::Wire(Shape::Equal)), n - f - 2);
            }
        }
    }

    /// The kinds of polynomials that plans deal or slice in a ring.
    fn kinds(t: &Terms, ring: Ring) -> Vec<Kind> {
        use Shape::*;
        let shapes = match ring {
            Ring::Huge => vec![Whole, Level],
            Ring::Q => {
                (1..=t.slots).map(Low).chain([Lanes, Whole, Equal, OneLanes, OneWhole, OnePlain]).collect()
            }
            _ => vec![Lanes, Whole, Equal, Plain, Level, OneLanes, OneWhole, OnePlain, OneTrace],
        };
        let more =
            if ring == Ring::Huge { &[][..] } else { &[Kind::Gate, Kind::Zero(false), Kind::Zero(true)] };
        shapes.iter().flat_map(|x| [Kind::Wire(*x), Kind::Aimed(*x)]).chain(more.iter().copied()).collect()
    }

    /// Builds each fit from this start and each list of the wedge of this dealer. Below 2^104 these panic with no set.
    fn sets(t: &Terms, start: usize) {
        assert!(t.valid());
        for ring in [Ring::Bit, Ring::Wide, Ring::Q, Ring::Huge] {
            for kind in kinds(t, ring) {
                on_any!(ring, B, {
                    let fit = Fit::new::<B>(t, kind, start);
                    let unknowns =
                        if kind == Kind::Gate { ring.planes() } else { kind.unknowns::<B>(t, &[]).len() };
                    assert_eq!(fit.frame.extra.len(), unknowns, "{ring:?} {kind:?} {start}");
                    if ring != Ring::Huge && wedge::serves(t, kind, t.n) {
                        let planes = [kind.slots(t) * ring.planes(), t.values(ring), ring.planes()];
                        let [slots, values, own] = planes.map(|x| Planes::<B>::new(x, 1));
                        let cover = (kind == Kind::Gate).then_some((&values, &own));
                        wedge::list((t, start), (kind, slots), cover, &mut Text::default());
                    }
                });
            }
        }
    }

    /// All whole lists up to 13 holders from each start, and all parts of two lists and some larger ones from one start.
    #[test]
    fn frames_have_information_sets() {
        let all = (0..14 * 49).map(|i| Terms::new(i / 49, i / 7 % 7, i % 7)).filter(Terms::valid);
        all.for_each(|t| (0..t.n).for_each(|start| sets(&t, start)));
        for (whole, mask) in
            [Terms::new(8, 1, 3), Terms::new(9, 2, 2)].iter().flat_map(|t| (0..512).map(move |m| (t, m)))
        {
            let members: Vec<_> =
                (0..whole.n).filter(|j| mask >> j & 1 == 1 && mask >> whole.n == 0).collect();
            let parts = (1..4).map(|slots| whole.among(&members, slots)).filter(Terms::valid);
            parts.for_each(|t| sets(&t, mask % t.n));
        }
        for (n, f) in [(25, 8), (50, 16), (100, 33), (200, 66), (200, 90), (254, 1)] {
            let (t, most) = (Terms::most(n, f), |m: usize| (m + 1 - 2 * f) / 2);
            let members: Vec<_> = (0..n).filter(|j| j % 25 != 3).collect();
            sets(&t, 7);
            sets(&t.among(&members, most(members.len()).min(t.slots)), n / 2);
            sets(&t.among(&members[..2 * f + 1], 1), 2 * f);
        }
    }
}
