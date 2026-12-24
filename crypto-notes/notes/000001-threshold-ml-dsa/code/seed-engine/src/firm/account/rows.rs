//! Rows with products: dots, stars and bits.
use super::*;

pub(super) fn linear_only(form: &Option<Form>) -> bool {
    match form {
        Some(form) => form.products.is_empty() && form.star.is_none(),
        None => false,
    }
}

/// Order unless all these places have forms with no product and no star.
pub(super) fn all_linear(plan: &Plan, steps: &[Spot]) -> Result<(), Abort> {
    for k in 0..steps.len() {
        if !linear_only(&plan.steps[steps[k].0].form) {
            return Err(Abort::Order);
        }
    }
    Ok(())
}

/// Whether shared holds or a place reads the points of this dot.
pub(super) fn read_by(steps: &[Step], d: Dot, mut shared: bool) -> bool {
    for i in 0..steps.len() {
        shared |= steps[i].inner == Some(d);
    }
    shared
}

/// count lanes from at on times a factor. They have no row of their own.
pub(super) fn split(lin: &[u32], at: usize, count: usize, over: u32, row: &mut [Option<usize>]) -> Vec<u32> {
    let mut part = vec![0; count];
    for l in 0..count {
        part[l] = fp::mul(lin[at + l], over);
    }
    row[at..at + count].fill(None);
    part
}

/// The rows of the lanes of a vector modulo p, and the dots whose inputs join them: the first lane, the count, the first
/// input and the factor.
pub(super) struct Shorts {
    pub(super) row: Vec<Option<usize>>,
    pub(super) later: Vec<(usize, usize, usize, u32)>,
}

pub(super) fn end_rows(rows: &mut Rows<P>, lin: &[u32], row: &mut [Option<usize>]) {
    for l in 0..row.len() {
        if row[l].is_some() {
            row[l] = Some(rows.row(P::embed(lin[l])));
        }
    }
}

pub(super) fn spend(
    spent: &mut Vec<(usize, usize, u32)>,
    row: &[Option<usize>],
    first: usize,
    (at, len, from, factor): (usize, usize, usize, u32),
) {
    for l in 0..len {
        spent.push((row[at + l].unwrap_or(first), from + l, factor));
    }
}

pub(super) fn spend_all(spent: &mut Vec<(usize, usize, u32)>, shorts: &Shorts, first: usize) {
    for k in 0..shorts.later.len() {
        spend(spent, &shorts.row, first, shorts.later[k]);
    }
}

/// The first input of a dot that has inputs.
pub(super) fn find(inner: &[(Dot, usize)], d: &Dot) -> Option<usize> {
    for i in 0..inner.len() {
        if inner[i].0 == *d {
            return Some(inner[i].1);
        }
    }
    None
}

/// The right side of a dot, or zeros where inputs stand for it.
pub(super) fn right_side(store: &Store, d: &Dot, reads: bool) -> Vec<u32> {
    let mut right = Vec::new();
    if reads {
        right.resize(d.cols * d.inner * d.outer, 0);
    } else {
        right.extend_from_slice(&dot::side(store.point(d.right.wire).residues(), &d.right, d.cols, d));
    }
    right
}

/// Adds the linear part of a place from lane at on.
pub(super) fn star_linear(
    store: &Store,
    linear: Option<Wire>,
    count: usize,
    factor: &Element,
    at: usize,
    out: &mut Star,
) {
    if let Some(a) = linear {
        let mut part = zeroize::Zeroizing::new(vec![0; out.e.m * count]);
        gr::add_scaled(out.e, &mut part, store.point(a).wide(), factor, 17);
        lay(out.e, &mut out.lin, &part, at);
    }
}

pub(super) fn position(wires: &[Wire], w: Wire) -> usize {
    let mut at = 0;
    while wires[at] != w {
        at += 1;
    }
    at
}

/// The number of a right side, which is copied at its first use.
pub(super) fn star_right(
    store: &Store,
    right: Wire,
    wires: &mut Vec<Wire>,
    rights: &mut Vec<Vec<u64>>,
) -> usize {
    if !wires.contains(&right) {
        wires.push(right);
        rights.push(store.point(right).wide().to_vec());
    }
    position(wires, right)
}

/// len lanes from lane from on, of each of m planes of all lanes.
pub(super) fn run_of(m: usize, x: &[u64], all: usize, from: usize, len: usize) -> Vec<u64> {
    let mut part = Vec::with_capacity(m * len);
    for c in 0..m {
        part.extend_from_slice(&x[c * all + from..c * all + from + len]);
    }
    part
}

pub(super) fn star_left(
    e: Small,
    x: &[u64],
    (all, len): (usize, usize),
    run: usize,
    factor: &Element,
) -> Vec<u64> {
    let (mut part, mut weighed) = (run_of(e.m, x, all, run * len, len), vec![0; e.m * len]);
    gr::add_scaled(e, &mut weighed, &part, factor, 17);
    part.zeroize();
    weighed
}

pub(super) fn star_lefts(
    x: &[u64],
    (all, len): (usize, usize),
    factor: &Element,
    (at, number): (usize, usize),
    out: &mut Star,
) {
    for run in 0..all / len {
        let left = star_left(out.e, x, (all, len), run, factor);
        out.lefts.push((at + 256 * run, number, left));
    }
}

/// Appends a factor times 1, z, ..., z^(m - 1).
pub(super) fn doubles(e: Small, mut factor: u8, out: &mut Vec<K>) {
    for _ in 0..e.m {
        out.push(K::embed(e, factor));
        factor = e.double(factor);
    }
}

/// The first lane of an entry of a side.
pub(super) fn entry(plan: &Plan, side: &View, outer: usize, i: usize, b: usize) -> Option<usize> {
    Some(side.entry(i, b, plan.count(side.wire) / outer)? * outer)
}

/// Term t of a lane of a dot on bits.
pub(super) fn bit_term(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    d: &Dot,
    (lane, t): (usize, usize),
    factor: &K,
    rows: &mut Rows<K>,
) {
    let (o, cell) = (lane % d.outer, lane / d.outer);
    let left = entry(plan, &d.left, d.outer, cell / d.cols, t);
    if let (Some(x), Some(y)) = (left, entry(plan, &d.right, d.outer, cell % d.cols, t)) {
        let x = lift(z, m, store.point(d.left.wire).words(), x + o);
        let y = lift(z, m, store.point(d.right.wire).words(), y + o);
        rows.product(factor.times(&x), y);
    }
}

pub(super) fn bit_terms(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    d: &Dot,
    lane: usize,
    factor: &K,
    rows: &mut Rows<K>,
) {
    for t in 0..d.inner {
        bit_term((plan, store), (z, m), d, (lane, t), factor, rows);
    }
}

/// The products of a place with count lanes from at on that stand in point i.
pub(super) fn bit_lanes(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    d: &Dot,
    [at, count, points, i]: [usize; 4],
    factors: &[K],
    rows: &mut Rows<K>,
) {
    for b in 0..m {
        let lane = b * points + i;
        if at <= lane && lane < at + count {
            bit_terms((plan, store), (z, m), d, lane - at, &factors[b], rows);
        }
    }
}

pub(super) fn bit_place(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    (place, _, at): Spot,
    (points, i): (usize, usize),
    factors: &[K],
    rows: &mut Rows<K>,
) {
    let step = &plan.steps[place];
    if let Some(d) = &step.dot {
        bit_lanes((plan, store), (z, m), d, [at, step.count, points, i], factors, rows);
    }
}

pub(super) fn bit_places(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    steps: &[Spot],
    (points, i): (usize, usize),
    factors: &[K],
    rows: &mut Rows<K>,
) {
    for k in 0..steps.len() {
        bit_place((plan, store), (z, m), steps[k], (points, i), &factors[k * m..], rows);
    }
}

pub(super) fn bit_rows(
    (plan, store): (&Plan, &Store),
    (z, m): (&[K; 8], usize),
    (steps, factors): (&[Spot], &[K]),
    points: usize,
    lin: &[u64],
    rows: &mut Rows<K>,
) {
    for i in 0..points {
        bit_places((plan, store), (z, m), steps, (points, i), factors, rows);
        rows.row(lift(z, m, lin, i));
    }
}

/// Coordinate by coordinate, row i times 2^shift.
pub(super) fn gather(x: &mut [u64; 8], rows: &[u64], m: usize, count: usize, i: usize, shift: usize) {
    for c in 0..m {
        x[c] = rows[c * count + i] << shift;
    }
}

pub(super) fn wide_rows(z: &[Lam], rows: &[u64], [m, count, shift, bits]: [usize; 4], book: &mut Rows<Lam>) {
    for i in 0..count {
        let mut x = [0; 8];
        gather(&mut x, rows, m, count, i, shift);
        book.row(Lam::embed(z, &x, bits));
        x.zeroize();
    }
}

/// Whether ring i is a ring of tallies that no earlier one repeats.
pub(super) fn fresh(rings: &[Ring], i: usize) -> bool {
    RINGS[..COUNT - 1].contains(&rings[i]) && !rings[..i].contains(&rings[i])
}

/// The asks for the rings of a tally, the marks of one ring, its place, and whether good holds and all rings serve.
pub(super) fn listed(
    terms: &Terms,
    rings: &[Ring],
    ring: Ring,
    mut good: bool,
) -> (Vec<Ask>, Vec<bool>, usize, bool) {
    let (mut asks, mut wanted, mut at) = (Vec::new(), Vec::new(), rings.len());
    for i in 0..rings.len() {
        let here = rings[i];
        good &= fresh(rings, i);
        asks.push(ask(terms, here, 1));
        wanted.push(here == ring);
        at = if here == ring { i } else { at };
    }
    (asks, wanted, at, good)
}

pub(super) fn put_marks(rings: &[Ring], out: &mut Vec<u8>) {
    for i in 0..rings.len() {
        out.push(mark(rings[i]));
    }
}

/// Whether a vector holds count rows of a ring.
pub(super) fn sized(ring: Ring, m: usize, count: usize, rows: &Data) -> bool {
    match rows {
        Data::Words(x) => ring == Ring::Bit && x.len() == m * count.div_ceil(64),
        Data::Residues(x) => (ring == Ring::Residue || ring == Ring::Short) && x.len() == count,
        Data::K(x) => ring == Ring::K && x.len() == count,
        Data::F(x) => ring == Ring::F && x.len() == count,
        Data::P(x) => ring == Ring::P26 && x.len() == count,
        Data::L(x) => ring == Ring::L(22) && x.len() == count,
        Data::Wide(x) => ring == Ring::Large && x.len() == count,
        Data::Large(x) => ring == Ring::Large6 && x.len() == count,
        _ => false,
    }
}
