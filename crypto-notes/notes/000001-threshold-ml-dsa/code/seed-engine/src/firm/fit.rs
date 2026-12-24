//! Points that fit. All values here are public. read has no branch on points, but wipes only some copies.
use super::mirror::copy;
use super::sweep::typed;
use crate::Set;
use crate::fp;
use crate::fp::P;
use crate::fq;
use crate::fq::F;
use crate::gr;
use crate::k::K;
use crate::keys::Terms;
use crate::lam::Lam;
use crate::large;
use crate::large::Six;
use crate::program::Ring;
use crate::program::members;
use crate::small::Small;
use crate::store::Data;
use mldsa::ring;
use zeroize::Zeroizing;

/// Where a polynomial is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum At {
    /// At the point of a holder.
    Holder(usize),
    /// At a slot.
    Slot(usize),
}

/// The field of the points, or K.
#[derive(Clone, Copy)]
enum Field {
    Big(Small),
    Long,
    Short,
    Large,
}

/// An element: all four words in K, and else the first.
type Element = K;

fn number(x: u32) -> Element {
    K([x as u64, 0, 0, 0])
}

fn wide(x: u64) -> Element {
    K([x, 0, 0, 0])
}

impl Field {
    fn of(terms: &Terms, ring: Ring) -> Field {
        match ring {
            Ring::Residue | Ring::F => Field::Long,
            Ring::Short | Ring::P26 => Field::Short,
            Ring::Large | Ring::Large6 => Field::Large,
            _ => Field::Big(terms.small()),
        }
    }

    fn sub(self, a: &Element, b: &Element) -> Element {
        match self {
            Field::Big(_) => a.plus(b),
            Field::Long => number(ring::sub(a.0[0] as u32, b.0[0] as u32)),
            Field::Short => number(fp::sub(a.0[0] as u32, b.0[0] as u32)),
            Field::Large => wide(large::sub(a.0[0], b.0[0])),
        }
    }

    fn mul(self, a: &Element, b: &Element) -> Element {
        match self {
            Field::Big(_) => a.times(b),
            Field::Long => number(ring::mul(a.0[0] as u32, b.0[0] as u32)),
            Field::Short => number(fp::mul(a.0[0] as u32, b.0[0] as u32)),
            Field::Large => wide(large::mul(a.0[0], b.0[0])),
        }
    }

    fn inverse(self, a: &Element) -> Element {
        match self {
            Field::Big(_) => a.inverse(),
            Field::Long => number(fq::inverse(a.0[0] as u32)),
            Field::Short => number(fp::inverse(a.0[0] as u32)),
            Field::Large => wide(large::inverse(a.0[0])),
        }
    }

    fn holder(self, j: usize) -> Element {
        if let Field::Big(e) = self { K::embed(e, j as u8 + 1) } else { number(j as u32 + 1) }
    }
}

fn flat_f(out: &mut Vec<u32>, x: &[F]) {
    for i in 0..x.len() {
        out.extend_from_slice(&x[i].0);
    }
}

pub(crate) fn flat_p(out: &mut Vec<u32>, x: &[P]) {
    for i in 0..x.len() {
        out.extend_from_slice(&x[i].0);
    }
}

/// The residues of a vector, in a row.
fn flat(x: &Data) -> Vec<u32> {
    let mut out = x.residues().to_vec();
    flat_f(&mut out, x.f());
    flat_p(&mut out, x.p());
    out
}

fn flat_l(out: &mut Vec<u64>, x: &[Lam]) {
    for i in 0..x.len() {
        out.extend_from_slice(&x[i].0);
    }
}

pub(crate) fn flat_large(out: &mut Vec<u64>, x: &[Six]) {
    for i in 0..x.len() {
        out.extend_from_slice(&x[i].0);
    }
}

/// The words of a vector modulo 2^n or the large prime, in a row.
fn words(x: &Data) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.wide().len() + 256 * x.l().len() + 6 * x.large().len());
    out.extend_from_slice(x.wide());
    flat_l(&mut out, x.l());
    flat_large(&mut out, x.large());
    out
}

/// The label of a point in E, and the point modulo the large prime.
fn point_wide(terms: &Terms, at: At) -> (u8, u64) {
    match at {
        At::Holder(v) => (v as u8 + 1, v as u64 + 1),
        At::Slot(s) => (terms.slot(s), large::sub(0, s as u64)),
    }
}

fn add_whole(sum: &mut [Lam], x: &[Lam], w: &Lam, n: usize) {
    for l in 0..sum.len() {
        sum[l] = sum[l].plus(&x[l].times(w, n), n);
    }
}

/// The weight of holder j among a panel at x, modulo the large prime.
fn weight_large(panel: Set, j: usize, x: u64) -> u64 {
    let (rest, mut over, mut under) = (members(panel & !(1 << j)), 1, 1);
    for k in 0..rest.len() {
        over = large::mul(over, large::sub(x, rest[k] as u64 + 1));
        under = large::mul(under, large::sub(j as u64, rest[k] as u64));
    }
    large::mul(over, large::inverse(under))
}

fn add_large(sum: &mut [u64], y: &[u64], w: u64) {
    for l in 0..sum.len() {
        sum[l] = large::add(sum[l], large::mul(w, y[l]));
    }
}

fn through_z(e: Small, n: usize, all: &[usize], points: &[Data], panel: Set, label: u8) -> Vec<u64> {
    let mut sum = vec![0u64; words(&points[0]).len()];
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            gr::add_scaled(e, &mut sum, points[i].wide(), &gr::lagrange(e, panel, all[i], label), n);
        }
    }
    crate::lifts::cut(&mut sum, n);
    sum
}

fn through_l(e: Small, n: usize, all: &[usize], points: &[Data], panel: Set, label: u8) -> Vec<Lam> {
    let (mut sum, z) = (vec![Lam::ZERO; points[0].l().len()], Lam::powers(e, n));
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            let w = Lam::embed(&z, &gr::lagrange(e, panel, all[i], label), n);
            add_whole(&mut sum, points[i].l(), &w, n);
        }
    }
    sum
}

fn through_large(all: &[usize], points: &[Data], panel: Set, x: u64) -> Vec<u64> {
    let mut sum = vec![0u64; words(&points[0]).len()];
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            let (w, y) = (weight_large(panel, all[i], x), Zeroizing::new(words(&points[i])));
            add_large(&mut sum, &y, w);
        }
    }
    sum
}

/// The same as through, modulo 2^n or the large prime.
fn through_wide(terms: &Terms, ring: Ring, holders: Set, points: &[Data], panel: Set, at: At) -> Data {
    let (e, all, (label, x)) = (terms.small(), members(holders), point_wide(terms, at));
    match ring {
        Ring::L(n) => Data::L(through_l(e, n, &all, points, panel, label)),
        Ring::Z(n) => Data::Wide(through_z(e, n, &all, points, panel, label)),
        Ring::Large6 => Data::Large(large::elements(&Zeroizing::new(through_large(&all, points, panel, x)))),
        _ => Data::Wide(through_large(&all, points, panel, x)),
    }
}

/// The mask of the bits that count modulo 2^n, or other in other rings.
fn mask(ring: Ring, other: u64) -> u64 {
    if let Ring::Z(n) | Ring::L(n) = ring { gr::mask(n) } else { other }
}

/// Subtracts, and gives any joined with all differences.
fn less(gap: &mut [u64], there: &[u64], bits: u64, mut any: u64) -> u64 {
    for l in 0..gap.len() {
        let x = gap[l].wrapping_sub(there[l]) & bits;
        gap[l] = x;
        any |= x;
    }
    any
}

/// The differences of the points of a part from the polynomials through f + 1 of them, and all their bits joined.
fn gaps(terms: &Terms, ring: Ring, holders: Set, points: &[Data], part: Set) -> (Vec<Vec<u64>>, u64) {
    let (all, panel, bits) = (members(holders), first(part, terms.f + 1), mask(ring, 0));
    let (mut out, mut any) = (Vec::new(), 0);
    for i in 0..all.len() {
        if (part >> all[i]) & 1 == 1 {
            let there = words(&through_wide(terms, ring, holders, points, panel, At::Holder(all[i])));
            let mut gap = words(&points[i]);
            any = less(&mut gap, &there, bits, any);
            out.push(gap);
        }
    }
    (out, any)
}

/// The lane of the last word in which bit t is set, or lane if there is none.
fn last_in(gap: &[u64], t: u32, whole: bool, count: usize, mut lane: usize) -> usize {
    for l in 0..gap.len() {
        if (gap[l] >> t) & 1 == 1 {
            lane = if whole { l / 256 } else { l % count };
        }
    }
    lane
}

fn last_lane(gaps: &[Vec<u64>], t: u32, whole: bool, count: usize) -> usize {
    let mut lane = 0;
    for i in 0..gaps.len() {
        lane = last_in(&gaps[i], t, whole, count, lane);
    }
    lane
}

fn bit_of_whole(gap: &[u64], t: u32, lane: usize) -> Element {
    let mut x = [0; 4];
    for c in 0..256 {
        x[c / 64] |= ((gap[256 * lane + c] >> t) & 1) << (c % 64);
    }
    K(x)
}

fn bit_of_point(e: Small, gap: &[u64], t: u32, count: usize, lane: usize) -> Element {
    let mut small = 0;
    for c in 0..e.m {
        small |= (((gap[c * count + lane] >> t) & 1) as u8) << c;
    }
    K::embed(e, small)
}

/// Points modulo 2^n that do not fit, less the polynomials through f + 1 of them, all vanish modulo some 2^t. It gives
/// bit t of these differences at one lane, in K, for each holder of the part. True points fit there too.
fn level(terms: &Terms, ring: Ring, count: usize, holders: Set, points: &[Data], part: Set) -> Vec<Element> {
    let (e, (gaps, any)) = (terms.small(), gaps(terms, ring, holders, points, part));
    let (t, whole, mut out) = (any.trailing_zeros() % 64, ring.whole(), Vec::new());
    let lane = last_lane(&gaps, t, whole, count);
    for i in 0..gaps.len() {
        if whole {
            out.push(bit_of_whole(&gaps[i], t, lane));
        } else {
            out.push(bit_of_point(e, &gaps[i], t, count, lane));
        }
    }
    out
}

/// A point in E, modulo q and modulo p.
fn point(terms: &Terms, at: At) -> (u8, u32, u32) {
    match at {
        At::Holder(v) => (v as u8 + 1, v as u32 + 1, v as u32 + 1),
        At::Slot(s) => (terms.slot(s), ring::sub(0, s as u32), fp::sub(0, s as u32)),
    }
}

/// The weight of holder j among a panel at a point, in E, modulo q and modulo p.
fn weight(terms: &Terms, panel: Set, j: usize, at: At) -> (u8, u32, u32) {
    let (e, all, x) = (terms.small(), members(panel & !(1 << j)), point(terms, at));
    let (mut a, mut b, mut c) = (1, 1, 1);
    for i in 0..all.len() {
        let (u, own) = (all[i] as u32 + 1, j as u32 + 1);
        a = e.mul(a, e.mul(x.0 ^ u as u8, e.inverse((own ^ u) as u8)));
        b = ring::mul(b, ring::mul(ring::sub(x.1, u), fq::inverse(ring::sub(own, u))));
        c = fp::mul(c, fp::mul(fp::sub(x.2, u), fp::inverse(fp::sub(own, u))));
    }
    (a, b, c)
}

fn through_bits(terms: &Terms, count: usize, all: &[usize], points: &[Data], panel: Set, at: At) -> Vec<u64> {
    let e = terms.small();
    let mut sum = vec![0; e.m * count.div_ceil(64)];
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            e.add_scaled(&mut sum, points[i].words(), count.div_ceil(64), weight(terms, panel, all[i], at).0);
        }
    }
    sum
}

fn add_k(sum: &mut [K], x: &[K], w: &K) {
    for l in 0..sum.len() {
        sum[l] = sum[l].plus(&x[l].times(w));
    }
}

fn through_k(terms: &Terms, count: usize, all: &[usize], points: &[Data], panel: Set, at: At) -> Vec<K> {
    let (e, mut sum) = (terms.small(), vec![K::ZERO; count]);
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            add_k(&mut sum, points[i].k(), &K::embed(e, weight(terms, panel, all[i], at).0));
        }
    }
    sum
}

fn add_values(sum: &mut [u32], x: &[u32], w: (u8, u32, u32), short: bool) {
    for l in 0..sum.len() {
        let (a, b) = (sum[l], x[l]);
        sum[l] = if short { fp::add(a, fp::mul(w.2, b)) } else { ring::add(a, ring::mul(w.1, b)) };
    }
}

fn through_values(
    terms: &Terms,
    (len, short): (usize, bool),
    all: &[usize],
    points: &[Data],
    panel: Set,
    at: At,
) -> Vec<u32> {
    let mut sum = vec![0; len];
    for i in 0..all.len() {
        if (panel >> all[i]) & 1 == 1 {
            let (w, x) = (weight(terms, panel, all[i], at), Zeroizing::new(flat(&points[i])));
            add_values(&mut sum, &x, w, short);
        }
    }
    sum
}

/// The values at a point of the polynomials through the points of a panel among the holders.
fn through(
    terms: &Terms,
    ring: Ring,
    count: usize,
    holders: Set,
    points: &[Data],
    panel: Set,
    at: At,
) -> Data {
    if matches!(ring, Ring::Z(_) | Ring::L(_) | Ring::Large | Ring::Large6) {
        return through_wide(terms, ring, holders, points, panel, at);
    }
    let (all, short) = (members(holders), matches!(ring, Ring::Short | Ring::P26));
    match ring {
        Ring::Bit => Data::Words(through_bits(terms, count, &all, points, panel, at)),
        Ring::K => Data::K(through_k(terms, count, &all, points, panel, at)),
        _ => {
            let len = super::sweep::row(terms.small(), ring, count, false);
            typed(ring, through_values(terms, (len, short), &all, points, panel, at))
        }
    }
}

/// The first count members of a set.
fn first(set: Set, count: usize) -> Set {
    let (all, mut out) = (members(set), 0);
    for i in 0..count.min(all.len()) {
        out |= 1 << all[i];
    }
    out
}

fn differs_wide(u: &[u64], v: &[u64], bits: u64) -> Option<usize> {
    for i in 0..u.len() {
        if (u[i] ^ v[i]) & bits != 0 {
            return Some(i);
        }
    }
    None
}

fn differs_bits(a: &[u64], b: &[u64], w: usize) -> Option<usize> {
    for i in 0..a.len() {
        let gap = a[i] ^ b[i];
        if gap != 0 {
            return Some(64 * (i % w) + gap.trailing_zeros() as usize);
        }
    }
    None
}

fn differs_k(a: &[K], b: &[K], count: usize) -> Option<usize> {
    for i in 0..count {
        if a[i].0 != b[i].0 {
            return Some(i);
        }
    }
    None
}

fn differs_values(x: &[u32], y: &[u32]) -> Option<usize> {
    for i in 0..x.len() {
        if x[i] != y[i] {
            return Some(i);
        }
    }
    None
}

/// The first coordinate at which two vectors differ.
fn differs(ring: Ring, count: usize, a: &Data, b: &Data) -> Option<usize> {
    if let Some(at) = differs_wide(&words(a), &words(b), mask(ring, u64::MAX)) {
        return Some(at);
    }
    if let Some(at) = differs_bits(a.words(), b.words(), count.div_ceil(64)) {
        return Some(at);
    }
    if ring == Ring::K { differs_k(a.k(), b.k(), count) } else { differs_values(&flat(a), &flat(b)) }
}

/// A coordinate at which the point of holder j of a part lies off the polynomials through the panel.
fn off(
    terms: &Terms,
    (ring, count): (Ring, usize),
    (holders, part, panel): (Set, Set, Set),
    points: &[Data],
    (i, j): (usize, usize),
) -> Option<usize> {
    if ((part & !panel) >> j) & 1 == 0 {
        return None;
    }
    differs(ring, count, &through(terms, ring, count, holders, points, panel, At::Holder(j)), &points[i])
}

/// A coordinate at which the points of a part of the holders do not fit.
fn gap(terms: &Terms, ring: Ring, count: usize, holders: Set, points: &[Data], part: Set) -> Option<usize> {
    let (all, panel) = (members(holders), first(part, terms.f + 1));
    for i in 0..all.len() {
        if let Some(at) = off(terms, (ring, count), (holders, part, panel), points, (i, all[i])) {
            return Some(at);
        }
    }
    None
}

/// Whether the points of these holders lie on polynomials of degree f, lane by lane. Points of bits are m planes.
pub fn fits(terms: &Terms, ring: Ring, count: usize, holders: Set, points: &[Data]) -> bool {
    gap(terms, ring, count, holders, points, holders).is_none()
}

/// The values at a point of the polynomials through the first f + 1 of these points.
pub fn read(terms: &Terms, ring: Ring, count: usize, holders: Set, points: &[Data], at: At) -> Data {
    through(terms, ring, count, holders, points, first(holders, terms.f + 1), at)
}

/// Copies of the points of a part of the holders.
pub(crate) fn kept(holders: Set, part: Set, points: &[Data]) -> Vec<Data> {
    let (all, mut out) = (members(holders), Vec::new());
    for i in 0..all.len() {
        if (part >> all[i]) & 1 == 1 {
            out.push(copy(&points[i]));
        }
    }
    out
}

fn bit_of_planes(e: Small, x: &[u64], w: usize, at: usize) -> Element {
    let mut small = 0;
    for c in 0..e.m {
        small |= (((x[c * w + at / 64] >> (at % 64)) & 1) as u8) << c;
    }
    K::embed(e, small)
}

fn coordinate(terms: &Terms, ring: Ring, count: usize, x: &Data, at: usize) -> Element {
    match ring {
        Ring::Bit => bit_of_planes(terms.small(), x.words(), count.div_ceil(64), at),
        Ring::K => x.k()[at],
        Ring::Large | Ring::Large6 => wide(words(x)[at]),
        _ => number(flat(x)[at]),
    }
}

fn zero_at(rows: &[Vec<Element>], r: usize, c: usize) -> bool {
    r < rows.len() && rows[r][c].0 == [0; 4]
}

/// The first row from r on whose entry in column c is not zero.
fn pivot(rows: &[Vec<Element>], mut r: usize, c: usize) -> usize {
    while zero_at(rows, r, c) {
        r += 1;
    }
    r
}

fn scale(field: Field, row: &mut [Element], by: &Element, from: usize, to: usize) {
    for k in from..to {
        let x = row[k];
        row[k] = field.mul(&x, by);
    }
}

fn less_times(field: Field, row: &mut [Element], lead: &[Element], by: &Element, from: usize, to: usize) {
    for k in from..to {
        let (x, y) = (row[k], field.mul(by, &lead[k]));
        row[k] = field.sub(&x, &y);
    }
}

/// Subtracts the multiple of the leading row that clears the entry at from, unless the row is the leading one.
fn subtract(field: Field, row: &mut [Element], lead: &[Element], leads: bool, from: usize, to: usize) {
    let factor = row[from];
    less_times(field, row, lead, &factor, from, if leads { from } else { to });
}

fn clear(field: Field, rows: &mut [Vec<Element>], lead: &[Element], next: usize, from: usize, to: usize) {
    for other in 0..rows.len() {
        subtract(field, &mut rows[other], lead, other == next, from, to);
    }
}

/// Moves row r to the place next, and clears column c in all other rows.
fn eliminate(field: Field, rows: &mut [Vec<Element>], (next, r): (usize, usize), c: usize, width: usize) {
    rows.swap(next, r);
    let inverse = field.inverse(&rows[next][c]);
    scale(field, &mut rows[next], &inverse, c, width + 1);
    let lead = rows[next].clone();
    clear(field, rows, &lead, next, c, width + 1);
}

/// The columns of the pivots.
fn echelon(field: Field, rows: &mut [Vec<Element>], width: usize) -> Vec<usize> {
    let (mut pivots, mut next) = (Vec::new(), 0);
    for c in 0..width {
        let r = pivot(rows, next, c);
        if r < rows.len() {
            eliminate(field, rows, (next, r), c, width);
            pivots.push(c);
            next += 1;
        }
    }
    pivots
}

/// A solution of the rows, whose last entries are the right sides, with zeros at the free unknowns.
fn solve(field: Field, rows: &mut [Vec<Element>]) -> Vec<Element> {
    let width = rows[0].len() - 1;
    let (pivots, mut out) = (echelon(field, rows, width), vec![K::ZERO; width]);
    for i in 0..pivots.len() {
        out[pivots[i]] = rows[i][width];
    }
    out
}

/// 1, x, ..., x^d.
fn powers(field: Field, x: &Element, d: usize) -> Vec<Element> {
    let mut out = vec![K::ONE];
    for i in 0..d {
        let last = out[i];
        out.push(field.mul(&last, x));
    }
    out
}

/// The equation of a holder, from the powers of its point.
fn equation(field: Field, powers: &[Element], y: &Element, errors: usize) -> Vec<Element> {
    let mut row = powers.to_vec();
    for d in 0..errors {
        row.push(field.sub(&K::ZERO, &field.mul(y, &powers[d])));
    }
    row.push(field.mul(y, &powers[errors]));
    row
}

/// Whether E is not zero at a point, whose powers are given. Its coefficients start at from.
fn unmarked_at(field: Field, found: &[Element], from: usize, powers: &[Element], errors: usize) -> bool {
    let mut minus = field.sub(&K::ZERO, &powers[errors]);
    for d in 0..errors {
        minus = field.sub(&minus, &field.mul(&found[from + d], &powers[d]));
    }
    minus.0 != [0; 4]
}

fn equations(
    field: Field,
    f: usize,
    holders: &[usize],
    y: &[Element],
    errors: usize,
) -> (Vec<Vec<Element>>, Vec<Vec<Element>>) {
    let (mut rows, mut all) = (Vec::new(), Vec::new());
    for i in 0..holders.len() {
        let these = powers(field, &field.holder(holders[i]), f + errors);
        rows.push(equation(field, &these, &y[i], errors));
        all.push(these);
    }
    (rows, all)
}

/// The holders that Berlekamp and Welch's equations Q(x) = y E(x) do not mark, for up to errors false values.
fn unmarked(field: Field, f: usize, holders: &[usize], y: &[Element], errors: usize) -> Set {
    let (mut rows, powers) = equations(field, f, holders, y, errors);
    let (found, mut out) = (solve(field, &mut rows), 0);
    for i in 0..holders.len() {
        out |= (unmarked_at(field, &found, f + errors + 1, &powers[i], errors) as Set) << holders[i];
    }
    out
}

fn coordinates(
    terms: &Terms,
    (ring, count): (Ring, usize),
    holders: Set,
    points: &[Data],
    part: Set,
    at: usize,
) -> Vec<Element> {
    let (all, mut out) = (members(holders), Vec::new());
    for i in 0..all.len() {
        if (part >> all[i]) & 1 == 1 {
            out.push(coordinate(terms, ring, count, &points[i], at));
        }
    }
    out
}

/// One value for each holder of the part, on which the part does not fit.
fn values(
    terms: &Terms,
    (ring, count): (Ring, usize),
    holders: Set,
    points: &[Data],
    part: Set,
    at: usize,
) -> Vec<Element> {
    if matches!(ring, Ring::Z(_) | Ring::L(_)) {
        let y = level(terms, ring, count, holders, points, part);
        if !y.is_empty() {
            return y;
        }
    }
    coordinates(terms, (ring, count), holders, points, part, at)
}

impl Field {
    /// The ring of one value.
    fn lane(self) -> Ring {
        match self {
            Field::Big(_) => Ring::K,
            Field::Long => Ring::Residue,
            Field::Short => Ring::Short,
            Field::Large => Ring::Large,
        }
    }

    fn single(self, y: Element) -> Data {
        match self {
            Field::Big(_) => Data::K(vec![y]),
            Field::Large => Data::Wide(vec![y.0[0]]),
            _ => Data::Residues(vec![y.0[0] as u32]),
        }
    }
}

fn singles(field: Field, y: &[Element]) -> Vec<Data> {
    let mut out = Vec::new();
    for i in 0..y.len() {
        out.push(field.single(y[i]));
    }
    out
}

/// The holders whose values lie on the polynomial through a panel.
fn on(terms: &Terms, lane: Ring, holders: Set, single: &[Data], panel: Set) -> Set {
    let (these, mut good) = (members(holders), holders);
    for i in 0..these.len() {
        let there = through(terms, lane, 1, holders, single, panel, At::Holder(these[i]));
        if differs(lane, 1, &there, &single[i]).is_some() {
            good &= !(1 << these[i]);
        }
    }
    good
}

/// The holders of a part that stay after the test of one coordinate.
fn narrowed(
    terms: &Terms,
    (ring, count): (Ring, usize),
    holders: Set,
    points: &[Data],
    part: Set,
    at: usize,
) -> Set {
    let (field, these) = (Field::of(terms, ring), members(part));
    let y = values(terms, (ring, count), holders, points, part, at);
    let single = singles(field, &y);
    let panel = first(unmarked(field, terms.f, &these, &y, these.len() - 2 * terms.f - 1), terms.f + 1);
    on(terms, field.lane(), part, &single, panel)
}

/// The greatest set of 2f + 1 or more holders whose points fit, if there is one. There are 3f + 1 holders at most.
/// None unless each holder has one point.
pub fn agree(terms: &Terms, ring: Ring, count: usize, holders: Set, points: &[Data]) -> Option<Set> {
    if points.len() != holders.count_ones() as usize {
        return None;
    }
    let mut good = holders;
    while good.count_ones() as usize > 2 * terms.f {
        let Some(at) = gap(terms, ring, count, holders, points, good) else { return Some(good) };
        good = narrowed(terms, (ring, count), holders, points, good, at);
    }
    None
}
