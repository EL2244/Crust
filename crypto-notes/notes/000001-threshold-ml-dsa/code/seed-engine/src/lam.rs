//! The check ring Lambda = GR(2^n, 256) = Z[x] / (2^n, x^256 + x^10 + x^5 + x^2 + 1), for n up to 41. Modulo 2 it is
//! K. Products run on words of 32 bits for n up to 32 and of 64 bits above. A single product takes three levels of
//! Karatsuba's rule: each factor is cut into 27 parts (Spread), and products add up part by part (Sum) until they are
//! read. Long lists of products go eight at a time (eight). Calls with large frames are not inlined, as in check::ring.
pub(crate) mod eight;
#[cfg(feature = "firm")]
mod roots;

use crate::gr::Element;
use crate::k::K;
use crate::small::Small;
use core::hint::black_box;
use eight::Eight;
use eight::Lanes;
use eight::Long;
use eight::Room;
use mldsa::keccak::Stream;
use zeroize::DefaultIsZeroes;
use zeroize::Zeroize;

/// A word, with arithmetic modulo its size.
pub(crate) trait Word: Copy + Default + DefaultIsZeroes {
    fn of(x: u64) -> Self;
    fn wide(self) -> u64;
    fn add(self, b: Self) -> Self;
    fn sub(self, b: Self) -> Self;
    fn mul(self, b: Self) -> Self;
}

macro_rules! word {
    ($t:ty) => {
        impl Word for $t {
            #[inline(always)]
            fn of(x: u64) -> $t {
                x as $t
            }

            #[inline(always)]
            fn wide(self) -> u64 {
                self as u64
            }

            #[inline(always)]
            fn add(self, b: $t) -> $t {
                self.wrapping_add(b)
            }

            #[inline(always)]
            fn sub(self, b: $t) -> $t {
                self.wrapping_sub(b)
            }

            #[inline(always)]
            fn mul(self, b: $t) -> $t {
                self.wrapping_mul(b)
            }
        }
    };
}

word!(u32);
word!(u64);

/// 256 coefficients.
pub(crate) type Poly<W> = [W; 256];

pub(crate) fn zero<W: Word>() -> Poly<W> {
    [W::default(); 256]
}

/// The smaller of a and b.
#[inline(always)]
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// The coefficients from a list, with zeros past its end.
pub(crate) fn read<W: Word>(v: &[u64]) -> Poly<W> {
    let mut out = zero();
    for i in 0..least(v.len(), 256) {
        out[i] = W::of(v[i]);
    }
    out
}

pub(crate) fn plus<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].add(b[i]);
    }
    out
}

pub(crate) fn minus<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut out = *a;
    for i in 0..256 {
        out[i] = out[i].sub(b[i]);
    }
    out
}

/// Adds s times a.
#[inline(always)]
pub(crate) fn add_scaled<W: Word>(to: &mut [W], a: &Poly<W>, s: W) {
    let to = &mut to[..256];
    for i in 0..256 {
        to[i] = to[i].add(a[i].mul(s));
    }
}

/// Adds x times y.
#[inline(always)]
fn add_times<W: Word, const N: usize>(run: &mut [W; N], x: W, y: &[W]) {
    for i in 0..N {
        run[i] = run[i].add(x.mul(y[i]));
    }
}

/// One quarter of combine. The counter passes black_box, so that the compiler works on coefficients side by side.
#[inline(always)]
fn quarter<W: Word>(a: &[Poly<W>], s: &[W], part: usize) -> [W; 64] {
    let mut run = [W::default(); 64];
    for step in 0..s.len() {
        let j = black_box(step);
        add_times(&mut run, s[j], &a[j][64 * part..64 * (part + 1)]);
    }
    run
}

/// The sum of s[j] times a[j].
pub(crate) fn combine<W: Word>(a: &[Poly<W>], s: &[W]) -> Poly<W> {
    let mut out = zero();
    for part in 0..4 {
        out[64 * part..64 * (part + 1)].copy_from_slice(&quarter(a, s, part));
    }
    out
}

/// The element that a polynomial of 512 coefficients stands for. The top ten coefficients come round twice.
#[inline(never)]
pub(crate) fn reduce<W: Word>(wide: &[W; 512]) -> Poly<W> {
    let (mut high, mut out) = ([W::default(); 276], zero());
    high[10..266].copy_from_slice(&wide[256..]);
    for i in 0..10 {
        let over = high[264 + i].add(high[261 + i]).add(high[256 + i]);
        high[10 + i] = high[10 + i].sub(over);
    }
    for i in 0..256 {
        out[i] = wide[i].sub(high[10 + i].add(high[8 + i]).add(high[5 + i]).add(high[i]));
    }
    high.zeroize();
    out
}

/// A factor, cut into its 27 parts of 32 coefficients, each after eight zeros. The digits of a number name the low half,
/// the high half or their sum, from the first cut on.
#[derive(Clone, Copy)]
pub(crate) struct Spread<W>([W; 27 * 40 + 8]);

impl<W: Word> Default for Spread<W> {
    fn default() -> Spread<W> {
        Spread([W::default(); 27 * 40 + 8])
    }
}

impl<W: Word> DefaultIsZeroes for Spread<W> {}

/// The two halves of a run of 2 H entries and their sum, STEP apart.
#[inline(always)]
fn cut_run<W: Word, const H: usize, const STEP: usize>(x: &[W], y: &mut [W]) {
    y[..H].copy_from_slice(&x[..H]);
    y[STEP..STEP + H].copy_from_slice(&x[H..]);
    for i in 0..H {
        y[2 * STEP + i] = x[i].add(x[H + i]);
    }
}

/// The same for each run.
#[inline(always)]
fn cut<W: Word, const H: usize, const STEP: usize>(from: &[W], to: &mut [W]) {
    for r in 0..from.len() / (2 * H) {
        cut_run::<W, H, STEP>(&from[2 * H * r..2 * H * (r + 1)], &mut to[3 * STEP * r..3 * STEP * (r + 1)]);
    }
}

impl<W: Word> Spread<W> {
    pub fn set(&mut self, a: &Poly<W>) {
        let (mut one, mut two) = ([W::default(); 384], [W::default(); 576]);
        cut::<W, 128, 128>(a, &mut one);
        cut::<W, 64, 64>(&one, &mut two);
        cut::<W, 32, 40>(&two, &mut self.0[8..]);
    }

    pub fn of(a: &Poly<W>) -> Spread<W> {
        let mut out = Spread::default();
        out.set(a);
        out
    }
}

/// A sum of products, in 27 parts.
#[derive(Clone, Copy)]
pub(crate) struct Sum<W>([[W; 64]; 27]);

impl<W: Word> Default for Sum<W> {
    fn default() -> Sum<W> {
        Sum([[W::default(); 64]; 27])
    }
}

impl<W: Word> DefaultIsZeroes for Sum<W> {}

/// Eight coefficients of a, from place 8 q on, meet forty of the product. The counter passes black_box, so that the
/// compiler works on the forty side by side.
#[inline(always)]
fn add_eight<W: Word>(run: &mut [W; 40], a: &[W], b: &[W], q: usize) {
    for step in 0..8 {
        let i = black_box(step) % 8;
        add_times(run, a[8 * q + i], &b[8 - i..48 - i]);
    }
}

/// Adds a b for 32 coefficients each, where b stands between zeros.
#[inline(always)]
fn add_short<W: Word>(sum: &mut [W; 64], a: &[W], b: &[W]) {
    let (a, b) = (&a[..32], &b[..48]);
    for q in 0..4 {
        let mut run = [W::default(); 40];
        run.copy_from_slice(&sum[8 * q..8 * q + 40]);
        add_eight(&mut run, a, b, q);
        sum[8 * q..8 * q + 40].copy_from_slice(&run);
    }
}

/// The product of two runs of 2 H coefficients, from those of their halves and of the sums of these.
#[inline(always)]
fn join_run<W: Word, const H: usize>(x: &[W], y: &mut [W]) {
    y.copy_from_slice(&x[..4 * H]);
    for i in 0..2 * H {
        y[H + i] = y[H + i].add(x[4 * H + i].sub(x[i]).sub(x[2 * H + i]));
    }
}

/// The same for each pair of runs.
#[inline(always)]
fn join<W: Word, const H: usize>(from: &[W], to: &mut [W]) {
    for r in 0..from.len() / (6 * H) {
        join_run::<W, H>(&from[6 * H * r..6 * H * (r + 1)], &mut to[4 * H * r..4 * H * (r + 1)]);
    }
}

impl<W: Word> Sum<W> {
    /// Adds a b.
    #[inline(never)]
    pub fn add(&mut self, a: &Spread<W>, b: &Spread<W>) {
        for t in 0..27 {
            add_short(&mut self.0[t], &a.0[40 * t + 8..], &b.0[40 * t..]);
        }
    }

    /// The sum as a polynomial.
    pub fn wide(&self) -> [W; 512] {
        let (mut two, mut one, mut out) = ([W::default(); 1152], [W::default(); 768], [W::default(); 512]);
        join::<W, 32>(self.0.as_flattened(), &mut two);
        join::<W, 64>(&two, &mut one);
        join::<W, 128>(&one, &mut out);
        out
    }

    /// The sum in the ring.
    pub fn reduce(&self) -> Poly<W> {
        reduce(&self.wide())
    }
}

#[inline(never)]
pub(crate) fn times<W: Word>(a: &Poly<W>, b: &Poly<W>) -> Poly<W> {
    let mut sum = Sum::default();
    sum.add(&Spread::of(a), &Spread::of(b));
    sum.reduce()
}

/// The sum of the products a[i] b[i], for lists of one length.
#[inline(never)]
pub(crate) fn dot<W: Word>(a: &[Poly<W>], b: &[Poly<W>]) -> Poly<W> {
    let (mut sum, mut x, mut y) = (Sum::default(), Spread::default(), Spread::default());
    for i in 0..a.len() {
        x.set(&a[i]);
        y.set(&b[i]);
        sum.add(&x, &y);
    }
    sum.reduce()
}

/// The polynomial with the bits of an element of K.
fn lift<W: Word>(a: &K) -> Poly<W> {
    let mut out = zero();
    for i in 0..256 {
        out[i] = W::of((a.0[i / 64] >> (i % 64)) & 1);
    }
    out
}

/// A public element modulo 2.
pub(crate) fn low<W: Word>(a: &Poly<W>) -> K {
    let mut out = [0; 4];
    for i in 0..256 {
        out[i / 64] |= (a[i].wide() & 1) << (i % 64);
    }
    K(out)
}

/// The steps of Newton's rule that reach n bits from one.
fn steps(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}

/// h (2 - a h).
fn sharpen<W: Word>(a: &Poly<W>, h: &Poly<W>) -> Poly<W> {
    let mut rest = minus(&zero(), &times(a, h));
    rest[0] = rest[0].add(W::of(2));
    times(h, &rest)
}

/// 1 / a modulo 2^n, for a public unit.
pub(crate) fn inverse<W: Word>(a: &Poly<W>, n: usize) -> Poly<W> {
    let mut out = lift(&low(a).inverse());
    for _ in 0..steps(n) {
        out = sharpen(a, &out);
    }
    out
}

/// The modulus of E and its derivative at z, by Horner's rule.
fn modulus<W: Word>(e: Small, z: &Poly<W>) -> (Poly<W>, Poly<W>) {
    let (mut value, mut slope) = (*z, zero::<W>());
    value[0] = value[0].add(W::of((e.low as u64 >> (e.m - 1)) & 1));
    slope[0] = W::of(1);
    for i in 1..e.m {
        slope = plus(&times(&slope, z), &value);
        value = times(&value, z);
        value[0] = value[0].add(W::of((e.low as u64 >> (e.m - 1 - i)) & 1));
    }
    (value, slope)
}

/// See Lam::powers.
pub(crate) fn powers<W: Word>(e: Small, n: usize) -> Vec<Poly<W>> {
    let mut z = lift(&K::powers(e)[1]);
    let mut h = lift(&low(&modulus(e, &z).1).inverse());
    for _ in 0..steps(n) {
        let (value, slope) = modulus(e, &z);
        h = sharpen(&slope, &h);
        z = minus(&z, &times(&value, &h));
    }
    let mut out = vec![zero::<W>(); e.m];
    out[0][0] = W::of(1);
    for c in 1..e.m {
        out[c] = times(&out[c - 1], &z);
    }
    out
}

/// Polynomial i of s at 1 / X, modulo X^256 + 1.
#[inline(always)]
fn turned<W: Word>(s: &[u64], i: usize, out: &mut Poly<W>) {
    out[0] = W::of(s[256 * i]);
    for a in 1..256 {
        out[a] = W::default().sub(W::of(s[256 * (i + 1) - a]));
    }
}

/// Writes a polynomial into the lanes from to to - 1.
#[inline(always)]
fn copies<W: Word>(left: &mut Eight<W>, part: &[u64], from: usize, to: usize) {
    for a in 0..256 {
        left[a].0[from..to].fill(W::of(part[a]));
    }
}

/// Writes the first len polynomials of x into m lanes each.
#[inline(always)]
fn lay<W: Word>(left: &mut Eight<W>, x: &[u64], m: usize, len: usize) {
    for t in 0..len {
        copies(left, &x[256 * t..][..256], t * m, (t + 1) * m);
    }
}

/// The products of the polynomials of one plane of a run of x with those of all planes of s.
#[inline(always)]
fn meet<W: Word>(
    sum: &mut Long<W>,
    x: &[u64],
    right: &[Eight<W>],
    m: usize,
    left: &mut Eight<W>,
    room: &mut Room<W>,
) {
    let (n, side) = (x.len() / 256, 8 / m);
    sum.fill(Lanes::default());
    for call in 0..right.len() {
        lay(left, &x[256 * side * call..], m, least(n - side * call, side));
        room.add(sum, left, &right[call]);
    }
}

/// Adds lane j to coefficient a of plane c + j mod m.
#[inline(always)]
fn add_lanes<W: Word>(rows: &mut [Poly<W>], both: &Lanes<W>, a: usize, c: usize, m: usize) {
    for j in 0..8 {
        rows[c + j % m][a] = rows[c + j % m][a].add(both.0[j]);
    }
}

/// Adds the sums modulo X^256 + 1 to the planes from c on.
#[inline(always)]
fn gather<W: Word>(rows: &mut [Poly<W>], sum: &Long<W>, c: usize, m: usize) {
    for a in 0..256 {
        add_lanes(rows, &sum[a].sub(sum[256 + a]), a, c, m);
    }
}

/// Writes a polynomial from place at on.
#[inline(always)]
fn write<W: Word>(out: &mut [u64], at: usize, row: &Poly<W>) {
    for a in 0..256 {
        out[at + a] = row[a].wide();
    }
}

/// Lane j works on plane j mod m of s, and 8 / m polynomials of s go side by side.
#[inline(never)]
fn star_on<W: Word>(e: Small, x: &[u64], s: &[u64]) -> Vec<u64> {
    let n = s.len() / e.m / 256;
    let (m, count, mut room) = (e.m, x.len() / e.m / n, Room::new());
    let (side, mut out) = (8 / m, vec![0; m * count]);
    let mut right = vec![zero::<Lanes<W>>(); n.div_ceil(side)];
    let (mut left, mut sum) = (vec![zero::<Lanes<W>>(); 1], vec![[Lanes::default(); 512]; 1]);
    let mut rows = vec![zero::<W>(); 2 * m - 1];
    for i in 0..n * m {
        let (d, l) = (i / n, i % n);
        turned(s, i, &mut rows[0]);
        eight::put(&mut right[l / side], l % side * m + d, &rows[0]);
    }
    for g in 0..count / 256 {
        rows.fill(zero());
        for c in 0..m {
            let run = &x[n * count * c + 256 * n * g..][..256 * n];
            meet(&mut sum[0], run, &right, m, &mut left[0], &mut room);
            gather(&mut rows, &sum[0], c, m);
        }
        lower(e, &mut rows);
        for c in 0..m {
            write(&mut out, c * count + 256 * g, &rows[c]);
        }
    }
    right.zeroize();
    left.zeroize();
    sum.zeroize();
    rows.zeroize();
    out
}

/// Reads the planes of a group of 256 lanes of points.
pub(crate) fn planes<W: Word>(points: &[u64], group: usize, out: &mut [Poly<W>]) {
    let count = points.len() / out.len();
    for c in 0..out.len() {
        out[c] = read(&points[c * count + 256 * group..(c + 1) * count]);
    }
}

/// Adds the products of two planes lane by lane.
#[inline(always)]
fn add_each<W: Word>(to: &mut Poly<W>, x: &Poly<W>, y: &Poly<W>) {
    for a in 0..256 {
        to[a] = to[a].add(x[a].mul(y[a]));
    }
}

/// Adds the products of x and y lane by lane, on the planes of 1 to z^(2m - 2).
pub(crate) fn add_products<W: Word>(to: &mut [Poly<W>], x: &[Poly<W>], y: &[Poly<W>]) {
    for c in 0..x.len() {
        for d in 0..y.len() {
            add_each(&mut to[c + d], &x[c], &y[d]);
        }
    }
}

/// Subtracts the plane top times the low terms of the modulus, from plane at on.
#[inline(always)]
fn sub_low<W: Word>(e: Small, rows: &mut [Poly<W>], top: &Poly<W>, at: usize) {
    for c in 0..e.m {
        if (e.low >> c) & 1 == 1 {
            rows[at + c] = minus(&rows[at + c], top);
        }
    }
}

/// Turns the planes of z^m to z^(2m - 2) into planes below z^m.
pub(crate) fn lower<W: Word>(e: Small, rows: &mut [Poly<W>]) {
    for k in 0..e.m - 1 {
        let top = rows[2 * e.m - 2 - k];
        sub_low(e, rows, &top, e.m - 2 - k);
    }
}

/// Adds a polynomial to the first lanes of a plane.
#[inline(always)]
fn add_row<W: Word>(plane: &mut [u64], row: &Poly<W>) {
    for i in 0..least(plane.len(), 256) {
        plane[i] = plane[i].wrapping_add(row[i].wide());
    }
}

fn product_on<W: Word>(e: Small, out: &mut [u64], x: &[u64], y: &[u64]) {
    let (m, count) = (e.m, out.len() / e.m);
    let (mut rows, mut a, mut b) = (vec![zero::<W>(); 2 * m - 1], vec![zero(); m], vec![zero(); m]);
    for g in 0..count.div_ceil(256) {
        planes(x, g, &mut a);
        planes(y, g, &mut b);
        rows.fill(zero());
        add_products(&mut rows, &a, &b);
        lower(e, &mut rows);
        for c in 0..m {
            add_row(&mut out[c * count + 256 * g..(c + 1) * count], &rows[c]);
        }
    }
    rows.zeroize();
    a.zeroize();
    b.zeroize();
}

/// Adds x y in the Galois ring, lane by lane, for points modulo 2^n. Only the low n bits of the result count.
pub fn add_product(e: Small, out: &mut [u64], x: &[u64], y: &[u64], n: usize) {
    if n <= 32 { product_on::<u32>(e, out, x, y) } else { product_on::<u64>(e, out, x, y) }
}

/// The points of a star modulo 2^n: for each run of x with as many lanes as s the 256 coefficients of the sum over l of
/// x_l(X) s_l(1 / X) modulo X^256 + 1. All vectors have m planes, and only the low n bits of the result count.
pub fn star(e: Small, x: &[u64], s: &[u64], n: usize) -> Vec<u64> {
    assert!(!s.is_empty() && s.len().is_multiple_of(256 * e.m) && x.len().is_multiple_of(s.len()));
    if n <= 32 { star_on::<u32>(e, x, s) } else { star_on::<u64>(e, x, s) }
}

/// An element of Lambda as a run stores it: coefficient a of x^a, modulo 2^n. Wiping needs Copy.
#[derive(Clone, Copy)]
#[cfg_attr(any(test, feature = "lab"), derive(Debug, PartialEq, Eq))]
pub struct Lam(pub [u64; 256]);

impl Default for Lam {
    fn default() -> Lam {
        Lam::ZERO
    }
}

impl DefaultIsZeroes for Lam {}

#[inline(never)]
fn pack_on<W: Word>(z: &[Lam], planes: &[u64], count: usize, at: usize, n: usize) -> Lam {
    let mut sum = Sum::default();
    for c in 0..z.len() {
        let plane = &planes[c * count + at..(c + 1) * count];
        sum.add(&Spread::<W>::of(&read(&z[c].0)), &Spread::of(&read(plane)));
    }
    Lam::of(&sum.reduce(), n)
}

fn powers_on<W: Word>(e: Small, n: usize) -> Vec<Lam> {
    let (z, mut out) = (powers::<W>(e, n), Vec::with_capacity(e.m));
    for c in 0..e.m {
        out.push(Lam::of(&z[c], n));
    }
    out
}

impl Lam {
    /// Zero.
    pub const ZERO: Lam = Lam([0; 256]);

    pub(crate) fn of<W: Word>(a: &Poly<W>, n: usize) -> Lam {
        let mut out = [0; 256];
        for i in 0..256 {
            out[i] = a[i].wide() & ((1 << n) - 1);
        }
        Lam(out)
    }

    /// a + b.
    pub fn plus(&self, b: &Lam, n: usize) -> Lam {
        Lam::of(&plus(&self.0, &b.0), n)
    }

    /// a - b.
    pub fn minus(&self, b: &Lam, n: usize) -> Lam {
        Lam::of(&minus(&self.0, &b.0), n)
    }

    /// a b.
    pub fn times(&self, b: &Lam, n: usize) -> Lam {
        if n <= 32 {
            Lam::of(&times::<u32>(&read(&self.0), &read(&b.0)), n)
        } else {
            Lam::of(&times(&self.0, &b.0), n)
        }
    }

    /// The next element of a stream: 256 values of n bits, packed.
    pub fn draw(s: &mut Stream, n: usize) -> Lam {
        let (mut bytes, mut out) = (vec![0u8; 32 * n], Lam::ZERO);
        s.squeeze(&mut bytes);
        if let Ok(values) = crate::wire::take_wide(&bytes, 256, n) {
            out.0.copy_from_slice(&values);
        }
        out
    }

    /// The images of 1, z, ..., z^(m - 1): the powers of the root of the modulus of E that lies over K::powers.
    pub fn powers(e: Small, n: usize) -> Vec<Lam> {
        if n <= 32 { powers_on::<u32>(e, n) } else { powers_on::<u64>(e, n) }
    }

    /// powers for 32 bits, from a stored root.
    #[cfg(feature = "firm")]
    pub(crate) fn basis(e: Small) -> Vec<Lam> {
        let (z, mut out) = (&roots::ROOTS[e.m.trailing_zeros() as usize - 1], vec![Lam::ZERO; e.m]);
        (out[0].0[0], out[1]) = (1, Lam::of(z, 32));
        for c in 2..e.m {
            out[c] = Lam::of(&times(&read(&out[c - 1].0), z), 32);
        }
        out
    }

    /// The image of an element of the Galois ring, from powers.
    pub fn embed(z: &[Lam], a: &Element, n: usize) -> Lam {
        let mut out = zero();
        for c in 0..z.len() {
            add_scaled(&mut out, &z[c].0, a[c]);
        }
        Lam::of(&out, n)
    }

    /// The sum over c of z^c times the polynomial whose coefficients are the 256 lanes from lane at on in plane c, for
    /// planes of count lanes, with zeros past their ends.
    pub fn pack(z: &[Lam], planes: &[u64], count: usize, at: usize, n: usize) -> Lam {
        if n <= 32 {
            pack_on::<u32>(z, planes, count, at, n)
        } else {
            pack_on::<u64>(z, planes, count, at, n)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gr;
    use crate::hash;

    fn schoolbook(a: &Lam, b: &Lam, n: usize) -> Lam {
        let mut wide = [0u64; 512];
        for i in 0..256 {
            for j in 0..256 {
                wide[i + j] = wide[i + j].wrapping_add(a.0[i].wrapping_mul(b.0[j]));
            }
        }
        for k in (256..512).rev() {
            for low in [0, 2, 5, 10] {
                wide[k - 256 + low] = wide[k - 256 + low].wrapping_sub(wide[k]);
            }
        }
        Lam::of(&read::<u64>(&wide), n)
    }

    #[test]
    fn products_follow_the_schoolbook_rule() {
        let mut s = hash::oracle("seed-engine/test", &[]);
        for n in [17, 41] {
            let (a, b, mut one) = (Lam::draw(&mut s, n), Lam::draw(&mut s, n), Lam::ZERO);
            one.0[0] = 1;
            assert_eq!(a.times(&b, n), schoolbook(&a, &b, n));
            assert_eq!(Lam::of(&inverse(&a.0, n), n).times(&a, n), one);
            let (mut x, mut y, mut sum) =
                (vec![Default::default(); 256], vec![Default::default(); 256], vec![Default::default(); 512]);
            let (x, y): (&mut eight::Eight<u64>, &mut eight::Eight<u64>) =
                ((&mut x[..]).try_into().unwrap(), (&mut y[..]).try_into().unwrap());
            let sum: &mut eight::Long<u64> = (&mut sum[..]).try_into().unwrap();
            [(3, &a, &b), (7, &b, &b)]
                .iter()
                .for_each(|(l, a, b)| (eight::put(x, *l, &a.0), eight::put(y, *l, &b.0)).0);
            eight::Room::new().add(sum, x, y);
            assert_eq!(Lam::of(&eight::take(&reduce(sum), 3), n), a.times(&b, n));
            assert_eq!(Lam::of(&eight::total(sum), n), a.plus(&b, n).times(&b, n));
        }
    }

    #[test]
    fn the_galois_ring_lies_in_the_check_ring() {
        let mut s = hash::oracle("seed-engine/test", &[]);
        for (holders, n) in [(3, 17), (5, 17), (25, 17), (3, 41), (5, 41), (25, 41)] {
            let (e, v) = (Small::of(holders), Lam::draw(&mut s, n).0);
            let (z, a, b) =
                (Lam::powers(e, n), core::array::from_fn(|c| v[c]), core::array::from_fn(|c| v[8 + c]));
            assert_eq!(low(&z[1].0), K::powers(e)[1]);
            let product = Lam::embed(&z, &a, n).times(&Lam::embed(&z, &b, n), n);
            assert_eq!(product, Lam::embed(&z, &gr::mul(e, &a, &b), n));
            let planes: Vec<u64> = (0..300 * e.m).map(|i| v[i % 251]).collect();
            let mut want = Lam::ZERO;
            for i in 0..44 {
                let (point, mut shift) =
                    (core::array::from_fn(|c| planes[300 * (c % e.m) + 256 + i]), Lam::ZERO);
                shift.0[i] = 1;
                want = want.plus(&Lam::embed(&z, &point, n).times(&shift, n), n);
            }
            assert_eq!(Lam::pack(&z, &planes, 300, 256, n), want);
        }
    }

    #[cfg(feature = "firm")]
    #[test]
    fn the_stored_roots_are_the_computed_ones() {
        [3, 5, 25].map(Small::of).iter().for_each(|&e| assert_eq!(Lam::basis(e), Lam::powers(e, 32)));
    }

    #[test]
    fn stars_follow_the_definition() {
        let mut s = hash::oracle("seed-engine/test", &[]);
        for (holders, n) in [(3, 17), (5, 41), (25, 17)] {
            let e = Small::of(holders);
            let mut draw =
                |count: usize| (0..count).flat_map(|_| Lam::draw(&mut s, n).0).collect::<Vec<u64>>();
            let (x, key) = (draw(10 * e.m), draw(5 * e.m));
            let point = |v: &[u64], i: usize| {
                core::array::from_fn(|c| if c < e.m { v[v.len() / e.m * c + i] } else { 0 })
            };
            let got = star(e, &x, &key, n);
            for (g, i) in [(0, 0), (0, 255), (1, 1), (1, 77)] {
                let mut want = [0; 8];
                for at in 0..1280 {
                    let (l, b) = (at / 256, at % 256);
                    let p = gr::mul(e, &point(&x, 1280 * g + 256 * l + (b + i) % 256), &point(&key, at));
                    want =
                        if b + i < 256 { gr::sub(&want, &gr::sub(&[0; 8], &p)) } else { gr::sub(&want, &p) };
                }
                let mask = |p: [u64; 8]| p.map(|c| c & gr::mask(n));
                assert_eq!(mask(point(&got, 256 * g + i)), mask(want));
            }
        }
    }
}
