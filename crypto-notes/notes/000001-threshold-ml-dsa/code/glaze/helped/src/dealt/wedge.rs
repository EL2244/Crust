//! One run of the wedge dealing (proofs/wedge-dealing.md, section 1). A dealer serves the T - 1 other places at a degree
//! e. The list U holds s = T - e - 2 of them, and its member number i has the column e_i. Each other receiver p has the
//! column with the entries -l_p(u_i), for the Lagrange weights l_p over these e + 1 receivers. Each set B of a
//! receivers has one value w_B, and h_B is the wedge of the columns of B by rising places. Sets B stand in the
//! lexicographic order of their places. Coordinates are sets J of indices below s, ordered as the numbers with the
//! bits of J: those of size a - 1 number the sharings, and those of size a the listing.
use super::fp;
use super::fp::Fp;
use super::gf;
use super::gf::Lanes;
use zeroize::Zeroize;

/// A public scalar.
pub trait Public: Copy {}
impl Public for Fp {}
impl Public for u8 {}

/// A sum that can be wiped.
pub trait Wiped: Copy + Zeroize {}
impl Wiped for fp::Loose {}
impl Wiped for Lanes {}

/// What a run deals in: secret cells, on which public scalars act.
pub trait Cell: Copy + Zeroize {
    /// The field of the points.
    type Scalar: Public;
    /// A cell that is laid out for many products.
    type Ready;
    /// A sum of cells and products.
    type Sum: Wiped;
    /// The cell zero.
    const ZERO: Self;
    /// The point 0.
    const ORIGIN: Self::Scalar;
    /// The scalar one.
    const UNIT: Self::Scalar;
    /// The sum.
    fn plus(self, b: Self) -> Self;
    /// The difference.
    fn minus(self, b: Self) -> Self;
    /// Lays a cell out.
    fn ready(self) -> Self::Ready;
    /// The product with a public scalar.
    fn apply(x: &Self::Ready, a: Self::Scalar) -> Self;
    /// A cell as a sum.
    fn open(self) -> Self::Sum;
    /// The sum with this product.
    fn gather(sum: Self::Sum, x: &Self::Ready, a: Self::Scalar) -> Self::Sum;
    /// The cell of a sum.
    fn close(sum: Self::Sum) -> Self;
    /// The point of a place.
    fn point(place: usize) -> Self::Scalar;
    /// The weights of the points xs in interpolation at x.
    #[cfg(test)]
    fn weights(xs: &[Self::Scalar], x: Self::Scalar) -> Vec<Self::Scalar>;
    /// Minus a.
    fn neg(a: Self::Scalar) -> Self::Scalar;
    /// a - b.
    fn gap(a: Self::Scalar, b: Self::Scalar) -> Self::Scalar;
    /// a b.
    fn product(a: Self::Scalar, b: Self::Scalar) -> Self::Scalar;
    /// The inverse.
    fn inverse(a: Self::Scalar) -> Self::Scalar;
}

impl Cell for Fp {
    type Scalar = Fp;
    type Ready = Fp;
    type Sum = fp::Loose;
    const ZERO: Fp = Fp::ZERO;
    const ORIGIN: Fp = Fp::ZERO;
    const UNIT: Fp = Fp::ONE;
    fn plus(self, b: Fp) -> Fp {
        self + b
    }
    fn minus(self, b: Fp) -> Fp {
        self - b
    }
    fn ready(self) -> Fp {
        self
    }
    fn apply(x: &Fp, a: Fp) -> Fp {
        *x * a
    }
    fn open(self) -> fp::Loose {
        fp::Loose::of(self)
    }
    #[inline(always)]
    fn gather(sum: fp::Loose, x: &Fp, a: Fp) -> fp::Loose {
        sum.with(*x, a)
    }
    #[inline(always)]
    fn close(sum: fp::Loose) -> Fp {
        sum.reduce()
    }
    fn point(place: usize) -> Fp {
        Fp::small(place as u64 + 1)
    }
    #[cfg(test)]
    fn weights(xs: &[Fp], x: Fp) -> Vec<Fp> {
        fp::weights(xs, x)
    }
    fn neg(a: Fp) -> Fp {
        -a
    }
    fn gap(a: Fp, b: Fp) -> Fp {
        a - b
    }
    fn product(a: Fp, b: Fp) -> Fp {
        a * b
    }
    fn inverse(a: Fp) -> Fp {
        a.inverse()
    }
}

impl Cell for Lanes {
    type Scalar = u8;
    /// The multiples by the scalars 0 to 7, and by 0, 8, 16 and 24.
    type Ready = [Lanes; 12];
    type Sum = Lanes;
    const ZERO: Lanes = [0; gf::SMALL];
    const ORIGIN: u8 = 0;
    const UNIT: u8 = 1;
    #[inline(always)]
    fn plus(self, b: Lanes) -> Lanes {
        [self[0] ^ b[0], self[1] ^ b[1], self[2] ^ b[2], self[3] ^ b[3], self[4] ^ b[4]]
    }
    #[inline(always)]
    fn minus(self, b: Lanes) -> Lanes {
        self.plus(b)
    }
    #[inline(always)]
    fn ready(self) -> [Lanes; 12] {
        let mut out = [Lanes::ZERO; 12];
        out[1] = self;
        out[2] = gf::double(&out[1]);
        out[4] = gf::double(&out[2]);
        out[9] = gf::double(&out[4]);
        out[10] = gf::double(&out[9]);
        out[3] = out[1].plus(out[2]);
        out[5] = out[1].plus(out[4]);
        out[6] = out[2].plus(out[4]);
        out[7] = out[3].plus(out[4]);
        out[11] = out[9].plus(out[10]);
        out
    }
    #[inline(always)]
    fn apply(x: &[Lanes; 12], a: u8) -> Lanes {
        x[(a & 7) as usize].plus(x[8 + ((a >> 3) & 3) as usize])
    }
    fn open(self) -> Lanes {
        self
    }
    #[inline(always)]
    fn gather(sum: Lanes, x: &[Lanes; 12], a: u8) -> Lanes {
        sum.plus(Lanes::apply(x, a))
    }
    fn close(sum: Lanes) -> Lanes {
        sum
    }
    fn point(place: usize) -> u8 {
        place as u8 + 1
    }
    #[cfg(test)]
    fn weights(xs: &[u8], x: u8) -> Vec<u8> {
        gf::weights(xs, x)
    }
    fn neg(a: u8) -> u8 {
        a
    }
    fn gap(a: u8, b: u8) -> u8 {
        a ^ b
    }
    fn product(a: u8, b: u8) -> u8 {
        gf::mul(a, b)
    }
    fn inverse(a: u8) -> u8 {
        gf::inverse(a)
    }
}

const fn pascal() -> [[u32; 32]; 32] {
    let mut out = [[0; 32]; 32];
    let mut n = 0;
    while n < 32 {
        out[n][0] = 1;
        let mut k = 1;
        while k <= n {
            out[n][k] = out[n - 1][k - 1] + out[n - 1][k];
            k += 1;
        }
        n += 1;
    }
    out
}

const PASCAL: [[u32; 32]; 32] = pascal();

/// C(n, k) for n and k below 32.
pub fn choose(n: usize, k: usize) -> usize {
    PASCAL[n][k] as usize
}

/// The place of a set among the sets of its size, ordered as numbers.
fn rank(set: u32) -> usize {
    let (mut left, mut out, mut k) = (set, 0, 1);
    while left != 0 {
        out += choose(left.trailing_zeros() as usize, k);
        left &= left - 1;
        k += 1;
    }
    out
}

/// The next number with as many bits set.
fn next(set: u32) -> u32 {
    if set == 0 {
        return 0;
    }
    let (low, up) = (set.trailing_zeros(), set + (set & set.wrapping_neg()));
    up | ((set ^ up) >> (low + 2))
}

/// Whether an odd number of members of a set lie below x.
fn odd_below(set: u32, x: usize) -> bool {
    (set & ((1 << x) - 1)).count_ones() % 2 == 1
}

/// All sets of k among the listed places, each with the further places more, in lexicographic order.
fn subsets(from: &[usize], k: usize, more: u32) -> Vec<u32> {
    let (n, mut pick) = (from.len(), Vec::with_capacity(k));
    let mut out = Vec::with_capacity(choose(n, k));
    for i in 0..k {
        pick.push(i);
    }
    for _ in 0..choose(n, k) {
        let mut set = more;
        for i in 0..k {
            set |= 1 << from[pick[i]];
        }
        out.push(set);
        let mut i = k;
        while i > 0 && pick[i - 1] == n - k + i - 1 {
            i -= 1;
        }
        if i > 0 {
            pick[i - 1] += 1;
            for j in i..k {
                let after = pick[j - 1] + 1;
                pick[j] = after;
            }
        }
    }
    out
}

/// For each set A of k - 1 among m - 1 symbols and each index i below s outside A: the place of A with i among the sets
/// of k symbols, and 2 i, plus one if an odd number of members of A lie above i.
struct Table {
    starts: Vec<u32>,
    moves: Vec<(u32, u8)>,
}

impl Table {
    fn new(m: usize, s: usize, k: usize) -> Table {
        let count = if k == 0 { 0 } else { choose(m - 1, k - 1) };
        let (mut starts, mut moves) = (Vec::with_capacity(count + 1), Vec::with_capacity(count * s));
        let mut set = if k == 0 { 0 } else { (1u32 << (k - 1)) - 1 };
        for _ in 0..count {
            starts.push(moves.len() as u32);
            for i in 0..s {
                if (set >> i) & 1 == 0 {
                    let odd = (set >> i).count_ones() % 2;
                    moves.push((rank(set | 1 << i) as u32, 2 * i as u8 + odd as u8));
                }
            }
            set = next(set);
        }
        starts.push(moves.len() as u32);
        Table { starts, moves }
    }
}

/// The public shape of a run. Inside, the members of U are the symbols 0 to s - 1, and the other receivers follow.
pub struct Wedge<C: Cell> {
    t: usize,
    dealer: usize,
    s: usize,
    a: usize,
    /// The symbol of each place.
    symbols: Vec<usize>,
    /// The points of the receivers outside U, and the inverse products of their differences.
    points: Vec<C::Scalar>,
    below: Vec<C::Scalar>,
    /// For each of them and each index, the entry of its column and minus this entry.
    columns: Vec<C::Scalar>,
    low: Table,
}

/// The inverse of the product of x_j - x_l over all l other than j, for each j, by one inversion.
fn denominators<C: Cell>(xs: &[C::Scalar]) -> Vec<C::Scalar> {
    let (n, mut all) = (xs.len(), C::UNIT);
    let (mut each, mut out) = (Vec::with_capacity(n), Vec::with_capacity(n));
    for j in 0..n {
        let mut x = C::UNIT;
        for l in 0..n {
            if l != j {
                x = C::product(x, C::gap(xs[j], xs[l]));
            }
        }
        out.push(all);
        each.push(x);
        all = C::product(all, x);
    }
    all = C::inverse(all);
    for j in (0..n).rev() {
        out[j] = C::product(out[j], all);
        all = C::product(all, each[j]);
    }
    out
}

impl<C: Cell> Wedge<C> {
    /// For t places, the dealer's place, the degree, the size a of the sets B and the list U. It panics unless t is at
    /// most 31, U holds t - degree - 2 distinct receivers, and a lies between 1 and their count plus one.
    pub fn new(t: usize, dealer: usize, degree: usize, a: usize, u: &[usize]) -> Wedge<C> {
        let s = u.len();
        assert!(t <= 31 && dealer < t && s + degree + 2 == t && 1 <= a && a <= s + 1);
        let (mut symbols, mut points) = (vec![t; t], Vec::with_capacity(degree + 1));
        for i in 0..s {
            assert!(u[i] != dealer && symbols[u[i]] == t);
            symbols[u[i]] = i;
        }
        for p in 0..t {
            if p != dealer && symbols[p] == t {
                let symbol = s + points.len();
                symbols[p] = symbol;
                points.push(C::point(p));
            }
        }
        let (below, low) = (denominators::<C>(&points), Table::new(t - 1, s, a - 1));
        let columns = vec![C::ORIGIN; 2 * s * points.len()];
        let mut out = Wedge { t, dealer, s, a, symbols, points, below, columns, low };
        for i in 0..s {
            let weights = out.weights(C::point(u[i]));
            for r in 0..weights.len() {
                out.columns[2 * (s * r + i)] = C::neg(weights[r]);
                out.columns[2 * (s * r + i) + 1] = weights[r];
            }
        }
        out
    }

    /// The weights of the receivers outside U in interpolation at x.
    fn weights(&self, x: C::Scalar) -> Vec<C::Scalar> {
        let (n, mut out, mut run) = (self.points.len(), self.below.clone(), C::UNIT);
        for j in 0..n {
            out[j] = C::product(out[j], run);
            run = C::product(run, C::gap(x, self.points[j]));
        }
        run = C::UNIT;
        for j in (0..n).rev() {
            out[j] = C::product(out[j], run);
            run = C::product(run, C::gap(x, self.points[j]));
        }
        out
    }

    /// The sharings of the run.
    pub fn sharings(&self) -> usize {
        choose(self.s, self.a - 1)
    }

    /// The values that the dealer lists.
    pub fn listed(&self) -> usize {
        choose(self.s, self.a)
    }

    /// The places but the dealer and p, rising.
    fn others(&self, p: usize) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.t);
        for l in 0..self.t {
            if l != self.dealer && l != p {
                out.push(l);
            }
        }
        out
    }

    /// The sets B, as masks of places without the dealer.
    pub fn sets(&self) -> Vec<u32> {
        subsets(&self.others(self.dealer), self.a, 0)
    }

    /// Those that hold the receiver p, in the same order.
    pub fn sets_of(&self, p: usize) -> Vec<u32> {
        assert!(p < self.t && p != self.dealer);
        subsets(&self.others(p), self.a - 1, 1 << p)
    }

    /// The symbols of a set of places, and whether sorting them turns the sign.
    fn turned(&self, set: u32) -> (u32, bool) {
        let (mut left, mut out, mut odd) = (set, 0u32, 0);
        while left != 0 {
            let x = self.symbols[left.trailing_zeros() as usize];
            odd += (out >> x).count_ones();
            out |= 1 << x;
            left &= left - 1;
        }
        (out, odd % 2 == 1)
    }

    /// Puts the column of each receiver outside U in place of its symbol, from the last one down. x is an alternating
    /// tensor of order k on all symbols. The result, one on the first s, is appended to out, and x is left at zero.
    fn gamma(&self, k: usize, table: &Table, x: &mut [C::Sum], out: &mut Vec<C>) {
        for r in (self.s..self.t - 1).rev() {
            let (from, count) = (choose(r, k), if k == 0 { 0 } else { choose(r, k - 1) });
            let column = &self.columns[2 * self.s * (r - self.s)..2 * self.s * (r - self.s + 1)];
            for i in 0..count {
                let value = C::close(x[from + i]).ready();
                let moves = &table.moves[table.starts[i] as usize..table.starts[i + 1] as usize];
                for at in 0..moves.len() {
                    let (to, entry) = (moves[at].0 as usize, moves[at].1 as usize);
                    x[to] = C::gather(x[to], &value, column[entry]);
                }
            }
        }
        for j in 0..choose(self.s, k) {
            out.push(C::close(x[j]));
        }
        for j in 0..x.len() {
            x[j].zeroize();
        }
    }

    /// For each set, the place and sign of its value in the tensor that lacks the symbols of without.
    fn places(&self, sets: &[u32], without: u32) -> Vec<(u32, bool)> {
        let mut out = Vec::with_capacity(sets.len());
        for b in 0..sets.len() {
            let (set, odd) = self.turned(sets[b]);
            let below = (set & without.wrapping_sub(1)).count_ones() % 2 == 1;
            out.push((rank(set ^ without) as u32, odd != (without != 0 && below)));
        }
        out
    }

    /// Lays each run out at these places, and applies gamma.
    fn each(&self, k: usize, table: &Table, places: &[(u32, bool)], w: &[C]) -> Vec<C> {
        let (runs, mut x) = (w.len() / places.len(), vec![C::ZERO.open(); choose(self.t - 1, k)]);
        let mut out = Vec::with_capacity(runs * choose(self.s, k));
        for n in 0..runs {
            for b in 0..places.len() {
                let value = w[n * places.len() + b];
                x[places[b].0 as usize] = if places[b].1 { C::ZERO.minus(value) } else { value }.open();
            }
            self.gamma(k, table, &mut x, &mut out);
        }
        out
    }

    /// The listing, from the values of all sets. This call and the next two take several runs one after the other.
    pub fn list(&self, w: &[C]) -> Vec<C> {
        if self.a > self.s {
            return Vec::new();
        }
        self.each(self.a, &Table::new(self.t - 1, self.s, self.a), &self.places(&self.sets(), 0), w)
    }

    /// The draft of the receiver p, from the values of the sets that hold it.
    pub fn draft(&self, p: usize, w: &[C]) -> Vec<C> {
        self.each(self.a - 1, &self.low, &self.places(&self.sets_of(p), 1 << self.symbols[p]), w)
    }

    /// For each set and each member outside U: the set, the place of the set without it, and twice the member's number,
    /// plus one if the sign turns.
    fn members(&self) -> Vec<(u32, u32, u8)> {
        let (sets, outside) = (self.sets(), self.points.len());
        let mut out = Vec::with_capacity(outside * choose(self.t - 2, self.a - 1));
        for b in 0..sets.len() {
            let (set, odd) = self.turned(sets[b]);
            let mut left = set >> self.s;
            while left != 0 {
                let r = left.trailing_zeros() as usize;
                let turns = odd != odd_below(set, self.s + r);
                out.push((b as u32, rank(set ^ (1 << (self.s + r))) as u32, 2 * r as u8 + turns as u8));
                left &= left - 1;
            }
        }
        out
    }

    /// The values of the polynomials at a place, or at 0 for None, from the values of all sets.
    pub fn value(&self, at: Option<usize>, w: &[C]) -> Vec<C> {
        let mut all = self.values(&[at], w);
        all.swap_remove(0)
    }

    /// The same for several points.
    pub fn values(&self, at: &[Option<usize>], w: &[C]) -> Vec<Vec<C>> {
        let (members, sets) = (self.members(), choose(self.t - 1, self.a));
        let mut x = vec![C::ZERO.open(); choose(self.t - 1, self.a - 1)];
        let (runs, mut all) = (w.len() / sets, Vec::with_capacity(at.len()));
        for i in 0..at.len() {
            let (weights, mut both) = (self.weights(point::<C>(at[i])), Vec::new());
            for r in 0..weights.len() {
                both.push(weights[r]);
                both.push(C::neg(weights[r]));
            }
            let mut out = Vec::with_capacity(runs * self.sharings());
            for n in 0..runs {
                contract(&members, &both, &w[n * sets..(n + 1) * sets], &mut x);
                self.gamma(self.a - 1, &self.low, &mut x, &mut out);
            }
            all.push(out);
        }
        all
    }

    /// What the place p subtracts from its draft: for each coordinate that lacks its index, in order, the coordinate,
    /// the place of the listed value and whether this value counts with a minus sign. It is empty outside U.
    pub fn reads(&self, p: usize) -> Vec<(usize, usize, bool)> {
        let (i, mut out, mut set) = (self.symbols[p], Vec::new(), (1u32 << (self.a - 1)) - 1);
        for j in 0..if i < self.s { self.sharings() } else { 0 } {
            if (set >> i) & 1 == 0 {
                out.push((j, rank(set | 1 << i), odd_below(set, i)));
            }
            set = next(set);
        }
        out
    }
}

/// The point of a place, or 0.
fn point<C: Cell>(at: Option<usize>) -> C::Scalar {
    match at {
        Some(place) => C::point(place),
        None => C::ORIGIN,
    }
}

/// Adds to x the weighted sum of the tensors behind the drafts of the receivers outside U.
fn contract<C: Cell>(members: &[(u32, u32, u8)], both: &[C::Scalar], w: &[C], x: &mut [C::Sum]) {
    let (mut last, mut value) = (0, w[0].ready());
    for m in 0..members.len() {
        let (b, to, entry) = members[m];
        if b != last {
            (last, value) = (b, w[b as usize].ready());
        }
        x[to as usize] = C::gather(x[to as usize], &value, both[entry as usize]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::fmt::Debug;

    /// All points of a run lie on polynomials of its degree, with the dealer's values at 0 and at each place.
    fn fits<C: Cell + PartialEq + Debug>(t: usize, degree: usize, a: usize, draw: &mut dyn FnMut() -> C) {
        let (s, dealer) = (t - degree - 2, (t + a) % t);
        let u: Vec<usize> = (0..s).map(|i| (dealer + 2 * t - 2 - i) % t).collect();
        let x = Wedge::<C>::new(t, dealer, degree, a, &u);
        let sets = x.sets();
        let w: Vec<C> = sets.iter().map(|_| draw()).collect();
        let listing = x.list(&w);
        assert_eq!((sets.len(), listing.len()), (choose(t - 1, a), x.listed()));
        let point = |p: usize| {
            let mine: Vec<_> = sets.iter().zip(&w).filter(|(b, _)| (*b >> p) & 1 == 1).collect();
            assert_eq!(x.sets_of(p), mine.iter().map(|m| *m.0).collect::<Vec<_>>());
            let mut out = x.draft(p, &mine.iter().map(|m| *m.1).collect::<Vec<_>>());
            for (j, at, minus) in x.reads(p) {
                out[j] = if minus { out[j].plus(listing[at]) } else { out[j].minus(listing[at]) };
            }
            out
        };
        let points: Vec<_> =
            (0..t).map(|p| if p == dealer { x.value(Some(p), &w) } else { point(p) }).collect();
        let xs: Vec<_> = (0..degree + 1).map(C::point).collect();
        for at in (0..t).map(Some).chain([None]) {
            let weights = C::weights(&xs, at.map_or(C::ORIGIN, C::point));
            let sum = |j| {
                (0..degree + 1).fold(C::ZERO, |y: C, p| y.plus(C::apply(&C::ready(points[p][j]), weights[p])))
            };
            let want: Vec<C> = (0..x.sharings()).map(sum).collect();
            assert_eq!(at.map_or(want.clone(), |p| points[p].clone()), want);
            if t < 12 || at.is_none() || at == Some(u[0]) {
                assert_eq!(x.value(at, &w), want);
            }
        }
        // The control: a draft with no part does not fit, where something is listed.
        if x.listed() > 0 {
            let mine: Vec<C> =
                sets.iter().zip(&w).filter(|(b, _)| (*b >> u[0]) & 1 == 1).map(|m| *m.1).collect();
            assert_ne!(x.draft(u[0], &mine), points[u[0]]);
        }
    }

    #[test]
    fn points_fit() {
        let mut s = pingo::hash::xof("pingo/test", &[b"wedge"]);
        let shapes =
            [(3, 1, 1), (5, 2, 1), (5, 2, 2), (7, 3, 2), (9, 4, 2), (9, 4, 3), (9, 2, 4), (25, 12, 4)];
        for (t, degree, a) in shapes {
            fits::<Fp>(t, degree, a, &mut || Fp::draw(&mut s));
            fits::<Lanes>(t, degree, a, &mut || gf::Big::draw(&mut s).0);
        }
    }

    /// With four receivers, degree 1 and a = 2, six keys give two lines for one listed value, a sum over minors.
    #[test]
    fn the_listing_is_the_sum_of_minors() {
        let x = Wedge::<Fp>::new(5, 0, 1, 2, &[3, 1]);
        let n = |v: i128| Fp::signed(v);
        // The columns of the places 1 to 4, with the points 3 and 5 outside U.
        let half = n(2).inverse();
        let h = [[n(0), n(1)], [-half, -n(3) * half], [n(1), n(0)], [-half, half]];
        let w = [n(2), n(3), n(5), n(7), n(11), n(13)];
        let pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        let minor = |(p, q): (usize, usize)| h[p][0] * h[q][1] - h[p][1] * h[q][0];
        let want = (0..6).fold(Fp::ZERO, |y, b| y + w[b] * minor(pairs[b]));
        assert_eq!((x.sharings(), x.list(&w)), (2, vec![want]));
    }
}
