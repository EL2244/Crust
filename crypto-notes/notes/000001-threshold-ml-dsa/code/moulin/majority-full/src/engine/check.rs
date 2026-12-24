//! The check of section 4 of specs/moulin-majority.md (Algorithm 2), run on the dealers' shares, together with the
//! test of Fit on all dealt values.
//!
//! A coin r_0 (γ_c) joins all logged relations into one claim <x, y> = z. Steps 2 and 3 cut x and y into k1
//! pieces and fold them into one piece with a second coin r_1. Steps 4 and 5 fold the k2 entries of that
//! piece into one with a third coin r_2, beside a dealt pair that masks them. Step 6 opens the three values
//! that are left. Beside them each party lists the combinations Comb: over output values modulo P on r_0 and
//! modulo q on r_q at each party of S, and over working values modulo P on r_0 at the dealers.
use core::hint::black_box;
use core::mem::replace;

use zeroize::DefaultIsZeroes;

use crate::coordinator::Relay;
use crate::dealt::Points;
use crate::field::{Element, Ext, Extended, Fp, Fq, Kp, Kq, P, Scalar, weigh};
use crate::link::{Link, Received};
use crate::program::Program;
use crate::quorum::Side;
use crate::ring::Held;
use crate::secret::Secret;
use crate::shamir::Fit;
use crate::wire::{Field, Name, Route, Vector, len, read_into, write_values};
use crate::{End, Test, check};

/// M_1 and M_2 (k1 and k2 here) for this many products. k1 is the power of 2 that makes k1 + k2 least, the
/// smaller on a tie, and k2 is the length of a piece.
pub fn pieces(products: usize) -> [usize; 2] {
    let mut k1 = 1;
    for log in 1..17usize {
        let next = 1 << log;
        if next + products.div_ceil(next) < k1 + products.div_ceil(k1) {
            k1 = next;
        }
    }
    [k1, products.div_ceil(k1)]
}

/// The counts of elements that steps 2 and 4 send: 2 k1 - 2 values of H in the first fold and 2 k2 in the
/// second.
pub fn sums(products: usize) -> [usize; 2] {
    let pieces = pieces(products);
    [2 * pieces[0] - 2, 2 * pieces[1]]
}

/// The number of coins r_0 to r_2, and of elements in the dealt pair (x_0, y_0).
const COINS: usize = 3;
const PAIR: usize = 2;

/// The count of working values modulo P that the check takes. These are the coins, the masks of step 2, the
/// pair, the masks of step 4 and a blind, in this order, with eight values for each element.
pub fn values(products: usize) -> usize {
    let sums = sums(products);
    8 * (COINS + PAIR + sums[0] + sums[1] + 1)
}

/// The check's working values modulo q: the sixteen values of the coin r_q.
pub const PLAIN_Q: usize = 16;

/// The fields of steps 1, 3 and 5, in which the dealers list their shares of a coin. In step 1 the list also
/// holds r_q beside r_0.
fn coins(first: bool) -> Vec<Field> {
    let mut entry = vec![Vector::values(8)];
    if first {
        entry.push(Vector::values_q(16));
    }
    vec![Field::of(Route::Listed, entry).from(Side::Dealers)]
}

/// The field of step 2 or step 4, for this many elements.
fn summed(count: usize) -> Vec<Field> {
    vec![Field::revealed(8 * count)]
}

/// The fields of step 6. Every party sends the echo `Name::Gate` with its two combinations over output
/// values. A dealer adds its shares of x, y and z and its combination over working values.
fn gate() -> Vec<Field> {
    let (p, q) = (Vector::values(8), Vector::values_q(16));
    vec![Field::of(Route::Echo(Name::Gate), vec![p, q, Vector::values(24), p]).with_other_entry(vec![p, q])]
}

/// Steps 1 to 6 at a party of S, once the reply to the program's last Reveal has arrived. All shares are
/// erased before the message of the final echo leaves.
pub async fn run(link: &mut Link, program: Program, points: Points) -> Result<(), End> {
    let products = program.closed();
    let (counts, mut check) = (sums(products), clearing!(Check::new(products, points)));
    let first = first_coins(&link.exchange(coins(true), vec![check.listed(0)]).await?)?;
    let data = clearing!(check.first(link, first, program));
    let sums = link.exchange(summed(counts[0]), vec![data]).await?;
    let r = coin(&link.exchange(coins(false), vec![check.listed(1)]).await?)?;
    let data = clearing!(check.second(link, &sums.values(0), r));
    let sums = link.exchange(summed(counts[1]), vec![data]).await?;
    let r = last_coin(&link.exchange(coins(false), vec![check.listed(2)]).await?, products)?;
    let data = clearing!(check.last(&sums.values(0), r));
    test(&link.exchange(gate(), vec![data]).await?)
}

/// The same at the coordinator, which makes each test before its reply leaves.
pub async fn follow(relay: &mut Relay, program: Program) -> Result<(), End> {
    let products = program.closed();
    drop(program);
    let counts = sums(products);
    first_coins(&relay.exchange(coins(true)).await?)?;
    relay.exchange(summed(counts[0])).await?;
    coin(&relay.exchange(coins(false)).await?)?;
    relay.exchange(summed(counts[1])).await?;
    last_coin(&relay.exchange(coins(false)).await?, products)?;
    test(&relay.exchange(gate()).await?)
}

/// The bytes of vector k in the entry of the party at this place. Each round of the check has one field.
fn vector(received: &Received, place: usize, k: usize) -> &[u8] {
    let forms = received.field(0).entry_of(received.quorum(), place);
    let start = len(&forms[..k]);
    &received.entry(0, place)[start..start + forms[k].len()]
}

/// The values at 0 of vector k in the entries of these parties, and whether their shares fit.
fn opened<F: Scalar>(received: &Received, side: Side, k: usize) -> (Vec<F>, bool) {
    let (quorum, mut rows) = (received.quorum(), Vec::new());
    for place in quorum.places(side) {
        read_into(vector(received, place, k), &mut rows);
    }
    let (values, misfit) = Fit::at_zero(&quorum.points(side), quorum.f).read(&rows);
    (values, misfit.is_none())
}

/// A coin, interpolated from the dealers' list of their shares. Test::CoinDegree fails if the shares do not
/// fit.
pub fn listed<F: Extended>(received: &Received, k: usize) -> Result<F::Wide, End> {
    let (value, fits) = opened::<F>(received, Side::Dealers, k);
    check(Test::CoinDegree, fits)?;
    // The coin is interpolated twice, and only a hardware fault can make the two differ.
    let (again, _) = opened::<F>(black_box(received), Side::Dealers, k);
    if value[..] == again[..] { Ok(F::Wide::read(&value, 0)) } else { Err(End::Source) }
}

/// The coins of step 1: r_0 and r_q.
fn first_coins(received: &Received) -> Result<(Kp, Kq), End> {
    Ok((listed::<Fp>(received, 0)?, listed::<Fq>(received, 1)?))
}

/// The coin r_1 of step 3, or r_2 before its range test.
fn coin(received: &Received) -> Result<Kp, End> {
    listed::<Fp>(received, 0)
}

/// Whether r differs from each of the points 1 to k2. It compares with every point, with no early exit.
fn misses(r: Kp, k2: usize) -> bool {
    let mut apart = true;
    for e in 1..k2 + 1 {
        apart &= r != Kp::of(Fp::from_i64(e as i64));
    }
    apart
}

/// The coin r_2 of step 5. Test::CoinRange requires that it is none of the points 1 to k2, so that the dealt
/// pair gets a nonzero weight and masks the result.
pub fn last_coin(received: &Received, products: usize) -> Result<Kp, End> {
    let coin = coin(received)?;
    check(Test::CoinRange, misses(coin, pieces(products)[1]))?;
    Ok(coin)
}

/// Step 6: Test::Products on the dealers' shares of x, y and z, and Test::DealtDegree on the three lists of
/// combinations.
fn test(received: &Received) -> Result<(), End> {
    let (values, fits) = opened::<Fp>(received, Side::Dealers, 2);
    check(Test::Products, fits && Kp::at(&values, 0) * Kp::at(&values, 1) == Kp::at(&values, 2))?;
    let plain = opened::<Fp>(received, Side::Dealers, 3).1;
    check(
        Test::DealtDegree,
        plain && opened::<Fp>(received, Side::Old, 0).1 && opened::<Fq>(received, Side::Old, 1).1,
    )
}

/// The bytes of a combination Comb, which the test of Fit reads. The last vector ends with its blind, which
/// is added to the weighed sum of all other values.
pub fn fit_sum<F: Scalar, W: Element<F>>(r: W, first: &[F], last: &[F]) -> Secret<Vec<u8>> {
    let (last, blind) = last.split_at(last.len() - W::DEGREE);
    Secret::new(write_values((W::read(blind, 0) + weigh(r, first, last)).values()))
}

/// The Lagrange weights at r for these points, each given with the inverse of the product of its differences
/// from the other points. No step divides by a difference from r, so r may be any element.
pub fn weights_at(r: Kp, points: &[[Fp; 2]]) -> Vec<Kp> {
    let mut product = Kp::of(Fp::ONE);
    let mut weights = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        weights.push(product);
        product = product * (r - Kp::of(points[i][0]));
    }
    product = Kp::of(Fp::ONE);
    for back in 0..points.len() {
        let i = points.len() - 1 - back;
        weights[i] = (weights[i] * product).scale(points[i][1]);
        product = product * (r - Kp::of(points[i][0]));
    }
    weights
}

/// The powers w^0 to w^(2 k1 - 1) of the root w = 7^((P - 1)/2 k1) of order 2 k1.
fn roots(k1: usize) -> Vec<Fp> {
    let (w, mut power) = (Fp::from_i64(7).pow((P - 1) / (2 * k1 as u64)), Fp::ONE);
    let mut roots = Vec::with_capacity(2 * k1);
    for _ in 0..2 * k1 {
        roots.push(power);
        power = power * w;
    }
    roots
}

/// The points of step 2 in the form of `weights_at`: the k1 even powers of w, which carry X and Y, and the 2
/// k1 - 1 points that carry H, even powers first. The product of a - b over the other roots b of order k is
/// k/a, and H lacks the last root of order 2 k1.
pub fn roots_as_points(k1: usize) -> (Vec<[Fp; 2]>, Vec<[Fp; 2]>) {
    let (roots, once, twice) = (roots(k1), Fp::from_i64(k1 as i64).inv(), Fp::from_i64(2 * k1 as i64).inv());
    let (mut pieces, mut all, last) =
        (Vec::with_capacity(k1), Vec::with_capacity(2 * k1 - 1), roots[2 * k1 - 1]);
    for j in 0..k1 {
        pieces.push([roots[2 * j], roots[2 * j] * once]);
    }
    for j in 0..2 * k1 - 1 {
        let a = if j < k1 { roots[2 * j] } else { roots[2 * (j - k1) + 1] };
        all.push([a, a * (a - last) * twice]);
    }
    (pieces, all)
}

/// 0! to n!, and their inverses.
fn factorials(n: usize) -> (Vec<Fp>, Vec<Fp>) {
    let mut up = vec![Fp::ONE; n + 1];
    for i in 0..n {
        up[i + 1] = up[i] * Fp::from_i64(i as i64 + 1);
    }
    let mut down = vec![up[n].inv(); n + 1];
    for back in 0..n {
        let i = n - back;
        down[i - 1] = down[i] * Fp::from_i64(i as i64);
    }
    (up, down)
}

/// The points 0 to n in the form of `weights_at`. The product of a - b over the other points is a! (n - a)!,
/// with the sign (-1)^(n - a).
pub fn integers_as_points(n: usize) -> Vec<[Fp; 2]> {
    let ((_, down), mut points) = (factorials(n), Vec::with_capacity(n + 1));
    for a in 0..n + 1 {
        let both = down[a] * down[n - a];
        points.push([Fp::from_i64(a as i64), if (n - a) % 2 == 1 { -both } else { both }]);
    }
    points
}

/// The number of columns that one pass of the transforms takes side by side.
const COLUMNS: usize = 8;

/// The values of some columns at one point, as integers with lazy reduction (see `Held`).
#[derive(Clone, Copy)]
struct Row<const L: usize> {
    held: [Held; L],
}

impl<const L: usize> Default for Row<L> {
    fn default() -> Self {
        Self { held: [Held::ZERO; L] }
    }
}

impl<const L: usize> DefaultIsZeroes for Row<L> {}

/// Takes the values of polynomials of degree below k1 at the even powers of w to their values at the odd
/// powers. Each layer adds less than 0.6 P to a size, so 16 layers stay below 11 P.
struct Extension {
    /// The roots of the layers down to the coefficients, by node; the factors w^i/k1 in the order in which
    /// the leaves come; and the roots of the layers back up.
    down: Vec<Held>,
    twist: Vec<Held>,
    up: Vec<Held>,
}

/// Node m + n is block n of the layer with m blocks, counting from node 1. Its entry is n with the order of
/// its bits reversed, times k1/m.
fn turned(k1: usize) -> Vec<usize> {
    let mut turned = vec![0; 2 * k1];
    for node in 2..2 * k1 {
        let entry = turned[node / 2] / 2 + node % 2 * (k1 / 2);
        turned[node] = entry;
    }
    turned
}

/// Sets a to a + b root and b to a - b root in each column.
#[inline(always)]
fn split<const L: usize>(a: &mut Row<L>, b: &mut Row<L>, root: Held) {
    for c in 0..L {
        let (x, t) = (a.held[c], b.held[c].times(root));
        a.held[c] = x + t;
        b.held[c] = x - t;
    }
}

/// Multiplies each column by a root.
fn twist<const L: usize>(row: &mut Row<L>, root: Held) {
    for c in 0..L {
        row.held[c] = row.held[c].times(root);
    }
}

impl Extension {
    fn new(k1: usize) -> Self {
        let (roots, turned, once) = (roots(k1), turned(k1), Fp::from_i64(k1 as i64).inv());
        let (mut down, mut twist, mut up) =
            (Vec::with_capacity(k1), Vec::with_capacity(k1), Vec::with_capacity(k1));
        // Entry m + j of `up` serves place j in a block of 2 m rows, where m is the largest power of 2 up to
        // i.
        let mut m = 1;
        for i in 0..k1 {
            if i == 2 * m {
                m = i;
            }
            down.push(Held::of(roots[(2 * k1 - turned[i]) % (2 * k1)].centred()));
            twist.push(Held::of((roots[turned[k1 + i]] * once).centred()));
            up.push(Held::of(roots[i % m * (k1 / m)].centred()));
        }
        Self { down, twist, up }
    }

    /// Row j holds values at w^(2j), of size up to P, and receives those at w^(2j + 1). A call with node 1
    /// takes all rows. Each half goes down to the coefficients and back before the other, so that it stays in
    /// the cache.
    fn extend<const L: usize>(&self, rows: &mut [Row<L>], node: usize) {
        if rows.len() == 1 {
            return twist(&mut rows[0], self.twist[node - self.twist.len()]);
        }
        let half = rows.len() / 2;
        let (low, high) = rows.split_at_mut(half);
        let root = self.down[node];
        for j in 0..half {
            split(&mut low[j], &mut high[j], root);
        }
        self.extend(low, 2 * node);
        self.extend(high, 2 * node + 1);
        let roots = &self.up[half..2 * half];
        for j in 0..half {
            split(&mut low[j], &mut high[j], roots[j]);
        }
    }
}

/// A residue as a `Held`.
#[inline(always)]
fn held(x: Fp) -> Held {
    Held::of(x.value() as i64)
}

/// Fills each row with the values of one piece of x from this column on, with zeros past the end of the
/// piece.
fn gather_x(rows: &mut [Row<{ 8 * COLUMNS }>], x: &[Kp], first: usize) {
    let k2 = x.len() / rows.len();
    for j in 0..rows.len() {
        fill_x(&mut rows[j], &x[k2 * j + first..k2 * j + k2]);
    }
}

#[inline(always)]
fn fill_x(row: &mut Row<{ 8 * COLUMNS }>, piece: &[Kp]) {
    for i in 0..COLUMNS {
        let entry = if i < piece.len() { piece[i].0 } else { [Fp::ZERO; 8] };
        for c in 0..8 {
            row.held[8 * i + c] = held(entry[c]);
        }
    }
}

/// The same for y.
fn gather_y(rows: &mut [Row<COLUMNS>], y: &[Fp], first: usize) {
    let k2 = y.len() / rows.len();
    for j in 0..rows.len() {
        fill_y(&mut rows[j], &y[k2 * j + first..k2 * j + k2]);
    }
}

#[inline(always)]
fn fill_y(row: &mut Row<COLUMNS>, piece: &[Fp]) {
    for i in 0..COLUMNS {
        row.held[i] = held(if i < piece.len() { piece[i] } else { Fp::ZERO });
    }
}

/// Adds the products of the columns of x and y at one point. Each product is a centred residue, so the sum
/// of a block stays far below 2^53.
#[inline(always)]
fn add_columns(sum: &mut Row<8>, x: &Row<{ 8 * COLUMNS }>, y: &Row<COLUMNS>) {
    let mut whole = sum.held;
    for i in 0..COLUMNS {
        let y = y.held[i].least();
        for c in 0..8 {
            whole[c] = whole[c] + x.held[8 * i + c].times(y);
        }
    }
    for c in 0..8 {
        sum.held[c] = whole[c].least();
    }
}

/// The residue modulo P of an integer of size below P.
fn residue(x: Held) -> Fp {
    Fp::reduce(x.integer().wrapping_add(P as i64) as u64)
}

/// The element whose values a row holds.
fn residues(row: &Row<8>) -> Kp {
    let mut values = [Fp::ZERO; 8];
    for c in 0..8 {
        values[c] = residue(row.held[c]);
    }
    Ext(values)
}

/// Eight sums of products over the integers, one for each value of an element of Kp, reduced once at the end.
#[derive(Clone, Copy, Default)]
struct Long {
    sums: [u128; 8],
}

impl DefaultIsZeroes for Long {}

/// The sum of the products of a row of a matrix with the values of x, over the integers.
#[inline(always)]
fn along(row: &[Fp; 8], x: &Kp) -> u128 {
    let mut sum = 0u128;
    for s in 0..8 {
        sum = sum.wrapping_add(row[s].times(x.0[s]));
    }
    sum
}

impl Long {
    /// Adds x times y.
    #[inline(always)]
    fn add_scaled(&mut self, x: Kp, y: Fp) {
        for c in 0..8 {
            self.sums[c] = self.sums[c].wrapping_add(x.0[c].times(y));
        }
    }

    /// Adds x times the element whose multiplication matrix this is.
    #[inline(always)]
    fn add_under(&mut self, x: Kp, matrix: &[[Fp; 8]; 8]) {
        for c in 0..8 {
            self.sums[c] = self.sums[c].wrapping_add(along(&matrix[c], &x));
        }
    }

    fn reduced(&self) -> Kp {
        let mut values = [Fp::ZERO; 8];
        for c in 0..8 {
            values[c] = Fp::reduce_sum(self.sums[c]);
        }
        Ext(values)
    }
}

/// The sum of x_i y_i, with one reduction at the end.
fn weighted(x: &[Kp], y: &[Fp]) -> Kp {
    let (mut sum, y) = (Long::default(), &y[..x.len()]);
    for i in 0..x.len() {
        sum.add_scaled(x[i], y[i]);
    }
    sum.reduced()
}

/// The inner products of X and Y at the odd powers of w.
fn odd_products(k1: usize, x: &[Kp], y: &[Fp]) -> Secret<Vec<Row<8>>> {
    let (k2, extension) = (y.len() / k1, Extension::new(k1));
    let mut sums = Secret::new(vec![Row::default(); k1]);
    let (mut xs, mut ys) = (Secret::new(vec![Row::default(); k1]), Secret::new(vec![Row::default(); k1]));
    passes(&extension, &mut sums, &mut xs, &mut ys, x, y, k2);
    sums
}

/// Adds the products of all columns to the sums, one pass for each group of columns. `xs` and `ys` are
/// scratch space.
fn passes(
    extension: &Extension,
    sums: &mut [Row<8>],
    xs: &mut [Row<{ 8 * COLUMNS }>],
    ys: &mut [Row<COLUMNS>],
    x: &[Kp],
    y: &[Fp],
    k2: usize,
) {
    for pass in 0..k2.div_ceil(COLUMNS) {
        gather_x(xs, x, COLUMNS * pass);
        gather_y(ys, y, COLUMNS * pass);
        extension.extend(xs, 1);
        extension.extend(ys, 1);
        add_rows(sums, xs, ys);
    }
}

fn add_rows(sums: &mut [Row<8>], xs: &[Row<{ 8 * COLUMNS }>], ys: &[Row<COLUMNS>]) {
    for j in 0..sums.len() {
        add_columns(&mut sums[j], &xs[j], &ys[j]);
    }
}

/// The values of H = <X, Y> that step 2 sends: at the even powers w^2 to w^(2 k1 - 2) from the pieces, and at
/// the odd powers w to w^(2 k1 - 3) by extension. The value at w^0 follows from z.
pub fn first_products(k1: usize, x: &[Kp], y: &[Fp]) -> Secret<Vec<Kp>> {
    let (k2, odd) = (y.len() / k1, odd_products(k1, x, y));
    let mut products = Secret::new(Vec::with_capacity(2 * k1 - 2));
    for j in 1..k1 {
        products.push(weighted(&x[k2 * j..k2 * j + k2], &y[k2 * j..]));
    }
    for j in 0..k1 - 1 {
        products.push(residues(&odd[j]));
    }
    products
}

/// Adds one piece of x and of y, each times its weight.
fn add_piece(xs: &mut [Long], ys: &mut [Long], weight: Kp, x: &[Kp], y: &[Fp]) {
    let (matrix, k2) = (weight.matrix(), xs.len());
    let (ys, x, y) = (&mut ys[..k2], &x[..k2], &y[..k2]);
    for i in 0..k2 {
        xs[i].add_under(x[i], &matrix);
        ys[i].add_scaled(weight, y[i]);
    }
}

fn add_pieces(xs: &mut [Long], ys: &mut [Long], weights: &[Kp], x: &[Kp], y: &[Fp]) {
    let k2 = xs.len();
    for j in 0..weights.len() {
        add_piece(xs, ys, weights[j], &x[k2 * j..], &y[k2 * j..]);
    }
}

/// One element of the dealt pair, followed by these sums, reduced.
fn reduced(first: Kp, sums: &[Long]) -> Secret<Vec<Kp>> {
    let mut values = Secret::new(Vec::with_capacity(sums.len() + 1));
    values.push(first);
    for i in 0..sums.len() {
        values.push(sums[i].reduced());
    }
    values
}

/// Step 3. X(r) and Y(r), from the Lagrange weights of the pieces at r, each list after its element of the
/// dealt pair.
pub fn fold(weights: &[Kp], x: &[Kp], y: &[Fp], pair: [Kp; 2]) -> (Secret<Vec<Kp>>, Secret<Vec<Kp>>) {
    let k2 = y.len() / weights.len();
    let (mut xs, mut ys) = (Secret::new(vec![Long::default(); k2]), Secret::new(vec![Long::default(); k2]));
    add_pieces(&mut xs, &mut ys, weights, x, y);
    (reduced(pair[0], &xs), reduced(pair[1], &ys))
}

/// For each c in turn, value c of each element times the second number of its point.
fn scaled(x: &[Kp], points: &[[Fp; 2]]) -> Secret<Vec<Fp>> {
    let mut rows = Secret::new(Vec::with_capacity(8 * x.len()));
    for c in 0..8 {
        for j in 0..x.len() {
            rows.push(x[j].0[c] * points[j][1]);
        }
    }
    rows
}

/// The element whose value c is the inner product of row c with these weights.
fn dots(rows: &[Fp], count: usize, weights: &[Fp]) -> Kp {
    let mut values = [Fp::ZERO; 8];
    for c in 0..8 {
        values[c] = Fp::dot(&rows[count * c..count * c + count], weights);
    }
    Ext(values)
}

/// The values of H = XY that step 4 sends, at 0 and at 2 to 2 k2, from the values of X and Y at 0 to k2. At a
/// point e past k2 the Lagrange weight of j is e!/(e - k2 - 1)! divided by e - j, times a factor of j alone.
pub fn second_products(x: &[Kp], y: &[Kp]) -> Secret<Vec<Kp>> {
    let (k2, points) = (x.len() - 1, integers_as_points(x.len() - 1));
    let (up, down) = factorials(2 * k2);
    // Entry 2 k2 - i is 1/i, so that the inverses of e - j rise with j.
    let mut inverses = Vec::with_capacity(2 * k2);
    for back in 0..2 * k2 {
        let i = 2 * k2 - back;
        inverses.push(up[i - 1] * down[i]);
    }
    let (xs, ys) = (scaled(x, &points), scaled(y, &points));
    let mut products = Secret::new(Vec::with_capacity(2 * k2));
    products.push(x[0] * y[0]);
    for e in 2..k2 + 1 {
        products.push(x[e] * y[e]);
    }
    for e in k2 + 1..2 * k2 + 1 {
        let (whole, inverses) = (up[e] * down[e - k2 - 1], &inverses[2 * k2 - e..3 * k2 + 1 - e]);
        products.push(dots(&xs, k2 + 1, inverses).scale(whole) * dots(&ys, k2 + 1, inverses).scale(whole));
    }
    products
}

/// The sum of the products of two lists of elements, place by place.
pub fn inner(a: &[Kp], b: &[Kp]) -> Kp {
    let mut sum = Kp::zero();
    for i in 0..a.len() {
        sum = sum + a[i] * b[i];
    }
    sum
}

/// z less the sum of these elements.
pub fn less(z: Kp, h: &[Kp]) -> Kp {
    let mut left = z;
    for i in 0..h.len() {
        left = left - h[i];
    }
    left
}

/// The concatenation of two byte strings.
pub fn joined(first: &[u8], second: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(first.len() + second.len());
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    out
}

/// A party's side of the check. The vectors of steps 1 to 5 stay empty at a party that is no dealer.
struct Check {
    products: usize,
    /// The shares of the check's working values modulo P, and the other shares until the test of Fit has read
    /// them.
    points: Points,
    /// x and y from steps 1 to 3, and then X and Y at the points 0 to k2.
    x: Secret<Vec<Kp>>,
    y: Secret<Vec<Fp>>,
    folded_x: Secret<Vec<Kp>>,
    folded_y: Secret<Vec<Kp>>,
    /// One element, kept on the heap so that no stack frame keeps a copy.
    z: Secret<Vec<Kp>>,
    /// The bytes of the combinations over output values, and of the one over working values.
    kept_fits: Secret<Vec<u8>>,
    plain_fit: Secret<Vec<u8>>,
}

/// An empty vector.
fn none<T: DefaultIsZeroes>() -> Secret<Vec<T>> {
    Secret::new(Vec::new())
}

impl Check {
    /// The check of this many products, on the shares that the program has left.
    fn new(products: usize, points: Points) -> Self {
        let (x, y, z) = (none(), none(), none());
        Self {
            products,
            points,
            x,
            y,
            folded_x: none(),
            folded_y: none(),
            z,
            kept_fits: none(),
            plain_fit: none(),
        }
    }

    /// The party's entry in the list of step 1, 3 or 5: its shares of r_0 and r_q, of r_1 or of r_2. A party
    /// that is no dealer lists nothing.
    fn listed(&self, coin: usize) -> Vec<u8> {
        if self.points.plain.is_empty() {
            return Vec::new();
        }
        let first = clearing!(Secret::new(write_values(&self.points.plain[8 * coin..8 * coin + 8])));
        let count = if coin == 0 { PLAIN_Q } else { 0 };
        let second = clearing!(Secret::new(write_values(&self.points.plain_q[..count])));
        clearing!(joined(&first, &second))
    }

    /// The positions among the check's own elements of the first mask of step 2, of x_0 and of the first mask
    /// of step 4.
    fn starts(&self) -> [usize; 3] {
        let pair = COINS + sums(self.products)[0];
        [COINS, pair, pair + PAIR]
    }

    /// A dealer's field of step 2 or 4: each H(e) less its mask, under the dealer's Lagrange weight and the
    /// round's pad.
    fn masked(&self, link: &Link, products: &[Kp], masks: usize) -> Vec<u8> {
        let mut values = Secret::new(Vec::with_capacity(8 * products.len()));
        for e in 0..products.len() {
            values.extend_from_slice(&(products[e] - Kp::at(&self.points.plain, masks + e)).0);
        }
        super::padded(link, values)
    }

    /// Shares of H at the points whose sums arrived: each opened sum plus the share of its mask, from the
    /// first mask on.
    fn unmasked(&self, sums: &[Fp], masks: usize) -> Secret<Vec<Kp>> {
        let mut h = Secret::new(Vec::with_capacity(sums.len() / 8));
        for e in 0..sums.len() / 8 {
            h.push(Kp::at(sums, e) + Kp::at(&self.points.plain, masks + e));
        }
        h
    }

    /// Step 2. Its field, from r_0, r_q and the program. The combinations are formed first, and then all
    /// shares are dropped but those of the check's own values.
    fn first(&mut self, link: &Link, coins: (Kp, Kq), program: Program) -> Vec<u8> {
        let (kept, kept_q) =
            (replace(&mut self.points.kept, none()), replace(&mut self.points.kept_q, none()));
        self.points.plain_q = none();
        self.kept_fits = Secret::new(joined(&fit_sum(coins.0, &[], &kept), &fit_sum(coins.1, &[], &kept_q)));
        if self.points.plain.is_empty() {
            return Vec::new();
        }
        self.plain_fit = fit_sum(coins.0, program.plain(), &self.points.plain);
        let pieces = pieces(self.products);
        (self.x, self.y, self.z) = program.weigh(coins.0, pieces[0] * pieces[1]);
        let products = first_products(pieces[0], &self.x, &self.y);
        self.masked(link, &products, self.starts()[0])
    }

    /// Step 3, and then the field of step 4, from the sums of step 2 and r_1.
    fn second(&mut self, link: &Link, sums: &[Fp], r: Kp) -> Vec<u8> {
        if self.points.plain.is_empty() {
            return Vec::new();
        }
        let (k1, starts) = (pieces(self.products)[0], self.starts());
        let ((pieces, all), h) = (roots_as_points(k1), self.unmasked(sums, starts[0]));
        let weights = weights_at(r, &all);
        self.z[0] = weights[0] * less(self.z[0], &h[..k1 - 1]) + inner(&weights[1..], &h);
        let (x, y) = (replace(&mut self.x, none()), replace(&mut self.y, none()));
        let pair = [Kp::at(&self.points.plain, starts[1]), Kp::at(&self.points.plain, starts[1] + 1)];
        (self.folded_x, self.folded_y) = fold(&weights_at(r, &pieces), &x, &y, pair);
        drop((x, y));
        let products = second_products(&self.folded_x, &self.folded_y);
        self.masked(link, &products, starts[2])
    }

    /// Step 5. The entry of the echo of step 6, from the sums of step 4 and r_2. All else is erased.
    fn last(self, sums: &[Fp], r: Kp) -> Vec<u8> {
        if self.points.plain.is_empty() {
            return self.kept_fits.to_vec();
        }
        let (k2, h) = (pieces(self.products)[1], self.unmasked(sums, self.starts()[2]));
        let (all, weights) =
            (weights_at(r, &integers_as_points(2 * k2)), weights_at(r, &integers_as_points(k2)));
        let mut left = Secret::new(Vec::with_capacity(24));
        left.extend_from_slice(&inner(&weights, &self.folded_x).0);
        left.extend_from_slice(&inner(&weights, &self.folded_y).0);
        left.extend_from_slice(
            &(all[0] * h[0] + all[1] * less(self.z[0], &h[1..k2]) + inner(&all[2..], &h[1..])).0,
        );
        let dealers = Secret::new(joined(&Secret::new(write_values(&left)), &self.plain_fit));
        joined(&self.kept_fits, &dealers)
    }
}
