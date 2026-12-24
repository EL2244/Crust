//! The transform between coefficients and slots, and the change of primes that feeds it.
//!
//! A row takes the eight stages of a negacyclic transform of length 256. Each odd prime r adds an *axis*: a
//! matrix of order r - 1 that acts along the rows. Axes act on each column alone, so the product by a twiddle
//! of an early stage can join the constants of an axis. Axis s takes in the twiddles of stage s, and the
//! additions of that stage follow it. The other stages run row by row. The inverse transform takes such steps
//! backward.
//!
//! In both directions the axis on neighbouring rows comes first, so that the first pass reads its input in
//! order. It is axis 0 of the forward transform and the last axis of the inverse.
use super::*;

/// The vectors that the stages 3 to 7 hold in registers, and the twiddles of these stages for one such group.
const GROUP: usize = 8;
type Twiddles<V> = [[Factor<V>; GROUP / 2]; 5];

/// The size that no signed word may reach.
const LIMIT: f64 = 2_147_483_648.0;

/// An axis of length 2h, whose entries lie stride rows apart.
struct Axis {
    h: usize,
    stride: usize,
    /// The matrix is a cyclic correlation, so it splits into two blocks of h by h: one acts on the
    /// differences x_k - x_(k+h), and one on the sums. List 0 holds both blocks, and list 1 + g holds them
    /// times twiddle g.
    constants: Vec<Vec<u32>>,
}

/// One direction of the transform.
pub struct Direction<V: Lanes> {
    axes: Vec<Axis>,
    /// The twiddles of the stages 0 to 2, and for each group of vectors in a row those of the stages 3 to 7.
    outer: Vec<Factor<V>>,
    inner: Vec<Twiddles<V>>,
    /// Whether words are centred at axis l, between the matrix and the additions, and at stage s. Three axes take
    /// eight places, so that no byte is unset.
    centre_axis: [bool; 8],
    centre_stage: [bool; 8],
    /// The largest size of an input word, and the bound on an output word before its last reduction.
    pub input: f64,
    pub output: f64,
}

/// The two blocks of an axis, times 2^32 and the scalar k.
fn blocks(matrix: &[u64], k: u64, p: u64) -> Vec<u32> {
    let (h, half) = (matrix.len().isqrt() / 2, mulm(mulm(k, 1 << 32, p), p.div_ceil(2), p));
    let entry = |i: usize, minus: bool| {
        let (a, b) = (matrix[i % (2 * h)], matrix[(i + h) % (2 * h)]);
        centred(mulm(if minus { a + p - b } else { a + b }, half, p), p)
    };
    [true, false].iter().flat_map(|&minus| (0..h * h).map(move |e| entry(e / h + e % h, minus))).collect()
}

/// The bound on a word that leaves the matrix of an axis, for inputs of size at most 1 and before the term
/// p/2. A sum and a difference of two inputs are together at most 2 in size.
fn gain(h: usize, constants: &[u32]) -> f64 {
    let size = |at: usize| (constants[at] as i32 as f64).abs();
    let row = |k: usize| (0..h).map(|j| 2.0 * size(k * h + j).max(size((h + k) * h + j))).sum::<f64>();
    (0..h).map(row).fold(0.0, f64::max) / (2.0 * LIMIT)
}

impl<V: Lanes> Direction<V> {
    #[inline(always)]
    pub fn new(tables: &Tables, p: u64, back: bool) -> Self {
        let (twiddles, matrices) = if back {
            (&tables.inverse_twiddles, &tables.inverse)
        } else {
            (&tables.twiddles, &tables.forward)
        };
        let axis = |stage: usize| {
            let at = if back { stage } else { matrices.len() - 1 - stage };
            let scalars = [1].iter().chain(&twiddles[1 << stage..2 << stage]);
            Axis {
                h: matrices[at].len().isqrt() / 2,
                stride: matrices[at + 1..].iter().map(|matrix| matrix.len().isqrt()).product(),
                constants: scalars.map(|&k| blocks(&matrices[at], k, p)).collect(),
            }
        };
        let axes = (0..matrices.len()).map(axis).collect();
        // The factor whose lane i takes the twiddle at(i).
        let factor = |at: &dyn Fn(usize) -> usize| {
            let (mut w, mut over) = (V::Words::default(), V::Words::default());
            for i in 0..V::LANES {
                w.as_mut()[i] = centred(mulm(twiddles[at(i)], 1 << 32, p), p);
                over.as_mut()[i] = w.as_ref()[i].wrapping_mul(inverse_word(p as u32));
            }
            let (w, over) = (V::load(&w), V::load(&over));
            [w, w.odd(), over, over.odd()]
        };
        // The stages run on the numbers of the words show which word each lane holds at each step.
        let mut inner = vec![];
        for group in 0..ROW / (GROUP * V::LANES) {
            let mut x = [V::each(0); GROUP];
            for (j, x) in x.iter_mut().enumerate() {
                let mut numbers = V::Words::default();
                (0..V::LANES).for_each(|i| numbers.as_mut()[i] = ((group * GROUP + j) * V::LANES + i) as u32);
                *x = V::load(&numbers);
            }
            let mut group = [[[V::each(0); 4]; GROUP / 2]; 5];
            forward_stages(&mut x, |pair, stage, step| {
                let mut numbers = V::Words::default();
                pair.0.store(&mut numbers);
                group[stage - 3][step] =
                    factor(&|i| (1 << stage) + (numbers.as_ref()[i] as usize >> (8 - stage)));
                pair
            });
            inner.push(group);
        }
        let outer = (0..8).map(|k| factor(&|_| k)).collect();
        let input = (1.25 * p as f64).min(0.499 * LIMIT).max(p as f64);
        let way = Self {
            axes,
            outer,
            inner,
            centre_axis: Default::default(),
            centre_stage: [false; 8],
            input,
            output: input,
        };
        if back { way.plan_backward(p as f64) } else { way.plan_forward(p as f64) }
    }

    /// Follows the bound on the words from step to step, and centres them where the next step would overflow.
    fn plan_forward(mut self, p: f64) -> Self {
        let (centred, mut b) = (p / 2.0 + CENTRED, self.input);
        let product = |b: f64| b * p / (4.0 * LIMIT) + p / 2.0 + 1.0;
        for (level, axis) in self.axes.iter().enumerate() {
            let out = b * axis.constants.iter().map(|m| gain(axis.h, m)).fold(0.0, f64::max) + p / 2.0 + 1.0;
            assert!(2.0 * b < LIMIT && out < LIMIT);
            // The additions double the bound, and a next axis adds two words again.
            self.centre_axis[level] = out * if level + 1 < self.axes.len() { 4.0 } else { 2.0 } >= LIMIT;
            b = 2.0 * if self.centre_axis[level] { centred } else { out };
        }
        // The last stage leaves words that a sum of seven products with centred words can take, which
        // accumulate tests: about 5p/4 in size for the largest primes.
        let most = if 3.0 * p > LIMIT { 1.25 * p } else { (LIMIT / 2.0).max(2.0 * p) };
        for stage in self.axes.len()..8 {
            self.centre_stage[stage] = b + product(b) >= if stage < 7 { LIMIT } else { most };
            b = product(b) + if self.centre_stage[stage] { centred } else { b };
        }
        self.output = b;
        self
    }

    fn plan_backward(mut self, p: f64) -> Self {
        let (centred, mut b) = (p / 2.0 + CENTRED, self.input);
        let product = |b: f64| b * p / (4.0 * LIMIT) + p / 2.0 + 1.0;
        for stage in (self.axes.len()..8).rev() {
            assert!(2.0 * b < LIMIT);
            self.centre_stage[stage] = 4.0 * b >= LIMIT;
            b = product(2.0 * b).max(if self.centre_stage[stage] { centred } else { 2.0 * b });
        }
        for (level, axis) in self.axes.iter().enumerate().rev() {
            assert!(2.0 * b < LIMIT);
            self.centre_axis[level] = 4.0 * b >= LIMIT;
            b = if self.centre_axis[level] { centred } else { 2.0 * b };
            // The last axis takes in a scalar that the call names, so its constants count as p/2.
            let most = vec![p as u32 / 2; 2 * axis.h * axis.h];
            let known = axis.constants.iter().map(|m| gain(axis.h, m)).fold(0.0, f64::max);
            b = b * if level == 0 { gain(axis.h, &most) } else { known } + p / 2.0 + 1.0;
        }
        assert!(self.axes.is_empty() || b < 2.0 * p);
        self.output = b;
        self
    }
}

/// D rows that lie a stride apart.
#[inline(always)]
fn spaced<const D: usize>(rows: &mut [Row], first: usize, stride: usize) -> [&mut Row; D] {
    let mut rows = rows[first..].iter_mut().step_by(stride);
    std::array::from_fn(|_| rows.next().expect("a part has D strides"))
}

/// The input of an axis that works in place.
#[inline(always)]
fn in_place<V: Lanes, const D: usize>(rows: &mut [&mut Row; D], k: usize, a: usize, b: usize) -> [V; 4] {
    let (low, high) = ((V::load(in_row::<V>(rows[k], a)), V::load(in_row::<V>(rows[k], b))), k + D / 2);
    [low.0, low.1, V::load(in_row::<V>(rows[high], a)), V::load(in_row::<V>(rows[high], b))]
}

/// One stage on a group of vectors, for partners GAP words apart. step takes each pair with the number of the
/// stage and its own number.
#[inline(always)]
fn stage<V: Lanes, const GAP: usize, const BACK: bool>(
    x: &mut [V; GROUP],
    step: &mut impl FnMut(Pair<V>, usize, usize) -> Pair<V>,
) {
    let (number, apart) = (7 - GAP.ilog2() as usize, if GAP < V::LANES { 1 } else { GAP / V::LANES });
    for k in 0..GROUP / 2 {
        let j = k / apart * 2 * apart + k % apart;
        let pair = (x[j], x[j + apart]);
        (x[j], x[j + apart]) = match (GAP < V::LANES, BACK) {
            (false, _) => step(pair, number, k),
            (true, false) => step(V::unzip::<GAP>(pair), number, k),
            (true, true) => V::zip::<GAP>(step(pair, number, k)),
        };
    }
}

#[inline(always)]
fn forward_stages<V: Lanes>(x: &mut [V; GROUP], mut step: impl FnMut(Pair<V>, usize, usize) -> Pair<V>) {
    stage::<V, 16, false>(x, &mut step);
    stage::<V, 8, false>(x, &mut step);
    stage::<V, 4, false>(x, &mut step);
    stage::<V, 2, false>(x, &mut step);
    stage::<V, 1, false>(x, &mut step);
    for k in 0..GROUP / 2 {
        (x[2 * k], x[2 * k + 1]) = V::zip_all((x[2 * k], x[2 * k + 1]));
    }
}

#[inline(always)]
fn backward_stages<V: Lanes>(x: &mut [V; GROUP], mut step: impl FnMut(Pair<V>, usize, usize) -> Pair<V>) {
    for k in 0..GROUP / 2 {
        (x[2 * k], x[2 * k + 1]) = V::unzip_all((x[2 * k], x[2 * k + 1]));
    }
    stage::<V, 1, true>(x, &mut step);
    stage::<V, 2, true>(x, &mut step);
    stage::<V, 4, true>(x, &mut step);
    stage::<V, 8, true>(x, &mut step);
    stage::<V, 16, true>(x, &mut step);
}

/// (u + w v, u - w v), or backward (u + v, w (u - v)).
#[inline(always)]
fn butterfly<V: Lanes, const BACK: bool>(
    prime: Prime<V>,
    (u, v): Pair<V>,
    w: &Factor<V>,
    centre: bool,
) -> Pair<V> {
    if BACK {
        let sum = u.add(v);
        (if centre { prime.centre(sum) } else { sum }, prime.times(u.sub(v), w))
    } else {
        let (u, t) = (if centre { prime.centre(u) } else { u }, prime.times(v, w));
        (u.add(t), u.sub(t))
    }
}

/// The matrix of an axis on 2H vectors. A sum and a difference are together below 2^31 in size, a constant
/// below 2^29, so a total is below H 2^60 < 2^63. pause(k) runs before the outputs k and k + H are formed.
#[inline(always)]
fn matrix<V: Lanes, const H: usize>(
    prime: Prime<V>,
    x: &mut [[V; H]; 2],
    constants: &[u32],
    pause: impl Fn(usize),
) {
    let constants = &constants[..2 * H * H];
    let (mut sums, mut differences) = ([zero::<V>(); H], [zero::<V>(); H]);
    for k in 0..H {
        (sums[k], differences[k]) = (with_odd(x[0][k].add(x[1][k])), with_odd(x[0][k].sub(x[1][k])));
    }
    for k in 0..H {
        pause(k);
        let mut a = by_constant(sums[0], constants[(H + k) * H]);
        let mut b = by_constant(differences[0], constants[k * H]);
        for j in 1..H {
            a = plus(a, by_constant(sums[j], constants[(H + k) * H + j]));
            b = plus(b, by_constant(differences[j], constants[k * H + j]));
        }
        x[0][k] = prime.reduce(plus(a, b));
        x[1][k] = prime.reduce((a.0.sub64(b.0), a.1.sub64(b.1)));
    }
}

impl<V: Lanes> Direction<V> {
    /// An axis of length D = 2H on D rows, with the additions of the stage that has its number. input(rows,
    /// k, a, b) gives the vectors a and b of row k and then those of row k + H. Backward, axis 0 leaves
    /// residues. ahead(k, a, b) may ask the caches for the next input of row k, while the matrices keep the
    /// arithmetic units busy.
    #[inline(always)]
    fn axis<const H: usize, const D: usize, const BACK: bool>(
        &self,
        prime: Prime<V>,
        mut rows: [&mut Row; D],
        (level, constants): (usize, &[Vec<u32>]),
        input: impl Fn(&mut [&mut Row; D], usize, usize, usize) -> [V; 4],
        ahead: impl Fn(usize, usize, usize),
    ) {
        let (gap, centre, last) = ((128 >> level) / V::LANES, self.centre_axis[level], BACK && level == 0);
        for (twiddle, upper) in constants[1..].iter().enumerate() {
            for at in 2 * gap * twiddle..(2 * twiddle + 1) * gap {
                let mut x = [[[V::each(0); H]; 2]; 2];
                for k in 0..H {
                    let words = input(&mut rows, k, at, at + gap);
                    for half in 0..2 {
                        let (u, v) = (words[2 * half], words[2 * half + 1]);
                        let (u, v) = if BACK { (u.add(v), u.sub(v)) } else { (u, v) };
                        let (u, v) = if BACK && centre { (prime.centre(u), prime.centre(v)) } else { (u, v) };
                        (x[0][half][k], x[1][half][k]) = (u, v);
                    }
                }
                matrix(
                    prime,
                    &mut x[0],
                    &constants[0],
                    #[inline(always)]
                    |k| ahead(k, at, at + gap),
                );
                matrix(
                    prime,
                    &mut x[1],
                    upper,
                    #[inline(always)]
                    |k| ahead(H + k, at, at + gap),
                );
                for k in 0..D {
                    let (u, v) = (x[0][k / H][k % H], x[1][k / H][k % H]);
                    let (u, v) = if !BACK && centre { (prime.centre(u), prime.centre(v)) } else { (u, v) };
                    let (u, v) = if BACK { (u, v) } else { (u.add(v), u.sub(v)) };
                    let (u, v) = if last { (prime.residue(u), prime.residue(v)) } else { (u, v) };
                    u.store(in_row::<V>(rows[k], at));
                    v.store(in_row::<V>(rows[k], at + gap));
                }
            }
        }
    }

    /// One axis on all rows of a, in place.
    #[inline(always)]
    fn axis_on<const BACK: bool>(
        &self,
        prime: Prime<V>,
        a: &mut [Row],
        level: usize,
        constants: &[Vec<u32>],
    ) {
        let (Axis { h, stride, .. }, axis) = (&self.axes[level], (level, constants));
        for part in a.chunks_exact_mut(2 * h * stride) {
            for first in 0..*stride {
                match h {
                    2 => self.axis::<2, 4, BACK>(
                        prime,
                        spaced(part, first, *stride),
                        axis,
                        in_place,
                        |_, _, _| (),
                    ),
                    3 => self.axis::<3, 6, BACK>(
                        prime,
                        spaced(part, first, *stride),
                        axis,
                        in_place,
                        |_, _, _| (),
                    ),
                    _ => self.axis::<5, 10, BACK>(
                        prime,
                        spaced(part, first, *stride),
                        axis,
                        in_place,
                        |_, _, _| (),
                    ),
                }
            }
        }
    }

    /// The stages below 3 that no axis has taken, on one row.
    #[inline(always)]
    fn outer_stages<const BACK: bool>(&self, prime: Prime<V>, row: &mut Row) {
        for turn in self.axes.len()..3 {
            let stage = if BACK { self.axes.len() + 2 - turn } else { turn };
            let gap = (128 >> stage) / V::LANES;
            for (twiddle, w) in self.outer[1 << stage..2 << stage].iter().enumerate() {
                for at in 2 * gap * twiddle..(2 * twiddle + 1) * gap {
                    let pair = (V::load(in_row::<V>(row, at)), V::load(in_row::<V>(row, at + gap)));
                    let (u, v) = butterfly::<V, BACK>(prime, pair, w, self.centre_stage[stage]);
                    u.store(in_row::<V>(row, at));
                    v.store(in_row::<V>(row, at + gap));
                }
            }
        }
    }

    /// The stages that run row by row. Forward, the words become residues if these are asked for.
    #[inline(always)]
    pub fn rows<const BACK: bool>(&self, prime: Prime<V>, a: &mut [Row], residues: bool) {
        let centre = self.centre_stage;
        for row in a {
            if !BACK {
                self.outer_stages::<BACK>(prime, row);
            }
            for (group, w) in V::view_mut(row).as_chunks_mut::<GROUP>().0.iter_mut().zip(&self.inner) {
                let mut x = [V::each(0); GROUP];
                for j in 0..GROUP {
                    x[j] = V::load(&group[j]);
                }
                if BACK {
                    backward_stages(
                        &mut x,
                        #[inline(always)]
                        |pair, s, k| butterfly::<V, true>(prime, pair, &w[s - 3][k], centre[s]),
                    );
                } else {
                    forward_stages(
                        &mut x,
                        #[inline(always)]
                        |pair, s, k| butterfly::<V, false>(prime, pair, &w[s - 3][k], centre[s]),
                    );
                }
                for j in 0..GROUP {
                    (if residues { prime.lift(prime.centre(x[j])) } else { x[j] }).store(&mut group[j]);
                }
            }
            if BACK {
                self.outer_stages::<BACK>(prime, row);
            }
        }
    }
}

impl<V: Lanes> Wide<V> {
    calls! {
        fn ntt(&self, a: &mut [u32]) with prime {
            assert!(a.len() == self.words);
            let (way, a) = (&self.forward, a.as_chunks_mut().0);
            for (level, axis) in way.axes.iter().enumerate() {
                way.axis_on::<false>(prime, a, level, &axis.constants);
            }
            way.rows::<false>(prime, a, true);
        }

        /// Axis 0 takes in the scalar. The last axis follows the rows part by part, while the nearest cache
        /// holds them.
        fn intt(&self, a: &mut [u32], k: u64) with prime {
            assert!(a.len() == self.words);
            let (way, p) = (&self.backward, self.p as u64);
            let k = mulm(k % p, self.inverse_row, p);
            let Some(last) = way.axes.last() else {
                way.rows::<true>(prime, a.as_chunks_mut().0, false);
                return self.smul(a, k);
            };
            let scaled = |&x: &u32| centred(mulm((x as i32 as i64 + p as i64) as u64, k, p), p);
            let scaled = |constants: &Vec<u32>| Vec::from_iter(constants.iter().map(scaled));
            let first = Vec::from_iter(way.axes[0].constants.iter().map(scaled));
            let (a, count) = (a.as_chunks_mut().0, way.axes.len());
            let constants = |level: usize| if level == 0 { &first } else { &way.axes[level].constants };
            for part in a.chunks_exact_mut(2 * last.h) {
                way.rows::<true>(prime, part, false);
                way.axis_on::<true>(prime, part, count - 1, constants(count - 1));
            }
            for level in (0..count - 1).rev() {
                way.axis_on::<true>(prime, a, level, constants(level));
            }
        }

        /// The change of primes feeds axis 0. A word of the digit is at most its prime in size and a factor
        /// at most p/2, so the sum stays below 2^63 for up to 16 primes.
        fn extend(&self, out: &mut [u32], extension: &Extension, digit: &[&[u32]], whole: bool) with prime {
            let (way, out) = (&self.forward, out.as_chunks_mut().0);
            assert!(out.len() * ROW == self.words && way.axes[0].h == 5);
            assert!(digit.len() == extension.factors.len());
            let digit = Vec::from_iter(digit.iter().map(|y| y.as_chunks::<ROW>().0.as_chunks::<10>().0));
            assert!(extension.bound <= way.input, "a word of the extension fits the transform's input");
            for (part, rows) in out.as_chunks_mut::<10>().0.iter_mut().enumerate() {
                way.axis::<5, 10, false>(
                    prime,
                    rows.each_mut(),
                    (0, &way.axes[0].constants),
                    #[inline(always)]
                    |_, k, a, b| {
                        let mut sums = [zero::<V>(); 4];
                        for (y, &factor) in digit.iter().zip(&extension.factors) {
                            for t in 0..4 {
                                let (row, at) = (&y[part][k + t / 2 * 5], [a, b][t % 2]);
                                let words = &V::view(row)[at % (ROW / V::LANES)];
                                sums[t] = plus(sums[t], by_constant(read(words), factor));
                            }
                        }
                        let mut x = [V::each(0); 4];
                        for t in 0..4 {
                            x[t] = prime.reduce(sums[t]);
                        }
                        x
                    },
                    #[inline(always)]
                    |k, a, b| {
                        for y in &digit {
                            prefetch(&y[part][k], 10 * ROW + a * V::LANES);
                            prefetch(&y[part][k], 10 * ROW + b * V::LANES);
                        }
                    },
                );
            }
            for (level, axis) in way.axes.iter().enumerate().skip(1) {
                way.axis_on::<false>(prime, out, level, &axis.constants);
            }
            if whole {
                way.rows::<false>(prime, out, true);
            }
        }
    }
}
