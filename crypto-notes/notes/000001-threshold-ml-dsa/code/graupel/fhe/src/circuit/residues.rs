//! The first stage: inner products of the encrypted seed with public vectors.
//!
//! The seed has three rows, each with one element of F = F_769[theta]/(theta^2 - 7) in each slot. The 128
//! slots of a cycle form an orbit under the rotations, so an orbit holds a secret vector of 3 * 128 elements
//! of F, which is a vector of dimension 768 over F_769. An output of a slot is the trace of the inner product
//! of its orbit's secret with a fresh public vector over F. That trace is an inner product over F_769 with a
//! uniform vector. Each slot has eight outputs.
//!
//! A slot reaches the 128 places of its orbit in two steps. Each party derives the rotations by 1 to 15 of
//! each seed row once, when it loads the table. A block then needs only seven rotations by 16 for each
//! output.
use super::*;
use crate::bgv::{Before, by_prime, halves, places, size};
use crate::kernel::{Kernel, Line, Map, Tables, centred, entry, exponent};
use crate::noise::{Complex, ETA, Embedded, H};
use crate::plaintext::ROWS;
use std::array::from_fn;

/// The seed rows of a table.
pub const SEED_ROWS: usize = 3;
/// Derived row 16 b + d is seed row b, rotated by d < 16.
pub const ROTATIONS: usize = 16;
/// The derived rows.
pub const DERIVED_ROWS: usize = SEED_ROWS * ROTATIONS;
/// Step g < 8 of an output reads the rotation by 16 g.
pub const STEPS: usize = 8;
/// The outputs of each slot.
pub const OUTPUTS: usize = 8;
/// The public vectors of a block come as one stream for each output, step and derived row, in this order of
/// indices.
pub const STREAMS: usize = OUTPUTS * STEPS * DERIVED_ROWS;
/// A stream holds the coefficients below p of two polynomials h1 and h2 in X. It stands for h1 + delta h2,
/// which has a uniform element of F at each index.
pub const STREAM_LEN: usize = 2 * ROW;

/// The derived rows, and the certificate's term for the noise of their derivation.
#[derive(Default)]
pub struct Seed {
    /// For each prime, the centred words of all rows in the order in which a block reads them. See Piece.
    words: Vec<Limbs>,
    /// For each embedding j, the Euclidean norm of the bounds on the added noise of all 48 rows at the eight
    /// embeddings that an output at j reads.
    added: Vec<f64>,
}

/// A piece of the slots of one prime: one line of 16 words in each of 20 rows of one class. For each of these
/// places, the seed holds the lines of both halves of all derived rows side by side. Two pieces fill a limb.
struct Piece {
    class: usize,
    column: usize,
    rows: [usize; 20],
}

/// The pieces in the order of the seed's words.
fn pieces() -> impl Iterator<Item = Piece> {
    let piece = |at: usize| {
        let mut rows = (0..ROWS).filter(|&r| class_of(r) == at / 48).skip(at % 3 * 20);
        Piece {
            class: at / 48,
            column: at / 3 % 16,
            rows: from_fn(|_| rows.next().expect("a class has 60 rows")),
        }
    };
    (0..4 * 16 * 3).map(piece)
}

/// The limbs of all derived rows on prime i, in the order of the pieces.
fn in_pieces(rows: &[Halves], i: usize) -> Limbs {
    let mut out = Limbs::new(2 * DERIVED_ROWS);
    let parts = Vec::from_iter(out.iter_mut().flat_map(|limb| limb.chunks_mut(DEGREE / 2)).zip(pieces()));
    parts.into_par_iter().for_each(|(part, piece)| {
        let mut lines = part.as_chunks_mut().0.iter_mut();
        for r in piece.rows {
            for (half, line) in rows.iter().flatten().zip(&mut lines) {
                let words: &Line = &half[0].as_chunks().0[16 * r + piece.column];
                *line = words.map(|x| centred(x as u64, PRIMES[i]));
            }
        }
    });
    out
}

/// Sums over the key switches of a chain of rotations by one, each term moved to the embedding at which the
/// newest ciphertext reads it. A switch adds pi (sum of D_g E_g / M - r0 - r1 sk), for the digits D_g, the
/// errors E_g of the key's rows, the product M of the special primes and the roundings r0 and r1.
struct Chain {
    steps: usize,
    /// The sum of the bounds on |pi r1|, and the sum of their squares.
    rounding: Vec<f64>,
    rounding_squares: Vec<f64>,
    /// The sum of the squares of the bounds on the key's term.
    key_squares: Vec<f64>,
}

impl Chain {
    fn new() -> Self {
        Self { steps: 0, rounding: vec![0.0; H], rounding_squares: vec![0.0; H], key_squares: vec![0.0; H] }
    }

    /// A bound on the noise that the chain has added, at each embedding. The switches meet sk and each E_g at
    /// distinct embeddings of one orbit. So Cauchy-Schwarz charges the energy of sk on a row, and the norm of
    /// E_g, once for the whole chain. The roundings r0 take their worst case, so that the bound reads the
    /// uniform halves alone.
    fn bound(&self) -> Vec<f64> {
        let (kb, m, pi) = (&KEY_BOUNDS, self.steps as f64, noise::pi_power(1));
        let worst = kb.one * (DEGREE as f64).sqrt() * (0.5 + ETA);
        let energy = (m * kb.smax * kb.smax).min(kb.ex);
        let at = |j: usize| {
            let c0 = m * pi[noise::class(j)].abs() * (1.0 + ETA) * worst;
            let (sum, joint) = (kb.smax * self.rounding[j], (energy * self.rounding_squares[j]).sqrt());
            (c0 + sum.min(joint) + self.key_squares[j].sqrt()) * (1.0 + ETA)
        };
        (0..H).map(at).collect()
    }
}

/// The same tables as opening::public's row kernel, with four values on each class of rows, which
/// public_values needs; kept apart so that the translated module does not carry them.
///
/// The transform of one row for a prime, the order of its slots in the main ring, and the values of eta_0,
/// eta_1, delta eta_0 and delta eta_1 on each class of rows, with the kernel's factor. Here eta_0 = zeta_5 +
/// zeta_5^4 and eta_1 = zeta_5^2 + zeta_5^3.
pub struct RowKernel {
    pub kernel: Kernel,
    pub order: [u8; ROW],
    classes: [[u64; 4]; 4],
}

impl RowKernel {
    pub fn new(p: u64) -> Self {
        let (main, small, kernel) = (Tables::new(&[5, 7, 11], p), Tables::new(&[], p), Kernel::new(&[], p));
        let k = (1..512)
            .step_by(2)
            .find(|&k| powm(small.psi, k as u64, p) == main.psi)
            .expect("both have order 512");
        let eta = |e: u64| (powm(main.omega[0], e, p) + powm(main.omega[0], 5 - e, p)) % p;
        let term = |e: u64| powm(main.omega[1], e, p) + p - powm(main.omega[1], 7 - e, p);
        let delta = (term(1) + term(2) + term(4)) % p;
        let value = |class: usize, u: usize| {
            let delta = if u < 2 { 1 } else { [delta, p - delta][class % 2] };
            product([eta(1 + (u + class / 2) as u64 % 2), delta, kernel.r()], p)
        };
        Self {
            order: from_fn(|j| entry(exponent(j) * k) as u8),
            classes: from_fn(|class| from_fn(|u| value(class, u))),
            kernel,
        }
    }
}

impl Circuit {
    /// The rotation by one of a row at the top level, whose added noise joins the chain.
    fn rotate_row(&self, row: &Ciphertext, chain: &mut Chain) -> Ciphertext {
        let (cx, key) = (&self.cx, &self.keys[ROTATE_SOURCE]);
        let special = key.special;
        // The zero bounds ask for the bound on the digits and for the roundings of this switch alone.
        let digits = cx.hoist(row, special, key);
        let c = cx.moved(row, special, &digits, key);
        let before = Before { v: NoiseBound::zero(), key: None, sub: false };
        let raw = Ciphertext { c, level: LEVELS, factor: 1, e: 1, bound: None };
        let mut out = cx.step_down(raw, special, 0, Some(before));
        let added = out.bound.replace(Arc::new(NoiseBound::zero())).expect("the bound is tracked");

        let (map, pi, divisor) = (key.auto(), noise::pi_power(1), size(&places(0, special)));
        let digits = map.permuted(&digits.bound.expect("the bound is tracked"));
        chain.rounding = map.permuted(&chain.rounding);
        chain.rounding_squares = map.permuted(&chain.rounding_squares);
        chain.key_squares = map.permuted(&chain.key_squares);
        for j in 0..H {
            let rounding = added.b[j].abs() + added.g[j];
            let term = digits[j] / divisor * pi[noise::class(j)].abs() * (1.0 + 3.0 * ETA);
            chain.rounding[j] += rounding;
            chain.rounding_squares[j] += rounding * rounding;
            chain.key_squares[j] += term * term;
        }
        chain.steps += 1;
        out
    }

    /// Derives the 48 rows from the halves of the three seed rows. It needs the source key of the rotations,
    /// which [crate::keys::derive] drops.
    pub fn derive_seed(&mut self, stored: Vec<Halves>) {
        let rotations = |c: Halves| {
            let (mut chain, mut squares) = (Chain::new(), vec![0.0; H]);
            let bound = Some(Arc::new(NoiseBound::zero()));
            let mut rows = vec![Ciphertext { c, level: LEVELS, factor: 1, e: 1, bound }];
            for d in 1..ROTATIONS {
                rows.push(self.rotate_row(&rows[d - 1], &mut chain));
                squares.iter_mut().zip(chain.bound()).for_each(|(sum, bound)| *sum += bound * bound);
            }
            (rows, squares)
        };
        let (rows, squares): (Vec<_>, Vec<_>) = stored.into_par_iter().map(rotations).unzip();
        let all: Vec<f64> = (0..H).map(|j| squares.iter().map(|squares| squares[j]).sum()).collect();
        let added = self.over_steps(vec![all; STEPS]).iter().map(|x| x.sqrt() * (1.0 + ETA)).collect();
        // The limbs of each prime leave the rows as soon as they are copied.
        let mut rows = Vec::from_iter(rows.into_iter().flatten().map(|row| row.c));
        let mut top =
            |i: usize| Vec::from_iter(rows.iter_mut().map(|c| c.each_mut().map(|half| half.split_off(i))));
        let mut words = Vec::from_iter((0..LEVELS).rev().map(|i| in_pieces(&top(i), i)));
        words.reverse();
        self.seed = Seed { words, added };
    }

    /// One derived row, read back from the pieces.
    #[cfg(test)]
    pub(super) fn derived_row(&self, number: usize) -> Halves {
        let mut c = halves(LEVELS);
        for (i, words) in self.seed.words.iter().enumerate() {
            let places = pieces().flat_map(|piece| piece.rows.map(|r| 16 * r + piece.column));
            let lines =
                words.iter().flat_map(|limb| limb.as_chunks::<16>().0.as_chunks::<{ 2 * DERIVED_ROWS }>().0);
            for (at, lines) in places.zip(lines) {
                for (half, line) in c.iter_mut().zip(&lines[2 * number..]) {
                    half[i].as_chunks_mut().0[at] =
                        line.map(|x| (x as i32).rem_euclid(PRIMES[i] as i32) as u32);
                }
            }
        }
        c
    }

    /// The sum over the steps g of values[g] at the embedding that the rotation by 16 g reads.
    fn over_steps(&self, mut values: Vec<Vec<f64>>) -> Vec<f64> {
        let mut sum = values.pop().expect("eight steps");
        for more in values.into_iter().rev() {
            sum =
                self.keys[ROTATE_16_TOP].auto().permuted(&sum).iter().zip(more).map(|(a, b)| a + b).collect();
        }
        sum
    }

    /// The centred values of the public elements of one output modulo prime i, by class of rows, column,
    /// derived row and step. Each coefficient below p gives way to a short element of Z[eta], which keeps the
    /// noise of the products low.
    fn public_values(&self, streams: &[&[u16]], i: usize) -> Vec<[Line; STEPS]> {
        let (RowKernel { kernel, order, classes }, p) = (&self.rows[i], PRIMES[i]);
        let mut values = vec![[[0; 16]; STEPS]; 4 * 16 * DERIVED_ROWS];
        let (mut parts, mut sum, mut ordered) = ([[0u32; ROW]; 4], [0u32; ROW], [0u32; ROW]);
        for (at, stream) in streams.iter().enumerate() {
            for (u, part) in parts.iter_mut().enumerate() {
                for (w, &h) in part.iter_mut().zip(&stream[u / 2 * ROW..]) {
                    let x = self.short[h as usize][u % 2];
                    *w = x.wrapping_add(x >> 31 & p as i32) as u32;
                }
                kernel.ntt(part);
            }
            for (class, factors) in classes.iter().enumerate() {
                kernel.lincomb_strided(&mut sum, parts.as_flattened(), ROW, factors);
                kernel.permute(&mut ordered, &sum, Map { rows: &[0], in_row: order });
                for (column, line) in ordered.as_chunks::<16>().0.iter().enumerate() {
                    let place = (16 * class + column) * DERIVED_ROWS + at % DERIVED_ROWS;
                    values[place][at / DERIVED_ROWS] = line.map(|x| centred(x as u64, p));
                }
            }
        }
        values
    }

    /// The inner product of one output: the sum over the steps g of the rotation by 16 g of the sum over the
    /// derived rows r of a(g, r) K(r), at the top level.
    fn inner_product(&self, vectors: &[u16], output: usize) -> Ciphertext {
        let cx = &self.cx;
        let streams: Vec<&[u16]> = vectors
            .chunks(STREAM_LEN)
            .skip(output * STEPS * DERIVED_ROWS)
            .take(STEPS * DERIVED_ROWS)
            .collect();
        // The bounds start at zero and gather the noise of the rotations. The term of the seed rows joins at
        // the end.
        let empty = || Ciphertext {
            c: halves(LEVELS),
            level: LEVELS,
            factor: 1,
            e: 1,
            bound: Some(Arc::new(NoiseBound::zero())),
        };
        let mut inner: Vec<Ciphertext> = (0..STEPS).map(|_| empty()).collect();
        let limbs = by_prime(inner.iter_mut().flat_map(|ct| &mut ct.c));
        limbs.into_par_iter().enumerate().for_each(|(i, mut outs)| {
            let (values, mut sums) = (self.public_values(&streams, i), [[[0; 16]; 2 * STEPS]; 20]);
            let words = self.seed.words[i].iter().flat_map(|limb| limb.chunks(DEGREE / 2));
            for (piece, words) in pieces().zip(words) {
                let values = &values[(16 * piece.class + piece.column) * DERIVED_ROWS..][..DERIVED_ROWS];
                cx.kernels[i].line_products(&mut sums, values, words.as_chunks().0.as_chunks().0);
                for (r, lines) in piece.rows.into_iter().zip(&sums) {
                    for (out, line) in outs.iter_mut().zip(lines) {
                        out.as_chunks_mut().0[16 * r + piece.column] = *line;
                    }
                }
            }
        });
        // Horner's rule over the steps.
        let mut y = inner.pop().expect("eight steps");
        for inner in inner.into_iter().rev() {
            y = self.apply(&y, ROTATE_16_TOP);
            cx.add_assign(&mut y, &inner, false);
        }
        // The term of the rows, by Cauchy-Schwarz over the 384 products. An output reads the short value of
        // each seed row once at each embedding of an orbit. As vectors of values on the basis, these 128
        // embeddings and their conjugates are orthogonal. So sqrt(N/2) times the norm of the value bounds all
        // 128 sizes jointly.
        let energy = self.over_steps(streams.par_chunks(DERIVED_ROWS).map(|a| self.energy(a)).collect());
        let stored =
            KEY_BOUNDS.one * KEY_BOUNDS.prf * noise::SEED_WIDTH * (SEED_ROWS as f64).sqrt() * (1.0 + ETA);
        let mut bound = (*y.bound.take().expect("the bound is tracked")).clone();
        for j in 0..H {
            bound.e[j] += energy[j].sqrt() * (stored + self.seed.added[j]);
        }
        y.bound = Some(Arc::new(bound.seal()));
        y
    }

    /// The sum of |a(g, r)|^2 over the public elements of one step g, at each embedding that the certificate
    /// keeps.
    fn energy(&self, streams: &[&[u16]]) -> Vec<f64> {
        let eta = |u: usize, c: usize| 2.0 * Complex::root(1 + (u + c) % 2, 5).re;
        let add_term = |a: Complex, &e: &usize| a.add(Complex::root(e, 7)).sub(Complex::root(7 - e, 7));
        let delta = [1, 2, 4].iter().fold(Complex::default(), add_term);
        let mut sums = vec![0.0; 4 * ROW];
        for stream in streams {
            let part = |u: usize| {
                from_fn::<_, ROW, _>(|j| self.short[stream[u / 2 * ROW + j] as usize][u % 2] as f64)
            };
            let parts: [Embedded; 4] = from_fn(|u| self.cx.embedding.embed_x(&part(u)));
            for (class, sums) in sums.chunks_mut(ROW).enumerate() {
                let delta =
                    |u: usize| if u < 2 { Complex::new(1.0, 0.0) } else { [delta, delta.conj()][class % 2] };
                let factors: [_; 4] = from_fn(|u| (delta(u), eta(u % 2, class / 2)));
                for (i, sum) in sums.iter_mut().enumerate() {
                    let (mut value, mut error) = (Complex::default(), 0.0);
                    for (part, (delta, eta)) in parts.iter().zip(factors) {
                        value = value.add(part.0[i].mul(delta).scale(eta));
                        error += 8.0 * part.1;
                    }
                    let size = value.abs() + error;
                    *sum += size * size;
                }
            }
        }
        (0..H).map(|j| sums[class_index(j)] * (1.0 + ETA)).collect()
    }

    /// One output: the trace y + y^769 of the inner product y = r0 + r1 theta, which is 2 r0.
    pub(super) fn residue(&self, vectors: &[u16], output: usize) -> Ciphertext {
        let y = self.inner_product(vectors, output);
        self.cx.rescale(self.add_image(&y, &y, FROBENIUS), 1)
    }
}

#[cfg(test)]
impl Circuit {
    /// The bound on the noise that the derivation of the seed rows added, at each embedding.
    pub(super) fn seed_added(&self) -> &[f64] {
        &self.seed.added
    }
}

#[cfg(test)]
mod listed;
#[cfg(test)]
mod tests;
