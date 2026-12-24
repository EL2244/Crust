//! The projections of the multiply step (E2), and the twelve linking claims, which tie them to the uploads
//! (E6).
use super::params::{LINK_MODULI, LINKS, LINKS_EACH, PROJECTION_BITS, ROWS, SQUARES_BOUNDS};
use crate::error::{Abort, check};
use crate::hash::{Four, Words};
use crate::ring::{BASE, ESCROW, Evals, I192, N, PRIMES, Residues, Sums};
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::{Vector, read_long, write_long};

/// A matrix is read four rows at a time. A code holds the entries of four rows in one column, as digits in
/// base 3 that are 0, 1 and 2 for the entries 0, 1 and -1.
const GROUPS: usize = ROWS / 4;
const CODES: usize = 81;
/// The columns of one block of codes. Four words of four streams give two blocks.
const BLOCK: usize = 16;
/// The degree of the entries of each projected list, and the columns that are read at once.
const DEGREES: [usize; 3] = [N, N, ESCROW];
pub const SPANS: [usize; 3] = [N, N, 2 * ESCROW];

/// One of the three matrices of toss 1, read span by span.
struct Matrix {
    streams: Vec<Four>,
    /// The codes of the current span: for each block of columns, those of each group of rows.
    codes: Vec<[[u8; BLOCK]; GROUPS]>,
}

impl Matrix {
    fn new(toss: &Coin, i: usize) -> Self {
        let mut streams = Vec::with_capacity(GROUPS);
        for group in 0..GROUPS {
            let (k, r) = (i + 1, 4 * group);
            let rows =
                [toss.stream(k, r), toss.stream(k, r + 1), toss.stream(k, r + 2), toss.stream(k, r + 3)];
            streams.push(Four::new(rows));
        }
        Self { streams, codes: vec![[[0; BLOCK]; GROUPS]; SPANS[i] / BLOCK] }
    }

    fn next_span(&mut self) {
        for group in 0..GROUPS {
            for pair in 0..self.codes.len() / 2 {
                let codes = codes_of(self.streams[group].four());
                for c in 0..BLOCK {
                    self.codes[2 * pair][group][c] = (codes[c % 4] >> (8 * (c / 4))) as u8;
                    self.codes[2 * pair + 1][group][c] = (codes[c % 4] >> (32 + 8 * (c / 4))) as u8;
                }
            }
        }
    }
}

/// The codes of 32 columns from one word of each of four rows. Byte b of word s gets the code of column 4 b +
/// s.
fn codes_of(words: [u64; 4]) -> [u64; 4] {
    let mut codes = [0u64; 4];
    for s in 0..4 {
        for k in 0..4 {
            let word = words[3 - k] >> (2 * s);
            let first = word & 0x0101_0101_0101_0101;
            codes[s] = codes[s].wrapping_mul(3).wrapping_add(first).wrapping_add(first & word >> 1);
        }
    }
    codes
}

/// The entry that a code holds for one of its four rows.
fn entry(code: usize, row: usize) -> i64 {
    let digit = code / [1, 3, 9, 27][row] % 3;
    if digit == 2 { -1 } else { digit as i64 }
}

/// The wire form of projection i at one party.
pub fn form(i: usize) -> Vector {
    Vector::integers(ROWS, PROJECTION_BITS[i])
}

/// E2: whether the squared lengths of the projections of this many parties keep their bounds.
fn short(projections: &[i128], parties: usize) -> bool {
    let mut outside = 0;
    for i in 0..3 {
        let mut squares = I192::ZERO;
        for r in 0..ROWS {
            let x = projections[ROWS * i + r];
            squares = squares.add(I192::from_i128(x).mul_i128(x));
        }
        outside |= SQUARES_BOUNDS[i].mul_u64((parties * parties) as u64).sub(squares).sign();
    }
    ct::open(outside) == 0
}

/// One matrix times a party's own list, which comes in pieces of whole spans.
pub struct Projector {
    matrix: Matrix,
    /// For each group of rows and each code, the sum of the values in columns with that code.
    sums: Secret<Vec<i128>>,
}

impl Projector {
    pub fn new(toss: &Coin, i: usize) -> Self {
        Self { matrix: Matrix::new(toss, i), sums: Secret::new(vec![0; GROUPS * 256]) }
    }

    /// Passes over this many zeros.
    pub fn skip(&mut self, len: usize) {
        for _ in 0..len / (BLOCK * self.matrix.codes.len()) {
            self.matrix.next_span();
        }
    }

    pub fn add(&mut self, values: &[i64]) {
        let blocks = self.matrix.codes.len();
        for span in 0..values.len() / (BLOCK * blocks) {
            self.matrix.next_span();
            for group in 0..GROUPS {
                let sums = &mut self.sums[256 * group..256 * (group + 1)];
                for b in 0..blocks {
                    let (codes, at) = (self.matrix.codes[b][group], BLOCK * (blocks * span + b));
                    let x = &values[at..at + BLOCK];
                    for c in 0..BLOCK {
                        sums[codes[c] as usize] = sums[codes[c] as usize].wrapping_add(x[c] as i128);
                    }
                }
            }
        }
    }

    /// Adds the product to 256 masks.
    pub fn finish(self, masks: &mut [i128]) {
        for r in 0..ROWS {
            for code in 0..CODES {
                let term = self.sums[256 * (r / 4) + code].wrapping_mul(entry(code, r % 4) as i128);
                masks[r] = masks[r].wrapping_add(term);
            }
        }
    }
}

/// The fields of a party's three projections, once they have passed its own check.
pub fn write(projections: &[i128]) -> Result<Vec<Vec<u8>>, Abort> {
    check(Abort::OwnProjection, short(projections, 1))?;
    let mut fields = Vec::new();
    for i in 0..3 {
        let (mut shifted, mut bytes) = (Vec::new(), Vec::new());
        for r in 0..ROWS {
            shifted.push(ct::open(projections[ROWS * i + r]).wrapping_add(1 << (PROJECTION_BITS[i] - 1)) as u128);
        }
        write_long(form(i), &mut bytes, &shifted);
        fields.push(bytes);
    }
    Ok(fields)
}

/// Appends the sums of projection i over this many parties, from their form and bytes.
pub fn read(i: usize, summed: Vector, bytes: &[u8], parties: usize, projections: &mut Vec<i128>) {
    let sums = read_long(summed, bytes);
    for r in 0..ROWS {
        projections.push(sums[r] as i128 - ((parties as i128) << (PROJECTION_BITS[i] - 1)));
    }
}

/// The weights of the four links of one projection on one value, for each prime of the modulus in turn.
type Weights = [i64; 4 * LINKS_EACH];

/// Toss 1 and the summed projections, and then the weights bw of toss 2.
pub struct Links {
    toss: Coin,
    projections: Vec<i128>,
    bw: Vec<Residues>,
}

impl Links {
    /// The summed projections, once they have passed E2.
    pub fn new(toss: Coin, projections: Vec<i128>, parties: usize) -> Result<Self, Abort> {
        check(Abort::Projection, short(&projections, parties))?;
        Ok(Self { toss, projections, bw: Vec::new() })
    }

    /// Draws the weights of each link from toss 2, prime by prime.
    pub fn weigh(&mut self, toss: &Coin) {
        for c in 0..LINKS {
            let modulus = LINK_MODULI[c / LINKS_EACH];
            let mut weights = Residues::zero(modulus, ROWS);
            for g in modulus.first()..modulus.end() {
                let (mut stream, row) = (toss.stream(c, g), weights.row_mut(g));
                for r in 0..ROWS {
                    row[r] = PRIMES[g].draw(&mut stream);
                }
            }
            self.bw.push(weights);
        }
    }

    /// The weights of the links of projection i on its 256 rows.
    fn on_rows(&self, i: usize) -> Vec<Weights> {
        let (modulus, mut weights) = (LINK_MODULI[i], vec![[0; 4 * LINKS_EACH]; ROWS]);
        for c in 0..LINKS_EACH {
            for g in 0..modulus.count() {
                let row = self.bw[LINKS_EACH * i + c].row(modulus.first() + g);
                for r in 0..ROWS {
                    weights[r][LINKS_EACH * g + c] = row[r] as i64;
                }
            }
        }
        weights
    }

    /// A pass over the list of projection i for this many inputs. It starts on the masks ym_i.
    pub fn pass(&self, i: usize, inputs: usize) -> Pass {
        let (rows, mut table, mut sums) = (self.on_rows(i), Vec::with_capacity(GROUPS * CODES), Vec::new());
        for at in 0..GROUPS * CODES {
            let mut sum = [0; 4 * LINKS_EACH];
            for row in 0..4 {
                for l in 0..4 * LINKS_EACH {
                    sum[l] += entry(at % CODES, row) * rows[4 * (at / CODES) + row][l];
                }
            }
            table.push(sum);
        }
        for _ in 0..inputs * LINK_MODULI[i].count() {
            sums.push(Sums::zero(BASE, LIFT_BITS, LINKS_EACH * BASE));
        }
        let (matrix, weights) = (Matrix::new(&self.toss, i), adjoints(i, BASE, &rows));
        Pass { i, matrix, table, degree: BASE, span: ROWS, weights, sums, passed: ROWS }
    }

    /// E6: the constant term of each summed linking claim is the inner product of its weights with the
    /// projection.
    pub fn test(&self, claims: &[Residues]) -> Result<(), Abort> {
        let mut holds = true;
        for c in 0..LINKS {
            let (modulus, at) = (self.bw[c].modulus, ROWS * (c / LINKS_EACH));
            for g in modulus.first()..modulus.end() {
                let (prime, weights, mut sum) = (PRIMES[g], self.bw[c].row(g), 0);
                for r in 0..ROWS {
                    sum = prime.add(sum, prime.mul(weights[r], prime.of_wide(self.projections[at + r])));
                }
                holds &= sum == claims[c].row(g)[0];
            }
        }
        check(Abort::Link, holds)
    }
}

/// A coefficient of a lift sums one product of two residues below 2^49 for each value passed, and 2^22 values
/// (in long sessions, 2^24) pass at most.
const LIFT_BITS: u32 = size!(bits of a lift);
const MOST_PASSED: usize = size!(values passed);
const _: () = assert!(2 * 49 + MOST_PASSED.ilog2() <= LIFT_BITS, "the sums hold the products");

/// The four links of one projection on several inputs, which come span by span.
pub struct Pass {
    i: usize,
    matrix: Matrix,
    /// For each group of rows and each code, the weights bw times the code's four entries.
    table: Vec<Weights>,
    /// The degree and the length of the current span, and its weights by prime.
    degree: usize,
    span: usize,
    weights: Vec<Evals>,
    /// The sums by input and prime, and the count of values passed.
    sums: Vec<Sums>,
    passed: usize,
}

/// For weights w on a list of elements, the factors w_0 - sum of w_k Y^(128 - k) of all parts, by prime and
/// link.
fn adjoints(i: usize, degree: usize, weights: &[Weights]) -> Vec<Evals> {
    let (modulus, len, width, mut out) = (LINK_MODULI[i], weights.len(), degree / BASE, Vec::new());
    for g in 0..modulus.count() {
        let (prime, mut factors) = (PRIMES[modulus.first() + g], vec![0; LINKS_EACH * len]);
        for run in 0..len / width {
            let (start, k) = (run / BASE * degree, run % BASE);
            let (to, sign) = if k == 0 { (start, 1) } else { (start + width * (BASE - k), -1) };
            for j in 0..width {
                for c in 0..LINKS_EACH {
                    let weight = weights[width * run + j][LINKS_EACH * g + c];
                    let factor = sign * prime.centre(prime.of(weight));
                    factors[len * c + to + j] = factor;
                }
            }
        }
        out.push(Evals::of_parts(degree, LIFT_BITS, &factors));
    }
    out
}

impl Pass {
    /// Passes over this many values that are zero in all inputs.
    pub fn skip(&mut self, len: usize) {
        for _ in 0..len / SPANS[self.i] {
            self.matrix.next_span();
        }
    }

    /// Moves to the next span, and forms the weights bw times the matrix on it.
    pub fn next_span(&mut self) {
        self.matrix.next_span();
        let mut weights = vec![[0; 4 * LINKS_EACH]; SPANS[self.i]];
        // Eight groups and 32 blocks at a time keep the table and the sums in near caches.
        for first in 0..self.matrix.codes.len() / 32 {
            for eighth in 0..GROUPS / 8 {
                let table = &self.table[8 * CODES * eighth..8 * CODES * (eighth + 1)];
                for b in 32 * first..32 * (first + 1) {
                    add_entries(
                        &mut weights[BLOCK * b..BLOCK * (b + 1)],
                        table,
                        &self.matrix.codes[b],
                        8 * eighth,
                    );
                }
            }
        }
        (self.degree, self.span) = (DEGREES[self.i], SPANS[self.i]);
        self.weights = adjoints(self.i, self.degree, &weights);
        self.passed += self.span;
        assert!(self.passed <= MOST_PASSED, "the sums hold the list");
    }

    /// Adds one input's values on the current span, which start at this place of a vector of residues.
    pub fn add(&mut self, input: usize, values: &Residues, start: usize) {
        let modulus = LINK_MODULI[self.i];
        for g in 0..modulus.count() {
            let centred = values.centred_row(modulus.first() + g, start, self.span);
            let x = Evals::of_parts(self.degree, LIFT_BITS, &centred);
            self.sums[modulus.count() * input + g].add_inner(&self.weights[g], &x);
        }
    }

    /// The same for integers.
    pub fn add_integers(&mut self, input: usize, values: &[i64], start: usize) {
        self.add(input, &Residues::of(LINK_MODULI[self.i], &values[start..start + self.span]), 0);
    }

    /// The four claims of each input in turn, as one vector for each input.
    pub fn finish(mut self) -> Vec<Residues> {
        let modulus = LINK_MODULI[self.i];
        let mut claims = vec![Residues::zero(modulus, LINKS_EACH * BASE); self.sums.len() / modulus.count()];
        while let Some(sum) = self.sums.pop() {
            let (input, g) =
                (self.sums.len() / modulus.count(), modulus.first() + self.sums.len() % modulus.count());
            sum.residues(PRIMES[g], claims[input].row_mut(g));
        }
        claims
    }
}

/// Adds the table's entries for eight groups of rows, from group first on, to the weights of a block of
/// columns.
#[inline(always)]
fn add_entries(weights: &mut [Weights], table: &[Weights], codes: &[[u8; BLOCK]; GROUPS], first: usize) {
    for c in 0..BLOCK {
        let mut sum = weights[c];
        for k in 0..8 {
            let term = &table[CODES * k + codes[first + k][c] as usize];
            for l in 0..4 * LINKS_EACH {
                sum[l] = sum[l].wrapping_add(term[l]);
            }
        }
        weights[c] = sum;
    }
}

#[cfg(test)]
mod tests {
    use super::super::stated::EDGE;
    use super::*;

    /// Projections whose squared lengths meet each bound |S|^2 pb_i at two parties, and one more.
    #[test]
    fn e2_bounds_each_projection_at_its_edge() {
        // 4 pb_i as sums of squares: 5 2^41 = (3 2^20)^2 + (2^20)^2, and 3 2^44 = 3 (2^22)^2.
        let edges: [&[i128]; 3] = [&EDGE, &[3 << 20, 1 << 20], &[1 << 22, 1 << 22, 1 << 22]];
        for i in 0..3 {
            let mut projections = vec![0i128; 3 * ROWS];
            projections[ROWS * i..ROWS * i + edges[i].len()].copy_from_slice(edges[i]);
            assert!(short(&projections, 2), "projection {i} at its edge");
            projections[ROWS * i + ROWS - 1] = 1;
            assert!(!short(&projections, 2), "projection {i} past its edge");
            projections[ROWS * ((i + 1) % 3)] = 1 << 70;
            assert!(!short(&projections, 2), "projection {i} and the next");
        }
    }

    /// The longest sums that a reply to 128 parties can hold are refused. The first projection's squared length is
    /// then 2^154 (in long sessions, 2^156), which arithmetic on 128 bits would read as 0.
    #[test]
    fn e2_refuses_the_longest_sums_without_wrapping() {
        for i in 0..3 {
            let mut projections = vec![0i128; 3 * ROWS];
            let longest = 128i128 << (PROJECTION_BITS[i] - 1);
            projections[ROWS * i..ROWS * (i + 1)].fill(longest);
            assert!(!short(&projections, 128), "projection {i}, all rows at the top");
            projections[ROWS * i..ROWS * (i + 1)].fill(-longest);
            assert!(!short(&projections, 128), "projection {i}, all rows at the bottom");
        }
    }
}
