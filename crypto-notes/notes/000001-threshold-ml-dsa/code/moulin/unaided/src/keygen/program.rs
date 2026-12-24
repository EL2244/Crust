//! The program of key generation, after the engine's products.
//!
//! It forms the key s, its Gram values, the long-term MAC key chi with the key's MACs, which together make K, the mask
//! kappa of the quotient of t by q, and the two bits of the key test. It prepares the rows for the openings after the
//! final check, and opens K - R, which turns the receivers' dealt shares of R into shares of K.
use moulin_core::dist::CANDIDATE_BITS;
use moulin_core::field::{F3, Fp, P, Q};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, inverse_ntt};
use moulin_core::ntt::{self, N};
use moulin_core::params::{KeyDist, PART_1, POLYNOMIALS, Params};
use moulin_core::secret::Secret;

use crate::convert::{self, BASE, Weights};
use crate::gadgets::{
    Comparisons, Masks, Trits, bit_pairs, bits, fips_key, first_one, formed, numbers, wide_key,
};
use crate::hash::uniform;
use crate::load::key_macs;
use crate::mac::{KEYS, Opening, Placed, Rows, link_keys, power};
use crate::maps::Map;
use crate::placement::{
    CONVERSION, DEAL_SUMS, GRAM, KEY_CANDIDATES, KEY_VECTOR, KEY_WITH_MACS, KEYGEN_PRODUCT, Placement,
    QUOTIENT_BITS, SEED, T, T_MASKS, T_ROWS, TEST_BITS,
};
use crate::program::{Factor, Input, Opened, Program, Term, Wires};
use crate::toss::Coin;
use crate::{Abort, check};

/// The vectors cv_1 to cv_6 of toss 4, which weigh the dealt values in the test on dealt shares: cv_l reads stream
/// (l, 0).
pub fn dealing_weights(toss: &Coin) -> Result<Vec<Vec<Fp>>, Abort> {
    let first = uniform(&mut toss.stream(1, 0), KEY_WITH_MACS)?;
    #[cfg(test)]
    let first = tests::in_this_build(first);
    let second = uniform(&mut toss.stream(2, 0), KEY_WITH_MACS)?;
    let third = uniform(&mut toss.stream(3, 0), KEY_WITH_MACS)?;
    let fourth = uniform(&mut toss.stream(4, 0), KEY_WITH_MACS)?;
    let fifth = uniform(&mut toss.stream(5, 0), KEY_WITH_MACS)?;
    let sixth = uniform(&mut toss.stream(6, 0), KEY_WITH_MACS)?;
    Ok(vec![first.to_vec(), second.to_vec(), third.to_vec(), fourth.to_vec(), fifth.to_vec(), sixth.to_vec()])
}

/// Opens bl_l + <cv_l, R> for l = 1 to 6. Each must lie on one polynomial of low degree with the receivers' values.
pub fn open_dealing_sums(
    program: &mut Program,
    toss: &Coin,
    dealt: Wires,
    sum_masks: Wires,
) -> Result<(), Abort> {
    let weights = dealing_weights(toss)?;
    let mut sums = Vec::with_capacity(DEAL_SUMS);
    for l in 0..DEAL_SUMS {
        let mut terms: Vec<Term> = Vec::with_capacity(dealt.len() + 1);
        for i in 0..dealt.len() {
            terms.push(program.at(dealt, i).times(weights[l][i]));
        }
        terms.push(program.at(sum_masks, l).times(Fp::ONE));
        sums.push(program.sum(&terms));
    }
    let sums = program.list(&sums);
    program.open(sums);
    Ok(())
}

/// The weights of s1's and s2's parts in the stored Gram values, and the factor that turns these into the Gamma' of the
/// key test, both from moulin-core by the form of the stored values.
fn gram_weights(params: &Params) -> ([Fp; 2], Fp) {
    let form = crate::online::gram_form(params);
    let weights = form.weights(params);
    ([Fp::from_i64(weights[0]), Fp::from_i64(weights[1])], form.to_scale_free(params))
}

/// Lets the rows of t carry their NTT slots. Row 2k + h holds NTT slot k of the five polynomials of s1, and of
/// polynomials 3h to 3h + 2 of s2 + q kappa.
fn carry_t(program: &mut Program, rows: &mut Placed, s_slots: Wires, masked_s2_slots: Wires) {
    let mut carried = Vec::with_capacity(T_MASKS);
    for mask in 0..T_MASKS {
        let mut wires = Vec::with_capacity(T_ROWS);
        for row in 0..T_ROWS {
            if mask < PART_1 {
                wires.push(program.at(s_slots, N * mask + row / 2));
            } else {
                wires.push(program.at(masked_s2_slots, N * (3 * (row % 2) + mask - PART_1) + row / 2));
            }
        }
        carried.push(program.list(&wires));
    }
    rows.carry_in_rows(program, 0, &carried);
}

/// The products of NTT slots k and 255 - k of each polynomial s_b, for k below 128. Each is NTT slot k and NTT slot 255
/// - k of s_b s_b*.
fn gram_products(program: &mut Program, slots: Wires, masks: [Wires; 2]) -> Wires {
    let (mut left, mut right) = (Vec::new(), Vec::new());
    for i in 0..POLYNOMIALS * GRAM {
        left.push(program.at(slots, N * (i / GRAM) + i % GRAM));
        right.push(program.at(slots, N * (i / GRAM) + N - 1 - i % GRAM));
    }
    let (left, right) = (program.list(&left), program.list(&right));
    program.product(left, right, masks[0], masks[1])
}

/// Coefficients 0 to 127 of the weighted sum of the s_b s_b*.
fn gram_values(program: &mut Program, products: Wires, weights: [Fp; 2]) -> Wires {
    let mut inputs = Vec::with_capacity(POLYNOMIALS);
    for b in 0..POLYNOMIALS {
        let weight = if b < PART_1 { weights[0] } else { weights[1] };
        inputs
            .push(Input { wires: products.slice(GRAM * b, GRAM * (b + 1)), factor: Factor::number(weight) });
    }
    let half = program.lanes(&inputs);
    let mut slots = Vec::with_capacity(N);
    for k in 0..N {
        slots.push(program.at(half, if k < GRAM { k } else { N - 1 - k }));
    }
    let slots = program.list(&slots);
    program.map(slots, Map::InverseNtt).slice(0, GRAM)
}

/// The key test: two hidden bits [x <= cap], for x = Gamma'_0 and for the sum of squares. Each opens o = x + r under a
/// candidate r below P, and x <= cap just if r lies in the cyclic interval [o - cap, o].
struct KeyTest {
    candidates: Vec<Wires>,
    pairs: Vec<Wires>,
    ranges: Comparisons,
    in_range: Opened,
    chosen: [usize; 2],
    masked: Opened,
    tests: Comparisons,
}

impl KeyTest {
    fn new(program: &mut Program, placement: &Placement, sound: &mut bool) -> Self {
        let mut candidates = Vec::with_capacity(KEY_CANDIDATES);
        for c in 0..KEY_CANDIDATES {
            let slots = placement.candidate_bits(program, c);
            candidates.push(bits(program, slots, sound));
        }
        let (ranges, tests) = (Comparisons::new(), Comparisons::new());
        let (in_range, masked) = (Opened::NOWHERE, Opened::NOWHERE);
        Self { candidates, pairs: Vec::new(), ranges, in_range, chosen: [0; 2], masked, tests }
    }

    fn pairs(&mut self, program: &mut Program, masks: &mut Masks) {
        for c in 0..KEY_CANDIDATES {
            let taken = masks.take(CANDIDATE_BITS / 2);
            self.pairs.push(bit_pairs(program, self.candidates[c], taken));
        }
    }

    fn compare_with_p(&mut self, program: &mut Program) {
        for c in 0..KEY_CANDIDATES {
            self.ranges.push(program, self.candidates[c], self.pairs[c], P);
        }
    }

    fn open_ranges(&mut self, program: &mut Program) {
        let mut results = Vec::with_capacity(KEY_CANDIDATES);
        for c in 0..KEY_CANDIDATES {
            results.push(self.ranges.result(c));
        }
        let results = program.list(&results);
        self.in_range = program.open(results);
    }

    /// Opens o = x + r on the first two candidates below P.
    fn open_masked(&mut self, program: &mut Program, x: Wires) -> Result<(), Abort> {
        let mut sound = true;
        let first = first_one(program.opened_run(self.in_range.first, KEY_CANDIDATES), 0, &mut sound);
        let second =
            first_one(program.opened_run(self.in_range.first, KEY_CANDIDATES), first + 1, &mut sound);
        formed(sound)?;
        if second == KEY_CANDIDATES {
            return Err(Abort::FewCandidates);
        }
        self.chosen = [first, second];
        let r0 = numbers(program, self.candidates[first], CANDIDATE_BITS);
        let r1 = numbers(program, self.candidates[second], CANDIDATE_BITS);
        let r = program.concat(&[r0, r1]);
        let masked = program.combine(x, Fp::ONE, r, Fp::ONE);
        self.masked = program.open(masked);
        Ok(())
    }

    fn compare_with_ends(&mut self, program: &mut Program, caps: [u64; 2]) {
        for i in 0..2 {
            let (c, o) = (self.chosen[i], program.opened(self.masked.first + i));
            self.tests.push(program, self.candidates[c], self.pairs[c], o.value() + 1);
            self.tests.push(program, self.candidates[c], self.pairs[c], (o - Fp::reduce(caps[i])).value());
        }
    }

    /// The bits [r < o + 1] - [r < (o - cap) mod P] + [o < cap].
    fn bits(&self, program: &mut Program, caps: [u64; 2]) -> Wires {
        let mut passed = Vec::with_capacity(2);
        for i in 0..2 {
            let wraps = program.opened(self.masked.first + i).value() < caps[i];
            let (up, down) = (self.tests.result(2 * i), self.tests.result(2 * i + 1));
            let last = program.one().times(if wraps { Fp::ONE } else { Fp::ZERO });
            passed.push(program.sum(&[up.times(Fp::ONE), down.times(-Fp::ONE), last]));
        }
        program.list(&passed)
    }
}

/// Key generation's program, in 14 rounds. The key test's comparisons fix their number. The steps on s start in round 1
/// for a wide key, and in round 3 for a key of FIPS 204, whose trits take two rounds.
pub struct KeygenProgram {
    params: Params,
    round: usize,
    sets: Vec<Placed>,
    /// The dealt values R, the masks of the six sums, and the masks of squares in the order of their use.
    dealt: Wires,
    sum_masks: Wires,
    masks: Masks,
    trit_sources: [Wires; 2],
    trits: Trits,
    s: Wires,
    quotient_masks: Wires,
    gram_masks: [Wires; 2],
    gram_products: Wires,
    /// The key vector (s, Gamma', 0, 0) for FIPS 204's key, with Gamma for the lopsided key, then Gamma' and the squares
    /// of its values 1 to 127.
    key_vector: Wires,
    unscaled: Wires,
    squares: Wires,
    test: KeyTest,
    shift: Opened,
}

impl KeygenProgram {
    #[cfg(test)]
    pub fn sets(&self) -> &[Placed] {
        &self.sets
    }

    /// The program on the engine's values. It reads the opened squares of the signs.
    pub fn new(program: &mut Program, placement: &Placement, params: &Params) -> Result<Self, Abort> {
        let (mut sound, mut s, mut trit_sources) = (true, Wires::NONE, [Wires::NONE; 2]);
        if params.key == KeyDist::Wide {
            let signs = placement.key_signs(program);
            s = wide_key(program, signs, &mut sound);
        } else {
            trit_sources = placement.trit_sources(program);
        }
        let sources = placement.quotient_bits(program);
        let quotient_bits = bits(program, sources, &mut sound);
        let test = KeyTest::new(program, placement, &mut sound);
        formed(sound)?;
        Ok(Self {
            params: *params,
            round: 0,
            sets: placement.rows(),
            dealt: placement.dealt_masks(program),
            sum_masks: placement.sum_masks(program),
            masks: Masks::new(placement.test_masks(program)),
            trit_sources,
            trits: Trits::NONE,
            s,
            quotient_masks: numbers(program, quotient_bits, QUOTIENT_BITS),
            gram_masks: placement.gram_masks(program),
            gram_products: Wires::NONE,
            key_vector: Wires::NONE,
            unscaled: Wires::NONE,
            squares: Wires::NONE,
            test,
            shift: Opened::NOWHERE,
        })
    }

    /// First step on s: the conversion rows and the rows of t carry their values, and the products for Gamma start.
    fn carry_key(&mut self, program: &mut Program) {
        convert::carry(program, &mut self.sets[CONVERSION], self.s);
        let slots = program.map(self.s, Map::Ntt);
        let s2 = self.s.slice(LEN_L, LEN_L + LEN_K);
        let masked = program.combine(s2, Fp::ONE, self.quotient_masks, Fp::from_i64(Q as i64));
        let masked = program.map(masked, Map::Ntt);
        carry_t(program, &mut self.sets[T], slots, masked);
        self.gram_products = gram_products(program, slots, self.gram_masks);
    }

    /// Second step on s: the product row carries the key vector, and the squares of the key test start.
    fn carry_key_vector(&mut self, program: &mut Program) {
        let (weights, unscale) = gram_weights(&self.params);
        let gram = gram_values(program, self.gram_products, weights);
        self.unscaled = program.lanes(&[Input { wires: gram, factor: Factor::number(unscale) }]);
        let ones = program.ones(2);
        let zeros = program.lanes(&[Input { wires: ones, factor: Factor::number(Fp::ZERO) }]);
        self.key_vector = program.concat(&[self.s, gram, zeros]);
        self.sets[KEYGEN_PRODUCT].carry_in_row(program, 0, self.key_vector);
        let masks = self.masks.take(GRAM - 1);
        self.squares = program.square(self.unscaled.slice(1, GRAM), masks);
    }

    /// The steps on the key in this round.
    fn key_steps(&mut self, program: &mut Program) -> Result<(), Abort> {
        let mut first = 1;
        if self.params.key == KeyDist::Fips204 {
            first = 3;
            if self.round == 1 {
                self.trits = Trits::new(program, self.trit_sources[0], self.trit_sources[1]);
            } else if self.round == 2 {
                self.trits.open(program);
            } else if self.round == 3 {
                let trits = self.trits.trits(program)?;
                self.s = fips_key(program, trits);
            }
        }
        if self.round == first {
            self.carry_key(program);
        } else if self.round == first + 1 {
            self.carry_key_vector(program);
        }
        Ok(())
    }

    /// The two values of the key test.
    fn tested(&self, program: &mut Program) -> Wires {
        let mut terms = Vec::with_capacity(GRAM - 1);
        for i in 0..GRAM - 1 {
            terms.push(program.at(self.squares, i).times(Fp::ONE));
        }
        let (first, sum) = (program.at(self.unscaled, 0), program.sum(&terms));
        program.list(&[first, sum])
    }

    /// Last round: opens K - R, and a row carries the bits of the key test.
    fn open_shift(&mut self, program: &mut Program) {
        assert!(self.masks.spent(), "the program takes each of its masks");
        let passed = self.test.bits(program, self.params.caps);
        let macs = key_macs(program, &self.sets[KEYGEN_PRODUCT]);
        let mut ordered = Vec::with_capacity(KEY_VECTOR);
        for i in 0..KEY_VECTOR {
            ordered.push(program.at(macs[i % KEYS], i / KEYS));
        }
        let (macs, chi) = (program.list(&ordered), self.sets[KEYGEN_PRODUCT].first_key(program));
        let k = program.concat(&[self.key_vector, chi, macs]);
        self.shift = program.open_masked(k, self.dealt);
        self.sets[TEST_BITS].carry_in_row(program, 0, passed);
    }

    /// Puts the next round of openings into the program, and says whether there was one. The first round opens the
    /// six sums of the test on dealt shares before all else, and the session lists the receivers' values beside them.
    pub fn stage(&mut self, program: &mut Program, toss: &Coin) -> Result<bool, Abort> {
        self.round += 1;
        if self.round == 1 {
            open_dealing_sums(program, toss, self.dealt, self.sum_masks)?;
            link_keys(program, &mut self.sets);
        }
        self.key_steps(program)?;
        match self.round {
            1 => self.test.pairs(program, &mut self.masks),
            2..=6 => {
                if self.round == 2 {
                    self.test.compare_with_p(program);
                }
                self.test.ranges.round(program, &mut self.masks);
            }
            7 => self.test.open_ranges(program),
            8 => {
                let tested = self.tested(program);
                self.test.open_masked(program, tested)?;
            }
            9..=13 => {
                if self.round == 9 {
                    self.test.compare_with_ends(program, self.params.caps);
                }
                self.test.tests.round(program, &mut self.masks);
            }
            14 => self.open_shift(program),
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// What a party keeps after the final check.
    pub fn keep(self, program: &Program) -> Kept {
        Kept {
            conversion: self.sets[CONVERSION].keep(program),
            seed: self.sets[SEED].keep(program),
            test_bits: self.sets[TEST_BITS].keep(program),
            t: self.sets[T].keep(program),
            shift: program.opened_run(self.shift.first, KEY_WITH_MACS).to_vec(),
        }
    }
}

/// Key generation after the final check.
pub struct Kept {
    conversion: Rows,
    seed: Rows,
    test_bits: Rows,
    t: Rows,
    /// The opened K - R.
    shift: Vec<Fp>,
}

impl Kept {
    /// What a party sends for share conversion, before the zero-share.
    pub fn masked(&self, wide: &[i128]) -> Secret<Vec<Fp>> {
        convert::masked(&self.conversion, wide)
    }

    /// The opening of the late seed, what follows it, and the opened K - R.
    pub fn seed(self) -> (Opening, AfterSeed, Vec<Fp>) {
        let seed = self.seed.elements(&[F3::ZERO; 4]);
        (seed, AfterSeed { conversion: self.conversion, test_bits: self.test_bits, t: self.t }, self.shift)
    }
}

/// Key generation after the late seed has opened.
pub struct AfterSeed {
    conversion: Rows,
    test_bits: Rows,
    t: Rows,
}

/// Entry (j, c) of A with centred coefficients, in NTT slots mod P.
fn entry_slots(matrix: &Matrix, j: usize, c: usize) -> Vec<Fp> {
    let mut entry = Vec::with_capacity(N);
    for i in 0..N {
        entry.push(matrix.entry(N * j + i, c));
    }
    inverse_ntt(&mut entry);
    let mut slots = Vec::with_capacity(N);
    for i in 0..N {
        let value = entry[i].value();
        slots.push(Fp::from_i64(if value > Q / 2 { value as i64 - Q as i64 } else { value as i64 }));
    }
    ntt::forward(&mut slots);
    slots
}

/// The factors with which row 2k + h opens NTT slot k of polynomials 3h to 3h + 2 of A s1 + s2 + q kappa.
fn t_factors(matrix: &Matrix) -> Vec<F3> {
    let mut entries = Vec::with_capacity(LEN_K * PART_1);
    for jc in 0..LEN_K / N * PART_1 {
        entries.extend_from_slice(&entry_slots(matrix, jc / PART_1, jc % PART_1));
    }
    let mut factors = Vec::with_capacity(T_ROWS * T_MASKS);
    for i in 0..T_ROWS * T_MASKS {
        let (row, mask) = (i / T_MASKS, i % T_MASKS);
        if mask < PART_1 {
            let (at, step) = (N * (PART_1 * 3 * (row % 2) + mask) + row / 2, N * PART_1);
            factors.push(F3([entries[at], entries[at + step], entries[at + 2 * step]]));
        } else {
            factors.push(power(mask - PART_1));
        }
    }
    factors
}

impl AfterSeed {
    /// The openings of the last call: the two bits of the key test, the weighted sums of share conversion, and the
    /// masked t under the matrix that the seed fixed. The sums are those of the masked opening of s1.
    pub fn claims(self, matrix: &Matrix, weights: &Weights, sums: &[Fp]) -> Vec<Opening> {
        let bits = self.test_bits.elements(&[F3::ZERO]);
        let conversion = convert::claims(self.conversion, weights, sums, &[Fp::ZERO; BASE]);
        vec![bits, conversion, self.t.combine(t_factors(matrix), &[F3::ZERO; T_ROWS])]
    }
}

/// t + q kappa by coefficient, from the returned values of the rows of t.
pub fn t_values(opened: &[Fp]) -> Vec<Fp> {
    let mut slots = vec![Fp::ZERO; LEN_K];
    for i in 0..LEN_K {
        let (row, j) = (i / KEYS, i % KEYS);
        slots[N * (3 * (row % 2) + j) + row / 2] = opened[i];
    }
    ntt::inverse_each(&mut slots);
    slots
}

/// Whether both bits of the key test are 1, and each value of t + q kappa lies below 2^20 q. Then that value is the
/// integer A s1 + s2 + q kappa with no wrap mod P, and t is its residue mod q.
pub fn test_key(bits: &[Fp], t: &[Fp]) -> Result<(), Abort> {
    let mut holds = bits[0] == Fp::ONE && bits[1] == Fp::ONE && bits[2] == Fp::ZERO;
    for i in 0..t.len() {
        holds = holds && t[i].value() < (Q as u64) << QUOTIENT_BITS;
    }
    check(Abort::KeyRefused, holds)
}

#[cfg(test)]
pub(crate) mod tests;
