//! Encryption of the table's rows under given secrets, for a trusted dealer, tests and simulations.
//!
//! The caller draws the secrets, the errors and the uniform halves. Whoever runs a dealer holds all keys.
//! The calls that form rows and the tests on keys make no branch or division on these inputs; key generation runs
//! the former on secret masks. The methods of Dealer and the tests panic on inputs of other lengths than they state.
//! Each public call overwrites the stack below it when it ends, and so does each of its jobs on a secret.
//! The calls take the portable kernel or that for AVX2, which the check on secrets traces, and not that for AVX-512.
use crate::bgv::{Context, LEVELS, PRIMES, SwitchingKey, dropped, places};
use crate::circuit::{CONJUGATE_LEVEL, CONJUGATE_ROWS, nonce_factor};
use crate::generator::{NoncePlace, POLYS, PRODUCT_WEIGHT, RATIO, nonce_place};
use crate::kernel::{Kernel, ROW, invm, mulm, power_of_generator, product};
use crate::keys::empty_keys;
use crate::opening::{self, LIMBS, STRIDE, lock_runs, reduce, scaled};
use crate::parallel::*;
use crate::plaintext::{DEGREE, FULL, ODD, P4, PiPower, ROWS, Slot, Slots, inverse_p4, mul_p4, slot_row};
use crate::table::{Row, RowKind, place};
use zeroize::{Zeroize, Zeroizing};

/// The bound on the Euclidean norm of a row's error, which the noise certificate takes as given.
pub const ROW_BOUND: u64 = 42_200;
/// The bound on the Euclidean norm of a seed row's short value, 9,380 times 284.2. The certificate takes a bound just
/// above it.
pub const SEED_BOUND: u64 = 2_665_796;
/// The bytes of stack that a call or a job overwrites. The deepest call reaches under 20 kB down.
const STACK: usize = 1 << 16;
/// The same for the two calls that go through their input once and call no transform.
const FLAT: usize = 1 << 10;

/// The factor by which the conjugate row k multiplies the conjugate of polynomial j of s, as its 240
/// coefficients at X^0. It has one value at the slot row that holds polynomial j of the nonce, and none at
/// the other slot rows. Rows 0 to 2 serve the attempts k and k + 3, and rows 3 and 4 serve attempt 6 in the
/// first and the second ciphertext.
pub(crate) fn conjugate_factor(slots: &Slots, power: &PiPower, k: usize, j: usize) -> Vec<i64> {
    let NoncePlace { ciphertext, place, coordinate } = nonce_place(if k < 3 { k } else { 6 }, j);
    if k >= 3 && ciphertext != k - 3 {
        return vec![0; ROWS];
    }
    // The read-out of the product has the weight 1 on each row, and a slot meets its conjugate in that sum.
    let over = [slots.value(power.cofactor), nonce_factor(), 2, [1, 7 * slots.delta_theta % P4][coordinate]];
    let weight = (PRODUCT_WEIGHT * if j < 5 { 1 } else { RATIO }) as u64;
    let value =
        mul_p4(mul_p4(dropped(CONJUGATE_LEVEL, CONJUGATE_LEVEL), weight), inverse_p4(product(over, P4)));
    let mut v = vec![Slot(0, 0); DEGREE];
    v[slot_row(0, place) * ROW..][..ROW].fill([Slot(value, 0), Slot(0, value)][coordinate]);
    slots.encode(&v, power).into_iter().step_by(ROW).collect()
}

/// The factors of all conjugate rows, by row and polynomial.
pub(crate) fn conjugate_factors(cx: &Context) -> Vec<Vec<Vec<i64>>> {
    let slots = Slots::new();
    let row = |k: usize| (0..POLYS).map(|j| conjugate_factor(&slots, cx.power(FULL), k, j)).collect();
    (0..CONJUGATE_ROWS).into_par_iter().map(row).collect()
}

/// The residues of integers of size below 2^62 modulo a prime below 2^31, with no branch or division on them.
pub fn residues(x: &[i64], p: u64) -> Zeroizing<Vec<u32>> {
    ct::wiped!(FLAT, {
        let mut out = Zeroizing::new(vec![0; x.len()]);
        reduce(&mut out, x, p);
        out
    })
}

/// The plaintext of a conjugate row modulo p, up to multiples of p: the sum over j of its factor times s_j(X^-1).
/// A factor is below 2^21 in size and a residue below 2^31, so eleven products sum below 2^56 and none wraps.
fn conjugate_plaintext(factors: &[Vec<i64>], signing: &[i64], p: u64) -> Zeroizing<Vec<i64>> {
    let mut sum = Zeroizing::new(vec![0i64; DEGREE]);
    for (s, factors) in residues(signing, p).chunks(ROW).zip(factors) {
        for (row, factor) in sum.chunks_mut(ROW).zip(factors) {
            row[0] = row[0].wrapping_add(factor.wrapping_mul(s[0] as i64));
            for i in 1..ROW {
                row[i] = row[i].wrapping_sub(factor.wrapping_mul(s[ROW - i] as i64));
            }
        }
    }
    sum
}

/// An element of the small ring as an element of the main ring. The unit of Z[zeta_5] is minus the sum of its
/// basis.
pub(crate) fn into_main(x: &[i64]) -> Zeroizing<Vec<i64>> {
    Zeroizing::new((0..DEGREE).map(|j| x[j % opening::DEGREE].wrapping_neg()).collect())
}

impl Context {
    /// The slots on the primes at these places, limb after limb. They lie in no pooled limb, and no branch or
    /// division reads the integers, so they may be secret.
    pub(crate) fn slots(&self, x: &[i64], places: &[usize]) -> Vec<u32> {
        let mut out = vec![0; places.len() * DEGREE];
        out.par_chunks_mut(DEGREE).zip(places).for_each(|(limb, &i)| self.secret_limb(limb, x, i));
        out
    }

    fn secret_limb(&self, limb: &mut [u32], x: &[i64], i: usize) {
        ct::wiped!(STACK, { self.to_slots(limb, x, i) })
    }
}

/// Forms the stored halves of the rows of the main ring.
pub struct Dealer {
    cx: Context,
    keys: Vec<SwitchingKey>,
    /// The main key and the opening key, in slots on all primes.
    main: Zeroizing<Vec<u32>>,
    opening: Zeroizing<Vec<u32>>,
    /// The square of the main key, where it is given apart from the key. Else it is empty, and the rows form it. An
    /// Option would have unset bytes, which take along what lay on the stack.
    square: Zeroizing<Vec<u32>>,
    factors: Vec<Vec<Vec<i64>>>,
    signing: Zeroizing<Vec<i64>>,
    gamma: Zeroizing<Vec<i64>>,
}

impl Dealer {
    /// Takes the main key (61,440 values), the opening key (15,360), s = (s1, s2) (2,816) and Gamma (128),
    /// all by coefficient.
    pub fn new(main: &[i64], opening: &[i64], signing: &[i64], gamma: &[i64]) -> Self {
        ct::wiped!(STACK, {
            let lengths = (main.len(), opening.len(), signing.len(), gamma.len());
            assert_eq!(lengths, (DEGREE, opening::DEGREE, POLYS * ROW, ROW / 2));
            let cx = Context::with(Kernel::for_secrets);
            let in_slots = |x: &[i64]| Zeroizing::new(cx.slots(x, &places(LEVELS, 5)));
            let (main, opening) = (in_slots(main), in_slots(&into_main(opening)));
            let (factors, signing, gamma) =
                (conjugate_factors(&cx), signing.to_vec().into(), gamma.to_vec().into());
            Self {
                keys: empty_keys(),
                main,
                opening,
                square: Zeroizing::default(),
                factors,
                signing,
                gamma,
                cx,
            }
        })
    }

    /// The same, with the square of the main key given by coefficient (61,440 values) rather than formed from the
    /// key. Each row is then a linear function of its inputs, so that sums of inputs give sums of rows: key
    /// generation forms the rows on each party's masks and adds them. The inputs may be any integers below 2^62 in size.
    pub fn linear(main: &[i64], square: &[i64], opening: &[i64], signing: &[i64], gamma: &[i64]) -> Self {
        ct::wiped!(STACK, {
            assert_eq!(square.len(), DEGREE);
            let mut dealer = Self::new(main, opening, signing, gamma);
            dealer.square = Zeroizing::new(dealer.cx.slots(square, &places(LEVELS, 5)));
            dealer
        })
    }

    /// The half c0 of a row of the main ring in slots, from its uniform half c1 in slots. small is the row's
    /// error by coefficient. For a seed row it is the short value w, and the phase c0 + c1 sk is w / pi.
    pub fn stored(&self, row: &Row, uniform: &[u32], small: &[i64]) -> Vec<u32> {
        ct::wiped!(STACK, {
            assert_eq!((uniform.len(), small.len()), (row.primes.len() * DEGREE, DEGREE));
            let places: Vec<usize> = row.primes.iter().map(|&p| place(p)).collect();
            let mut stored = self.cx.slots(small, &places);
            let limbs = stored.par_chunks_mut(DEGREE).zip(uniform.par_chunks(DEGREE)).zip(&places);
            limbs.for_each(|((c0, c1), &i)| self.limb(row, c0, c1, i));
            stored
        })
    }

    /// The limb of c0 on prime i, from the slots of the error.
    fn limb(&self, row: &Row, c0: &mut [u32], c1: &[u32], i: usize) {
        ct::wiped!(STACK, {
            let (kernel, p) = (&self.cx.kernels[i], PRIMES[i]);
            if row.kind == RowKind::Seed {
                self.cx.scale_parts(c0, i, self.cx.pi_inverse(1, i));
            }
            let mut term = self.payload(row, i);
            kernel.add(c0, &term);
            kernel.smul(c0, invm(kernel.r(), p));
            // c1 is plain and the key carries the kernel's factor, so their product is plain.
            let key = if row.kind == RowKind::ToOpening { &self.opening } else { &self.main };
            kernel.mul(&mut term, c1, &key[i * DEGREE..(i + 1) * DEGREE]);
            kernel.sub(c0, &term);
        })
    }

    /// What the row encrypts modulo prime i, in slots with the kernel's factor.
    fn payload(&self, row: &Row, i: usize) -> Zeroizing<Vec<u32>> {
        let (cx, kernel, p) = (&self.cx, &self.cx.kernels[i], PRIMES[i]);
        let main = &self.main[i * DEGREE..(i + 1) * DEGREE];
        let mut term = Zeroizing::new(vec![0u32; DEGREE]);
        if let Some(key) = row.kind.key().map(|key| &self.keys[key]) {
            // The row of a digit holds sk^2, sk or an image of sk, times the special primes, on the limbs of
            // that digit alone.
            if key.digits(key.level)[row.number].contains(&i) {
                match &key.map {
                    Some(map) => kernel.permute(&mut term, main, map.map()),
                    None if key.to_opening => term.copy_from_slice(main),
                    // Slots of a key and the product of two keys' slots carry the same factor.
                    None if self.square.is_empty() => kernel.mul(&mut term, main, main),
                    None => term.copy_from_slice(&self.square[i * DEGREE..(i + 1) * DEGREE]),
                }
                kernel.smul(&mut term, product(PRIMES[LEVELS..LEVELS + key.special].iter().copied(), p));
            }
        } else if row.kind == RowKind::ConjugateKey {
            term = Zeroizing::new(
                cx.slots(&conjugate_plaintext(&self.factors[row.number], &self.signing, p), &[i]),
            );
            cx.scale_parts(&mut term, i, cx.pi_inverse(FULL, i));
        } else if row.kind == RowKind::Gamma {
            reduce(&mut term[..self.gamma.len()], &self.gamma, p);
            kernel.ntt(&mut term);
            kernel.smul(&mut term, mulm(scaled(1, P4)[i], kernel.r(), p));
        }
        term
    }
}

/// Empties a list and wipes its block, since unset bytes of its items hold what lay on the stacks that formed them.
pub(crate) fn wipe_list<T>(list: &mut Vec<T>) {
    list.clear();
    list.spare_capacity_mut().zeroize();
}

impl Drop for Dealer {
    fn drop(&mut self) {
        wipe_list(&mut self.keys);
    }
}

/// A lock key as an element of the small ring, from its 960 values.
pub fn spread(lock_key: &[i64]) -> Zeroizing<Vec<i64>> {
    ct::wiped!(FLAT, {
        let mut x = Zeroizing::new(vec![0; opening::DEGREE]);
        for [at, place] in lock_runs() {
            x[place..place + STRIDE].copy_from_slice(&lock_key[at..at + STRIDE]);
        }
        x
    })
}

/// The half c0 of a lock row, from the opening key, the 960 values of the row's lock key, the uniform half c1
/// and the error, all by coefficient. Row (h, g) holds Q' D ok^h on the three primes of digit g and 0 on the
/// others, for the lock key D, the opening key ok and the product Q' of the two special primes.
pub fn lock_row(row: &Row, opening: &[i64], lock_key: &[i64], uniform: &[u32], error: &[i64]) -> Vec<u32> {
    ct::wiped!(STACK, {
        let (h, g) = (row.number / 2 % 2, row.number % 2);
        let mut stored = Vec::with_capacity(uniform.len());
        for (i, (c1, &p)) in uniform.chunks(opening::DEGREE).zip(&row.primes).enumerate() {
            let kernel = Kernel::for_secrets(&[7, 11], p);
            let slots = |mut x: Zeroizing<Vec<u32>>, k: u64| {
                kernel.ntt(&mut x);
                kernel.smul(&mut x, k);
                x
            };
            let small = |x: &[i64], k| slots(residues(x, p), k);
            let in_digit = i < LIMBS && i / 3 == g;
            let special = if in_digit { product(row.primes[LIMBS..].iter().copied(), p) } else { 0 };
            // c0 = e + Q' D - c1 ok for h = 0, and c0 = e + (Q' D - c1) ok for h = 1.
            let (mut c0, mut factor) = (small(error, 1), slots(c1.to_vec().into(), p - 1));
            kernel.add(if h == 0 { &mut c0 } else { &mut factor }, &small(&spread(lock_key), special));
            kernel.mac(&mut c0, &factor, &small(opening, kernel.r()));
            kernel.intt(&mut c0, 1);
            stored.extend_from_slice(&c0);
        }
        stored
    })
}

/// The half c0 of a lock row with no error, as a linear function of the opening key, the row's lock key D and the
/// product D ok given apart from them, all by coefficient: c0 = Q' D - c1 ok for h = 0 and Q' D ok - c1 ok for
/// h = 1, on the three primes of digit g, and -c1 ok on the others. Key generation sums it over parties' masks.
/// The result shows the opening key until an error is added, so it is wiped on drop.
pub fn lock_row_linear(
    row: &Row,
    opening: &[i64],
    lock_key: &[i64],
    lock_product: &[i64],
    uniform: &[u32],
) -> Zeroizing<Vec<u32>> {
    ct::wiped!(STACK, {
        let (h, g) = (row.number / 2 % 2, row.number % 2);
        let mut stored = Zeroizing::new(Vec::with_capacity(uniform.len()));
        for (i, (c1, &p)) in uniform.chunks(opening::DEGREE).zip(&row.primes).enumerate() {
            let kernel = Kernel::for_secrets(&[7, 11], p);
            let slots = |mut x: Zeroizing<Vec<u32>>, k: u64| {
                kernel.ntt(&mut x);
                kernel.smul(&mut x, k);
                x
            };
            let small = |x: &[i64], k| slots(residues(x, p), k);
            let in_digit = i < LIMBS && i / 3 == g;
            let special = if in_digit { product(row.primes[LIMBS..].iter().copied(), p) } else { 0 };
            let source = if h == 0 { spread(lock_key) } else { Zeroizing::new(lock_product.to_vec()) };
            let (mut c0, minus_c1) = (small(&source, special), slots(c1.to_vec().into(), p - 1));
            kernel.mac(&mut c0, &minus_c1, &small(opening, kernel.r()));
            kernel.intt(&mut c0, 1);
            stored.extend_from_slice(&c0);
        }
        stored
    })
}

/// The sizes of keys count in units of 2^-24, so energies (squared sizes) count in units of 2^-48.
pub const ENERGY_BITS: u32 = 48;
/// The bounds on the three sizes of the main key, as energies. The size 643.8 is rounded down to a unit.
const MAIN_BOUNDS: [u128; 3] =
    [((6_438 << 24) / 10u128).pow(2), 2_255_000 << ENERGY_BITS, 230_680_000 << ENERGY_BITS];
/// The bound on the energy of the opening key at one embedding, for the size 902.5.
const OPENING_BOUND: u128 = ((9_025 << 24) / 10u128).pow(2);

/// cos(2 pi k/m) times 2^40, within 1/2 + 2^-15, for m up to 2^11. The angle x lies in 0..pi and counts in units of
/// 2^-60. The series stops before x^32/32! < 2^-64, and its roundings sum under 2 cosh(pi) + 2 < 32 units.
fn cosine(k: usize, m: usize) -> i64 {
    const TURN: i128 = 7_244_019_458_077_122_842;
    let x = TURN * (k % m).min(m - k % m) as i128 / m as i128;
    let (square, mut sum) = ((x * x) >> 60, 0);
    for n in 0..16 {
        sum = (1 << 60) - ((square * sum) >> 60) / ((31 - 2 * n) * (32 - 2 * n));
    }
    ((sum + (1 << 19)) >> 20) as i64
}

/// The powers of e^(2 pi i/m) times 2^40, each within 1 as a complex number.
fn roots(m: usize) -> Vec<[i64; 2]> {
    let mut roots = Vec::with_capacity(m);
    for k in 0..m {
        roots.push([cosine(k, m), cosine(4 * k + 3 * m, 4 * m)]);
    }
    roots
}

/// The size of an integer, by a mask.
fn size(x: i128) -> u128 {
    (x ^ (x >> 127)).wrapping_sub(x >> 127) as u128
}

/// The larger of two values below 2^127, by a mask.
fn larger(a: u128, b: u128) -> u128 {
    let (below, differ) = (core::hint::black_box((a.wrapping_sub(b) as i128 >> 127) as u64), a ^ b);
    let high = (a >> 64) as u64 ^ (below & (differ >> 64) as u64);
    (high as u128) << 64 | (a as u64 ^ (below & differ as u64)) as u128
}

/// A bound on an energy, from both parts of a value in units of 2^-80 and their allowance in units of 2^-24.
fn energy(re: i128, im: i128, allowance: u128) -> u128 {
    let (re, im) = (size(re >> 56).wrapping_add(allowance), size(im >> 56).wrapping_add(allowance));
    re.wrapping_mul(re).wrapping_add(im.wrapping_mul(im))
}

/// Bounds on the largest energy and on the sum of the energies of a complex polynomial in X, given in units of 2^-40,
/// at the roots of X^256 + 1. The same four sums give its values at a root and at the conjugate root.
fn row_sizes(z: &[[i64; ROW]; 2], even: &[[i64; 2]], allowance: u128) -> [u128; 2] {
    let (mut most, mut total) = (0, 0u128);
    for j in 0..ROW / 2 {
        let mut sums = [0i128; 4];
        for i in 0..ROW {
            let root = even[(2 * j + 1) * i % (2 * ROW)];
            for part in 0..4 {
                sums[part] =
                    sums[part].wrapping_add((z[part / 2][i] as i128).wrapping_mul(root[part % 2] as i128));
            }
        }
        let at_root = energy(sums[0].wrapping_sub(sums[3]), sums[2].wrapping_add(sums[1]), allowance);
        let at_conjugate = energy(sums[0].wrapping_add(sums[3]), sums[2].wrapping_sub(sums[1]), allowance);
        most = larger(most, larger(at_root, at_conjugate));
        total = total.wrapping_add(at_root).wrapping_add(at_conjugate);
    }
    [most, total]
}

/// Upper bounds on three energies of an element of the main ring (m = 385) or of the small ring (m = 77), over one of
/// each conjugate pair of complex embeddings: the largest at one embedding, the largest sum on a row of 256, and the
/// whole sum. A row sends each odd root of unity to its k-th power, for a unit k below m/2.
///
/// Let l be the sum of the sizes of the coefficients. No sum is rounded, and each root errs by at most 1, so a value
/// times 2^80 errs by at most (2^41 + 1) l. After the shift each of its two parts errs by under (l >> 15) + 2 units
/// of 2^-24, the allowance that each part adds to its size. So no bound lies below its energy, and the root of a
/// bound on n embeddings lies within sqrt(8n) allowances of the true root. The mean energy is at least the squared
/// norm over 240 (over 60 for m = 77). So an element inside the bounds on either key has l < 2^18.4 (or 2^19.8), and
/// it passes if it lies inside 1 - 2^-24 times them.
///
/// For coefficients below 2^15 in size, l is below 2^31, the first sums stay below 2^63, the second below 2^112 and
/// the bounds below 2^127. With a larger coefficient the mean energy is at least 2^30/240, which is above both bounds
/// at one embedding, and all three results are the largest integer.
fn sizes(x: &[i64], m: usize) -> [u128; 3] {
    let (odd, even, mut powers) = (roots(385), roots(2 * ROW), Vec::new());
    for row in 0..x.len() / ROW {
        let mut power = 0;
        for axis in 0..3 {
            let (r, stride) = ODD[axis];
            if m.is_multiple_of(r) {
                power += 385 / r * power_of_generator(r, row / stride % (r - 1));
            }
        }
        powers.push(power);
    }
    let (mut length, mut bits) = (0u128, 0);
    for i in 0..x.len() {
        length = length.wrapping_add(size(x[i] as i128));
        bits |= size(x[i] as i128);
    }
    let (allowance, mut out) = ((length >> 15).wrapping_add(2), [0u128; 3]);
    for k in 1..m / 2 + 1 {
        if k % 7 != 0 && k % 11 != 0 && (k % 5 != 0 || m == 77) {
            let mut z = Zeroizing::new([[0i64; ROW]; 2]);
            for row in 0..powers.len() {
                let [re, im] = odd[powers[row] * k % 385];
                for i in 0..ROW {
                    z[0][i] = z[0][i].wrapping_add(x[row * ROW + i].wrapping_mul(re));
                    z[1][i] = z[1][i].wrapping_add(x[row * ROW + i].wrapping_mul(im));
                }
            }
            let [most, total] = row_sizes(&z, &even, allowance);
            out = [larger(out[0], most), larger(out[1], total), out[2].wrapping_add(total)];
        }
    }
    let far = (0i128.wrapping_sub((bits >> 15) as i128) >> 127) as u128;
    [out[0] | far, out[1] | far, out[2] | far]
}

/// Upper bounds on the three sizes of the main key (61,440 values) that the noise certificate bounds, in units of
/// 2^-48: its largest energy at one embedding, its largest energy on one row of embeddings, and its whole energy on
/// the kept half.
pub fn main_key_sizes(main: &[i64]) -> [u128; 3] {
    ct::wiped!(STACK, {
        assert_eq!(main.len(), DEGREE);
        sizes(main, 385)
    })
}

/// Whether sizes of the main key keep the bounds that the noise certificate takes.
pub(crate) fn sizes_fit(sizes: [u128; 3]) -> bool {
    (sizes[0] <= MAIN_BOUNDS[0]) & (sizes[1] <= MAIN_BOUNDS[1]) & (sizes[2] <= MAIN_BOUNDS[2])
}

/// Whether the main key keeps the bounds that the noise certificate takes.
pub fn main_key_fits(main: &[i64]) -> bool {
    ct::wiped!(STACK, { sizes_fit(main_key_sizes(main)) })
}

/// Whether the opening key (15,360 values) keeps the bound on each embedding.
pub fn opening_key_fits(opening: &[i64]) -> bool {
    ct::wiped!(STACK, {
        assert_eq!(opening.len(), opening::DEGREE);
        sizes(opening, 77)[0] <= OPENING_BOUND
    })
}

#[cfg(test)]
mod tests;
