//! The digest: `ct`, the error digits in the slots after the signers, and the rounds over F' that bind the slot bits.
//! This follows moraine-flat.md, section 4 (the digest) and section 5, steps 2 and 3, and for the registered form
//! moraine-flat-registered.md, section 1.
//! The rounds run on transforms. A ring product's value at rho' is a weighted sum over the transform's points, and
//! these weights enter the matrix's table at the first fold.
use super::lanes::*;
use super::planes::Map;
use crate::SlotOracle;
use engine::boolean::arr::from_fn;
use engine::boolean::arr::map;
use engine::boolean::simd::Buf;
use engine::boolean::simd::transpose8x8_q;
use engine::lattice::fq::V;
use engine::lattice::fq::vz;
use flat_verify::fp;
use flat_verify::fp::Fp;
#[cfg(not(feature = "gf192"))]
use flat_verify::keys::Key;
use flat_verify::matrix::DEGREE as RING;
use flat_verify::mldsa::N;
use flat_verify::pins::Digits;
use flat_verify::pins::Pin;
use flat_verify::planes;
use flat_verify::planes::DIGITS;
use flat_verify::primes;
use flat_verify::primes::in_place;
use rayon::prelude::*;

/// The count of vectors of eight points in one transform.
const EIGHTS: usize = RING / 8;
/// The transforms of polynomials in groups of eight: entry `[EIGHTS g + c][l]` holds points `8 c` to `8 c + 7` of
/// polynomial `8 g + l`.
type Groups = Buf<[V; 8]>;
/// Transforms a group that holds one polynomial a lane, and puts it into the order of `Groups`.
fn transform_group(group: &mut [[V; 8]]) {
    transform(group.as_flattened_mut());
    for x in group {
        *x = transpose8x8_q(*x)
    }
}
/// Transforms one half of the signers' matrices: `a` or `b` for each of the `s` signers.
fn matrices(s: usize, half: impl Fn(usize) -> Vec<u64> + Sync) -> Groups {
    let mut out = Groups::pooled(EIGHTS * s.div_ceil(8));
    out.par_chunks_mut(EIGHTS).enumerate().for_each(|(g, group)| {
        let rows: Vec<Vec<u64>> = (8 * g..s.min(8 * g + 8)).map(&half).collect();
        for (c, x) in group.iter_mut().enumerate() {
            *x = transpose8x8_q(from_fn(|l| rows.get(l).map_or(vz(), |r| lanes(r.as_chunks().0[c]))))
        }
        transform_group(group)
    });
    out
}
/// Fills in the transforms of each ciphertext's digits for the groups of slots in a range.
fn digits(pin: &Pin, c1: &SlotOracle, groups: core::ops::Range<usize>, out: &mut [Groups]) {
    let parts = planes::digits(pin.form, pin.digits().bits);
    out.par_iter_mut().enumerate().for_each(|(i, out)| {
        let own = parts.iter().filter(|p| p.segment / DIGITS == i);
        let map = Map::new(&own.copied().collect::<Vec<_>>());
        let out = out[EIGHTS * groups.start..EIGHTS * groups.end].par_chunks_mut(EIGHTS);
        out.zip(groups.clone()).for_each(|(group, g)| {
            map.read(c1.block(), pin.n, g, group.as_flattened_mut(), |digit, u| DIGITS * u + digit % DIGITS);
            transform_group(group)
        })
    })
}
/// Points `8 c` to `8 c + 7` of polynomial `j`, or zero past the last group.
#[inline(always)]
fn entry(groups: &Groups, j: usize, c: usize) -> V {
    groups.get(EIGHTS * (j / 8) + c).map_or(vz(), |g| g[j % 8])
}

/// The digest `ct`, with the transforms that the slot rounds read again.
pub struct Digested {
    /// The bytes of `ct`, empty in the forms with no digest.
    pub ct: Vec<u8>,
    /// The transforms of `a` and of `b` for each signer.
    matrices: [Groups; 2],
    /// The transforms of the digits, one entry for each ciphertext.
    digits: Vec<Groups>,
}
/// Writes the error digits of the dropped part `x` of a coefficient into the entries of its half.
fn error_parts(digits: &Digits, half: usize, x: u64, out: &mut [u8]) {
    let (all, mut rest) = (digits.errors, x);
    let mut groups = (0..all.len()).rev().filter(|g| all[*g].0 == half);
    // The top digit takes the least value that leaves a rest within the reach of the other digits.
    let top = groups.next().expect("each half has digits");
    let room = (all[top - 1].1 << digits.bits) - 1;
    let last = rest.saturating_sub(room).div_ceil(all[top].1);
    out[top] = last as u8;
    rest -= last * all[top].1;
    for g in groups {
        out[g] = (rest / all[g].1) as u8;
        rest %= all[g].1
    }
}
/// The count of products that a sum takes before it must reduce, so that it cannot overflow.
const TERMS: usize = 1 << 10;
/// Computes `ct` from the signers' plane blocks and writes the error digits into the slots after the signers.
/// Those slots must be zero on entry.
#[cfg(not(feature = "gf192"))]
pub fn digest(pin: &Pin, signers: &[&Key], c1: &mut SlotOracle) -> Digested {
    let matrix = |j: usize, half: usize| signers[j].matrix_half(half);
    digest_with(pin, signers.len(), matrix, c1)
}
/// Does the same for `s` signers, where `matrix(j, half)` gives `a` (half 0) or `b` (half 1) of signer `j`.
pub fn digest_with(
    pin: &Pin,
    s: usize,
    matrix: impl Fn(usize, usize) -> Vec<u64> + Sync,
    c1: &mut SlotOracle,
) -> Digested {
    if !pin.digested() {
        let none = || Groups::pooled(0);
        return Digested { ct: Vec::new(), matrices: [none(), none()], digits: Vec::new() };
    }
    let (groups, shape) = (pin.slots(s).div_ceil(8), &pin.digits());
    let pooled = |_| Groups::pooled(EIGHTS * groups);
    let mut all: Vec<Groups> = (0..shape.ciphertexts()).map(pooled).collect();
    let half = |half: usize| matrices(s, |j| matrix(j, half));
    let both = || rayon::join(|| half(0), || half(1));
    let matrices: [Groups; 2] = rayon::join(both, || digits(pin, c1, 0..s.div_ceil(8), &mut all)).0.into();
    // Entry EIGHTS i + c holds eight points of ciphertext i, with Y_1 and Y_2 in the first two lanes.
    let product = |at: usize| {
        let (digits, mut sums) = (&all[at / EIGHTS], [Sum::zero(); 2]);
        for g in 0..s.div_ceil(8) {
            let at = EIGHTS * g + at % EIGHTS;
            for (l, d) in digits[at].into_iter().enumerate() {
                sums[0].add(matrices[0][at][l], shift(d));
                sums[1].add(matrices[1][at][l], shift(d))
            }
            if (8 * g + 8) % TERMS == 0 {
                sums = map(sums, |s| Sum::of(s.reduce()))
            }
        }
        transpose8x8_q(from_fn(|l| sums.get(l).map_or(vz(), |s| s.reduce())))
    };
    let count = EIGHTS * all.len();
    let mut values: Vec<[V; 8]> = (0..count).into_par_iter().map(product).collect();
    values.par_chunks_mut(EIGHTS).for_each(|one| {
        transposed(one.as_flattened_mut());
        mirror(one.as_flattened_mut())
    });
    let kept = primes::kept_bits(pin);
    let dropped = kept.map(|k| fp::BITS - k);
    // Eight fields of k1 + k2 bits fill whole bytes.
    let mut ct = vec![0; primes::ct_bytes(pin)];
    ct.par_chunks_mut((kept[0] + kept[1]) as usize).zip(&values).for_each(|(out, eight)| {
        let (mut out, mut pending, mut bits) = (out.iter_mut(), 0u128, 0);
        for (x, half) in eight.iter().flat_map(|x| [(words(*x), 0), (words(*x), 1)]) {
            pending |= ((x[half] >> dropped[half]) as u128) << bits;
            bits += kept[half];
            for byte in out.by_ref().take(bits as usize / 8) {
                *byte = pending as u8;
                pending >>= 8
            }
            bits %= 8
        }
    });
    if pin.slots(s) > s {
        // The error digits of field v of ct start at v times the count of error weights.
        let stride = shape.errors.len();
        let mut parts = vec![0; stride * RING * all.len()];
        let fields = parts.par_chunks_mut(stride).zip(values.as_flattened());
        fields.for_each(|(out, x)| {
            for half in 0..2 {
                let low = words(*x)[half] & ((1 << dropped[half]) - 1);
                error_parts(shape, half, low, out)
            }
        });
        let places: Vec<_> = primes::error_digits(pin).enumerate().collect();
        let rows = c1.block_mut().par_chunks_mut(1 << pin.n).enumerate();
        rows.take(16 * (shape.bits * shape.in_error_slot()).div_ceil(4)).for_each(|(x, row)| {
            for plane in 4 * (x / 16)..4 * (x / 16) + 4 {
                for (f, e) in places.iter().filter(|(_, e)| e.digit == plane / shape.bits) {
                    let first = RING * e.ciphertext + DIGITS * 16 * (x % 16) + e.residue;
                    let bit = |i: usize| {
                        let digit = parts[stride * (first + DIGITS * i) + f / DIGITS % stride];
                        ((digit >> (plane % shape.bits) & 1) as u64) << (4 * i + plane % 4)
                    };
                    row[s + e.slot] |= (0..16).map(bit).sum::<u64>()
                }
            }
        });
        digits(pin, c1, s / 8..groups, &mut all)
    }
    Digested { ct, matrices, digits: all }
}

/// Gives the weights on the transform's points that turn the transform of `d` into the sum of `table[t] d[t]`.
fn on_points(table: &[Fp]) -> Vec<Fp8> {
    let coordinates = |x: &Fp| lanes(from_fn(|l| x.0.get(l).map_or(0, |c| *c)));
    let mut a: Vec<[V; 8]> = table.as_chunks().0.iter().map(|x| x.each_ref().map(coordinates)).collect();
    mirror(a.as_flattened_mut());
    transform_group(&mut a);
    a.into_iter().map(|g| Fp8(from_fn(|t| g[t]))).collect()
}
/// The matrix's side and the digits' side of one slot at eight points.
type Pair = [[V; fp::DEGREE]; 2];
/// One ciphertext's part of the slot rounds over F'.
struct Part<'a> {
    /// The transforms of `a` and `b` for each signer.
    matrices: &'a [Groups; 2],
    /// The transforms of this ciphertext's digits for each slot.
    digits: &'a Groups,
    /// The count of signers.
    signers: usize,
    /// The slots in use that no fold has removed.
    slots: usize,
    /// Half the count of slots whose bits are not bound yet.
    half: usize,
    /// The weights on the points that give a product's value at rho'.
    weights: Vec<Fp8>,
    /// The weights on the points for each error slot.
    errors: Vec<Vec<Fp8>>,
    /// After the first fold: for each eight points, a run of `stride` pairs, of which the first `slots` are in use.
    tables: Option<Buf<Pair>>,
    /// The length of each run in `tables`.
    stride: usize,
    /// The message (m0, m2) of the open round.
    message: [Fp; 2],
}
/// The count of pairs whose products one sum takes without overflow.
const RUN: usize = 128;
/// Computes the sums m0 and m2 of a round on the tables of eight points.
fn sums(table: &[Pair], half: usize) -> [Fp8; 2] {
    let (low, top) = table.split_at(half.min(table.len()));
    let mut out = [Fp8::zero(); 2];
    for (r, run) in low.chunks(RUN).enumerate() {
        let mut s = map(out, Sum8::of);
        for (j, a) in run.iter().enumerate() {
            let (a, b) = (map(*a, Fp8), top.get(RUN * r + j).map_or([Fp8::zero(); 2], |b| map(*b, Fp8)));
            s[0].add(a[0], &a[1].shift());
            s[1].add(b[0].sub(a[0]), &b[1].sub(a[1]).shift())
        }
        out = map(s, Sum8::reduce)
    }
    out
}
/// Adds the sums of all points and folds the eight lanes of each into one value of F'.
fn total(parts: impl ParallelIterator<Item = [Fp8; 2]>) -> [Fp; 2] {
    let add = |a: [Fp8; 2], b: [Fp8; 2]| [0, 1].map(|i| Fp8(from_fn(|t| add(a[i].0[t], b[i].0[t]))));
    parts.reduce(|| [Fp8::zero(); 2], add).map(Fp8::sum)
}
/// The slot rounds over F' of section 5, step 3. The claim is a sum over ciphertexts, and so is each message.
pub struct SlotRounds<'a>(Vec<Part<'a>>);
impl<'a> SlotRounds<'a> {
    /// Opens the first slot round for the given count of signers, with `point` as rho'.
    pub fn new(pin: &Pin, signers: usize, digested: &'a Digested, point: Fp) -> Self {
        let powers: Vec<Fp> =
            core::iter::successors(Some(Fp::ONE), |x| Some(*x * point)).take(RING).collect();
        let part = |i: usize| Part::new(pin, signers, digested, &powers, i);
        Self((0..digested.digits.len()).into_par_iter().map(part).collect())
    }
    /// Returns the message (m0, m2) of the open round.
    pub fn message(&self) -> [Fp; 2] {
        [0, 1].map(|k| self.0.iter().map(|p| p.message[k]).sum())
    }
    /// Binds the top slot bit to `x`, and opens the next round if a slot bit is left.
    pub fn bind(&mut self, x: Fp) {
        self.0.par_iter_mut().for_each(|p| p.bind(x))
    }
    /// Returns, after the last slot round, the matrix's table and the digits, by coefficient and then by digit.
    pub fn tables(self) -> [Vec<Fp>; 2] {
        let parts: Vec<_> = self.0.into_par_iter().map(Part::tables).collect();
        [0, 1].map(|side| {
            let digits = |u: usize| parts.iter().flat_map(move |p| &p[side][DIGITS * u..][..DIGITS]);
            (0..N).flat_map(digits).copied().collect()
        })
    }
}
impl<'a> Part<'a> {
    /// Builds the part of ciphertext `i`, where `powers` holds the powers of rho'.
    fn new(pin: &Pin, signers: usize, digested: &'a Digested, powers: &[Fp], i: usize) -> Self {
        let (slots, half) = (pin.slots(signers), 1 << (pin.n - 1));
        // An error digit lies among the digits of ciphertext i, but its weight may fall on another ciphertext.
        let table = |slot: usize| {
            let mut t = vec![Fp::ZERO; RING];
            let here = |e: &primes::ErrorDigit| (e.slot, e.digit / DIGITS) == (slot, i);
            for e in primes::error_digits(pin).filter(here) {
                for u in 0..N {
                    let x = Fp::ZERO - powers[DIGITS * u + e.residue].scale(e.weight);
                    t[DIGITS * u + e.digit % DIGITS] = in_place(x, e.ciphertext, e.half)
                }
            }
            on_points(&t)
        };
        let placed = || powers.iter().map(|x| in_place(*x, i, 0)).collect::<Vec<_>>();
        let (weights, errors) = rayon::join(
            || on_points(&placed()),
            || (0..slots - signers).into_par_iter().map(table).collect(),
        );
        let (tables, stride, message) = (None, half.min(slots), [Fp::ZERO; 2]);
        let mut r = Self {
            matrices: &digested.matrices,
            digits: &digested.digits[i],
            signers,
            slots,
            half,
            weights,
            errors,
            tables,
            stride,
            message,
        };
        r.message = total((0..EIGHTS).into_par_iter().map(|c| r.first_sums(c)));
        r
    }
    /// Returns `a`, `b` and the digits of slot `j` at the eight points `c`.
    #[inline(always)]
    fn slot(&self, j: usize, c: usize) -> [V; 3] {
        let [a, b] = self.matrices;
        [entry(a, j, c), entry(b, j, c), entry(self.digits, j, c)]
    }
    /// Returns the error weights of slots `j` and `j + half` at the eight points `c`, if either is an error slot.
    #[inline(always)]
    fn error(&self, j: usize, c: usize) -> Option<[Fp8; 2]> {
        let of = |j: usize| self.errors.get(j.wrapping_sub(self.signers));
        let pair = [of(j), of(j + self.half)];
        pair.iter().any(Option::is_some).then(|| pair.map(|e| e.map_or(Fp8::zero(), |t| t[c])))
    }
    /// Computes the sums m0 and m2 of the first round at the eight points `c`, straight from the transforms.
    fn first_sums(&self, c: usize) -> [Fp8; 2] {
        let (mut plain, mut out) = ([[Sum::zero(); 2]; 2], [Sum8::zero(); 2]);
        for j in 0..self.stride {
            let (low, top) = (self.slot(j, c), self.slot(j + self.half, c));
            let step = sub(top[2], low[2]);
            for h in 0..2 {
                plain[0][h].add(low[h], shift(low[2]));
                plain[1][h].add(sub(top[h], low[h]), shift(step))
            }
            if let Some([e0, e1]) = self.error(j, c) {
                out[0].add_base(low[2], &e0.shift());
                out[1].add_base(step, &e1.sub(e0).shift())
            }
            if (j + 1) % TERMS == 0 {
                plain = map(plain, |s| map(s, |s| Sum::of(s.reduce())))
            }
        }
        let weights = [self.weights[c].shift(), self.weights[c].times_x().shift()];
        for (out, plain) in out.iter_mut().zip(plain) {
            out.add_base(plain[0].reduce(), &weights[0]);
            out.add_base(plain[1].reduce(), &weights[1])
        }
        map(out, Sum8::reduce)
    }
    /// Folds the transforms at the eight points `c` on the top slot bit `x`, and writes the pairs of the first table.
    fn first_fold(&self, c: usize, x: &Shifted8, out: &mut [Pair]) {
        let (w, xw) = (self.weights[c], self.weights[c].mul(x));
        let weights = [w, w.times_x(), xw, xw.times_x()].map(Fp8::shift);
        for (j, out) in out.iter_mut().enumerate() {
            let (low, top) = (self.slot(j, c), self.slot(j + self.half, c));
            let mut matrix = Sum8::of(self.error(j, c).map_or(Fp8::zero(), |[e0, e1]| e0.fold(e1, x)));
            for h in 0..2 {
                matrix.add_base(low[h], &weights[h]);
                matrix.add_base(sub(top[h], low[h]), &weights[2 + h])
            }
            let mut digit = Sum8::of(Fp8(from_fn(|t| if t == 0 { low[2] } else { vz() })));
            digit.add_base(sub(top[2], low[2]), x);
            *out = [matrix.reduce().0, digit.reduce().0]
        }
    }
    /// Binds the top slot bit to `x` and computes the message of the next round, or zeros after the last.
    fn bind(&mut self, x: Fp) {
        let (x, half, slots, stride) = (Fp8::splat(x).shift(), self.half, self.slots, self.stride);
        let first = self.tables.is_none();
        let mut tables = self.tables.take().unwrap_or_else(|| Buf::pooled(EIGHTS * stride));
        let fold = |(c, table): (usize, &mut [Pair])| {
            if first {
                self.first_fold(c, &x, table)
            } else {
                let (low, top) = table[..slots].split_at_mut(half.min(slots));
                for (j, a) in low.iter_mut().enumerate() {
                    let b = top.get(j).map_or([Fp8::zero(); 2], |b| map(*b, Fp8));
                    *a = [Fp8(a[0]).fold(b[0], &x).0, Fp8(a[1]).fold(b[1], &x).0]
                }
            }
            if half > 1 { sums(&table[..half.min(slots)], half / 2) } else { [Fp8::zero(); 2] }
        };
        self.message = total(tables.par_chunks_mut(stride).enumerate().map(fold));
        (self.tables, self.slots, self.half) = (Some(tables), half.min(slots), half / 2)
    }
    /// Returns the matrix's table and the digits, by the index `16 u + g`.
    fn tables(self) -> [Vec<Fp>; 2] {
        let tables = self.tables.expect("the slot rounds have run");
        let side = |side: usize| {
            let eight = |t: &[Pair]| from_fn(|l| t[0][side].get(l).copied().unwrap_or(vz()));
            let mut a: Vec<V> = tables.chunks(self.stride).flat_map(|t| transpose8x8_q(eight(t))).collect();
            transposed(&mut a);
            if side == 1 {
                mirror(&mut a)
            }
            a.into_iter().map(|x| Fp(from_fn(|t| words(x)[t]))).collect()
        };
        rayon::join(|| side(0), || side(1)).into()
    }
}

#[cfg(test)]
mod tests;
