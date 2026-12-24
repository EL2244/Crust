//! Key switching and modulus switching.
//!
//! A key switch cuts a polynomial d into digits, each the centred residue of d modulo a few primes. It
//! extends each digit to all primes of the level and to some special primes, sums the products of the digits
//! with the rows of the key, and divides by the special primes. A modulus switch divides by primes at the top
//! of the chain. One division serves both: it subtracts the centred residue modulo the primes that go, and
//! multiplies by their inverse.
//!
//! The work runs prime by prime, so that a digit is extended, transformed and multiplied while a cache holds
//! it.
use super::*;
use crate::kernel::{Keyed, Term, centred, vectorized};
use crate::memory::{Buffer, with_scratch};
use crate::noise::{ETA, KEY_BOUNDS, Single};

/// Powers of two, written as exact constants rather than by powi, whose precision std leaves open.
const TWO_TO_MINUS_23: f64 = 1.0 / (1u64 << 23) as f64;
const TWO_TO_MINUS_25: f64 = 1.0 / (1u64 << 25) as f64;

/// The bits by which the primes that go should pass a digit, where the key has enough special primes.
const MARGIN: f64 = 16.0;
/// The most digits of a key.
const DIGITS: usize = 7;

/// The digits of c1 on the primes of a level and some special primes, to serve several maps, with a bound on
/// their product with the errors of a key's rows.
pub struct Digits {
    limbs: Vec<Limbs>,
    pub bound: Option<Vec<f64>>,
}

/// What enters a division: the bound on v over the special primes, the bound on the term of the key's errors,
/// and whether the key is now the opening key.
pub struct Before {
    pub v: NoiseBound,
    pub key: Option<Vec<f64>>,
    pub sub: bool,
}

/// front(i, kept, d) writes limb i of the polynomial d to switch, and of the terms to keep if it is given
/// room.
type Front<'a> = &'a (dyn Fn(usize, Option<[&mut [u32]; 2]>, &mut [u32]) + Sync);

/// The centred residues as fractions of their modulus, with an allowance on their embeddings.
type Fractions = (Buffer<f32>, f64);

/// log2 to 40 bits after the point by repeated squaring, which is the same on each platform.
fn log2(p: u64) -> f64 {
    let (mut x, mut bits) = ((p as u128) << (62 - p.ilog2()), p.ilog2() as u64);
    for _ in 0..40 {
        x = (x * x) >> 62;
        let carry = x >> 63;
        bits = 2 * bits + carry as u64;
        x >>= carry;
    }
    bits as f64 / (1u64 << 40) as f64
}

/// The product of the primes at these places, modulo prime i.
fn product_at(places: impl IntoIterator<Item = usize>, i: usize) -> u64 {
    product(places.into_iter().map(|j| PRIMES[j]), PRIMES[i])
}

/// Centres an element that is given modulo the primes p_i of a list, with product P.
///
/// The words y_i are its residues over P/p_i, so the sum of y_i P/p_i is the element plus a multiple of P.
/// Let v be the sum of y_i/p_i in double precision, rounded. The first v of the y_i each lose p_i, which
/// takes v P from the sum and leaves the centred value, or at a near tie its neighbour. The fractions are the
/// sum less v in single precision. Their allowance counts one for each near tie, and the error of the sum.
fn centre(from: &[usize], y: Vec<&mut [u32]>, wanted: bool) -> Option<Fractions> {
    const BLOCK: usize = 512;
    /// Adding 2^52 rounds a small number to an integer, which then stands in the low bits.
    const ROUND: f64 = (1u64 << 52) as f64;
    // Each term is within 2^-23 of y_i/p_i < 1, and the i-th running sum, below i, is rounded within i 2^-24.
    let k = from.len() as f64;
    let error = k * TWO_TO_MINUS_23 + k * (k + 1.0) * TWO_TO_MINUS_25;
    assert!(error < 2e-5);
    let primes = Vec::from_iter(from.iter().map(|&i| (PRIMES[i] as u32, 1.0 / PRIMES[i] as f64)));
    let block = |(mut y, f): (Vec<&mut [u32]>, Option<&mut [f32]>)| {
        vectorized(
            #[inline(always)]
            || {
                let (mut sums, mut ties) = ([0f64; BLOCK], 0u32);
                for (y, &(_, w)) in y.iter().zip(&primes) {
                    for (sum, &y) in sums.iter_mut().zip(&**y) {
                        *sum = (y as i32 as f64).mul_add(w, *sum);
                    }
                }
                if let Some(f) = f {
                    f.fill(0.0);
                    for (y, &(_, w)) in y.iter().zip(&primes) {
                        for (f, &y) in f.iter_mut().zip(&**y) {
                            *f = (y as i32 as f32).mul_add(w as f32, *f);
                        }
                    }
                    // Near a tie, the fraction follows the sum in double precision.
                    for (f, &sum) in f.iter_mut().zip(&sums) {
                        let (single, double) = (*f - f.round_ties_even(), sum - sum.round_ties_even());
                        let near = single.abs() > 0.5 - 2e-5;
                        *f = if near { double as f32 } else { single };
                        ties = ties.wrapping_add((near & (double.abs() > 0.5 - ETA)) as u32);
                    }
                }
                for (i, (y, &(p, _))) in y.iter_mut().zip(&primes).enumerate() {
                    for (y, &sum) in y.iter_mut().zip(&sums) {
                        let v = (sum + ROUND).to_bits() as u32;
                        *y = y.wrapping_sub(if (i as u32) < v { p } else { 0 });
                    }
                }
                ties as usize
            },
        )
    };
    let mut fractions = wanted.then(Buffer::new);
    let mut pieces = fractions.iter_mut().flat_map(|f| f.chunks_mut(BLOCK));
    let blocks = Vec::from_iter(columns(y, BLOCK).into_iter().map(|y| (y, pieces.next())));
    let ties: usize = blocks.into_par_iter().with_min_len(16).map(block).sum();
    Some((fractions?, ties as f64 + error * (DEGREE as f64 / 2.0).sqrt() * (DEGREE as f64).sqrt()))
}

/// The factor on the bound of a sum over this many digits, and the largest embedding of a vector of
/// fractions.
fn digit_factors(digits: usize, error: f64) -> (f64, f64) {
    let k = KEY_BOUNDS.one * error * (digits as f64).sqrt() * (1.0 + ETA);
    (k, (DEGREE as f64 / 2.0).sqrt() * (DEGREE as f64).sqrt() * (0.5 + ETA))
}

impl Context {
    /// The fewest special primes whose product with the dropped primes passes the largest digit by the
    /// margin, or all of the key's special primes if they do not reach it.
    pub fn special_for(&self, level: usize, key: &SwitchingKey, drop: usize) -> usize {
        let bits = |places: &[usize]| places.iter().map(|&i| log2(PRIMES[i])).sum::<f64>();
        let digit = key.digits(level).iter().map(|digit| bits(digit)).fold(0.0, f64::max);
        let (mut have, mut special) = (bits(&places(level, 0)[level - drop..]), 0);
        while special < key.special && have < digit + MARGIN {
            (have, special) = (have + log2(PRIMES[LEVELS + special]), special + 1);
        }
        special
    }

    /// Stores row g of a key, and drops the rows after it.
    pub fn put_row(&self, key: &mut SwitchingKey, g: usize, mut row: Halves) {
        pairs(&mut row).into_par_iter().zip(places(key.level, key.special)).for_each(|(halves, i)| {
            halves.into_iter().flatten().for_each(|x| *x = centred(*x as u64, PRIMES[i]));
        });
        key.rows.truncate(g);
        key.rows.push(row);
    }

    fn extensions(&self, from: &[usize]) -> Arc<Vec<Extension>> {
        let primes = || Vec::from_iter(from.iter().map(|&i| PRIMES[i]));
        self.extensions.get(from.to_vec(), || PRIMES.iter().map(|&q| Extension::new(&primes(), q)).collect())
    }

    /// From k times the slots modulo prime i of a list to the word y_i that centre takes.
    fn to_words(&self, limb: &mut [u32], from: &[usize], i: usize, k: u64) {
        let (kernel, others) = (&self.kernels[i], product_at(from.iter().copied().filter(|&j| j != i), i));
        kernel.intt(limb, mulm(k, invm(mulm(others, kernel.r(), PRIMES[i]), PRIMES[i]), PRIMES[i]));
    }

    /// The inverse of the key's special primes that a switch leaves unused, modulo prime i. The rows carry
    /// all of them.
    fn unused(key: &SwitchingKey, special: usize, i: usize) -> u64 {
        invm(product_at(LEVELS + special..LEVELS + key.special, i), PRIMES[i])
    }

    /// The digits of the polynomial that front writes, as centred words. If divisor gives the size of the
    /// modulus by which their product with the key will be divided, a function comes along that bounds the
    /// errors of that product.
    fn cut(
        &self,
        (level, special): (usize, usize),
        key: &SwitchingKey,
        divisor: Option<f64>,
        front: Front,
    ) -> (Limbs, impl FnOnce() -> Option<Vec<f64>> + Send) {
        let (digits, mut y) = (key.digits(level), Limbs::new(level));
        let (k, worst) = digit_factors(digits.len(), key.error);
        // A digit whose worst case would not show after the division takes that worst case.
        let large = |digit: &Vec<usize>| divisor.is_some_and(|m| size(digit) * worst * k / m > noise::SKIP);
        let mut limbs = y.iter_mut();
        let all = Vec::from_iter(digits.iter().map(|d| (d, Vec::from_iter(limbs.by_ref().take(d.len())))));
        let digit = |(digit, mut y): (&Vec<usize>, Vec<&mut [u32]>)| {
            y.par_iter_mut().zip(digit).for_each(|(y, &i)| {
                front(i, None, y);
                self.to_words(y, digit, i, Self::unused(key, special, i));
            });
            centre(digit, y, large(digit))
        };
        let fractions: Vec<_> = all.into_par_iter().map(digit).collect();
        drop(limbs);
        (y, move || divisor.map(|_| self.digit_bound(&digits, fractions, k, worst)))
    }

    /// A bound on the sum of D_g(j) E_g(j) over the digits D_g and the errors E_g of the rows, at each
    /// embedding j.
    fn digit_bound(
        &self,
        digits: &[Vec<usize>],
        fractions: Vec<Option<Fractions>>,
        k: f64,
        worst: f64,
    ) -> Vec<f64> {
        let small = digits.iter().zip(&fractions).filter(|(_, f)| f.is_none());
        let base: f64 = small
            .map(|(digit, _)| {
                let term = size(digit) * worst;
                term * term
            })
            .sum();
        let large = Vec::from_iter(digits.iter().zip(fractions).filter_map(|(digit, f)| Some((digit, f?))));
        let embed = |(digit, (f, allowance)): (&Vec<usize>, Fractions)| {
            let e = self.embedding.embed_fractions(&f);
            (e.err + allowance + noise::EPS_FRAC, size(digit) * size(digit) * (1.0 + 1e-6), e)
        };
        let large: Vec<_> = large.into_par_iter().map(embed).collect();
        noise::digit_sizes(base, &large, k)
    }

    /// Both halves of the limbs that go, from slots to centred words, with their fractions if these are
    /// wanted.
    fn centre_top(
        &self,
        top: &mut Halves,
        from: &[usize],
        k: &[u64],
        wanted: bool,
    ) -> [Option<Fractions>; 2] {
        let half = |half: &mut Limbs| {
            let limbs = half.slices_mut().into_par_iter().zip(from).zip(k);
            limbs.for_each(|((limb, &i), &k)| self.to_words(limb, from, i, k));
            centre(from, half.slices_mut(), wanted)
        };
        let [c0, c1] = top;
        join(|| half(c0), || half(c1)).into()
    }

    /// The bound after a division by the primes from, of which the first drop belong to the chain.
    fn bound_after(
        &self,
        before: Before,
        from: &[usize],
        drop: usize,
        e: u32,
        top: [Option<Fractions>; 2],
    ) -> NoiseBound {
        let m = size(from);
        let key = before.key.map(|d| Vec::from_iter(d.iter().map(|x| x / m * (1.0 + ETA))));
        let embed = |top: Option<Fractions>| -> (Single, f64) {
            let (f, allowance) = top.expect("the fractions were asked for");
            (self.embedding.embed_fractions(&f), allowance)
        };
        let [c0, c1] = top;
        let tau = join(|| embed(c0), || embed(c1)).into();
        let mut v = before.v;
        if drop > 0 {
            v.fold_in_place();
        }
        v.moddown(size(&from[..drop]), e, &tau, key.as_deref(), before.sub)
    }

    /// Limb i of a quotient: keep times the present limbs, plus the products with a key, less the centred
    /// words of top, all over the product of the primes from.
    fn divide(
        &self,
        i: usize,
        out: [&mut [u32]; 2],
        keep: [Option<u64>; 2],
        keyed: &[Keyed],
        (from, top): (&[usize], &Halves),
        [t0, t1]: [&mut [u32]; 2],
    ) {
        let (kernel, p, extension) = (&self.kernels[i], PRIMES[i], &self.extensions(from)[i]);
        let over = invm(product_at(from.iter().copied(), i), p);
        kernel.extend(t0, extension, &top[0].slices(), false);
        kernel.extend(t1, extension, &top[1].slices(), false);
        let keep = keep.map(|k| k.map(|k| mulm(k, over, p)));
        kernel.accumulate(out, keep, keyed, over, [t0, t1].map(|t| Some((Term::Extended(t), p - over))));
    }

    /// Divides by the special primes and the top drop primes of the chain. The factor on the message gains
    /// the inverse of the dropped primes.
    pub fn step_down(
        &self,
        mut a: Ciphertext,
        special: usize,
        drop: usize,
        before: Option<Before>,
    ) -> Ciphertext {
        let (from, before) =
            (places(a.level, special).split_off(a.level - drop), before.filter(|b| !b.v.sub));
        let mut top = a.c.each_mut().map(|half| half.split_off(a.level - drop));
        let fractions = self.centre_top(&mut top, &from, &vec![1; from.len()], before.is_some());
        let limb = |(i, out)| {
            with_scratch(|[t0, t1]| self.divide(i, out, [Some(1); 2], &[], (&from, &top), [t0, t1]))
        };
        let (bound, ()) = join(
            || before.map(|before| Arc::new(self.bound_after(before, &from, drop, a.e, fractions))),
            || pairs(&mut a.c).into_par_iter().enumerate().for_each(limb),
        );
        let factor = mul_full(a.factor, inverse_full(dropped(a.level, drop)));
        Ciphertext { c: a.c, level: a.level - drop, factor, e: a.e, bound }
    }

    pub fn rescale(&self, mut a: Ciphertext, drop: usize) -> Ciphertext {
        let before = a.bound.take().map(|v| Before { v: Arc::unwrap_or_clone(v), key: None, sub: false });
        self.step_down(a, 0, drop, before)
    }

    /// A key switch at a level, which then drops primes of the chain. v bounds what is switched. kept says
    /// which halves have terms to keep.
    fn switch(
        &self,
        (level, factor, e): (usize, Factor, u32),
        key: &SwitchingKey,
        drop: usize,
        v: Option<NoiseBound>,
        kept: [bool; 2],
        front: Front,
    ) -> Ciphertext {
        let special = self.special_for(level, key, drop);
        let (all, low, digits) = (places(level, special), level - drop, key.digits(level));
        assert!(digits.len() <= DIGITS, "a key has at most {DIGITS} digits, which the scratch rows hold");
        let from = &all[low..];
        let (y, term) = self.cut((level, special), key, v.as_ref().map(|_| size(from)), front);
        let (y, extensions) = (y.slices(), Vec::from_iter(digits.iter().map(|digit| self.extensions(digit))));
        // Limb j of the sum, or with the top limbs at hand, of the quotient.
        let limb = |j: usize, [o0, o1]: [&mut [u32]; 2], top: Option<&Halves>| {
            with_scratch(|[t0, t1, room @ ..]: [&mut [u32]; DIGITS + 2]| {
                let (i, kernel, mut keyed) = (all[j], &self.kernels[all[j]], vec![]);
                for (((digit, extension), row), slots) in
                    digits.iter().zip(&extensions).zip(&key.rows).zip(room)
                {
                    if digit.contains(&i) {
                        front(i, Some([&mut *o0, &mut *o1]), slots);
                        if special < key.special {
                            kernel.smul(slots, Self::unused(key, special, i));
                        }
                    } else {
                        kernel.extend(slots, &extension[i], &y[digit[0]..][..digit.len()], false);
                    }
                    let term = if digit.contains(&i) { Term::Slots(slots) } else { Term::Extended(slots) };
                    let at = if j < level { j } else { key.level + j - level };
                    keyed.push((term, [&row[0][at], &row[1][at]]));
                }
                let keep =
                    kept.map(|kept| (kept && j < level).then(|| product_at(LEVELS..LEVELS + special, i)));
                match top {
                    Some(top) => self.divide(i, [o0, o1], keep, &keyed, (from, top), [t0, t1]),
                    None => kernel.accumulate([o0, o1], keep, &keyed, 1, [None; 2]),
                }
            })
        };
        let (mut c, mut top) = (halves(low), halves(from.len()));
        let (term, ()) = join(term, || {
            pairs(&mut top).into_par_iter().enumerate().for_each(|(j, out)| limb(low + j, out, None));
        });
        let before = v.filter(|v| !v.sub).map(|v| Before { v, key: term, sub: key.to_opening });
        let fractions = self.centre_top(&mut top, from, &vec![1; from.len()], before.is_some());
        let (bound, ()) = join(
            || before.map(|before| Arc::new(self.bound_after(before, from, drop, e, fractions))),
            || pairs(&mut c).into_par_iter().enumerate().for_each(|(j, out)| limb(j, out, Some(&top))),
        );
        Ciphertext { c, level: low, factor: mul_full(factor, inverse_full(dropped(level, drop))), e, bound }
    }

    /// The sum of up to eight products a_j b_j, plus rest, at a level. All terms carry the given factor.
    pub fn mul_sum(
        &self,
        terms: &[(&Ciphertext, &Ciphertext)],
        rest: Option<&Ciphertext>,
        level: usize,
        factor: Factor,
        key: &SwitchingKey,
        drop: usize,
    ) -> Ciphertext {
        let (e, all) = (terms[0].0.e, Vec::from_iter(terms.iter().flat_map(|t| [t.0, t.1]).chain(rest)));
        assert!(all.iter().all(|x| x.e == e && x.level >= level));
        let v = bounds(&all).map(|b| {
            let pairs = Vec::from_iter(b.as_chunks().0.iter().map(|&[x, y]| (x, y)));
            NoiseBound::mul_sum(&pairs, rest.map(|_| b[b.len() - 1]))
        });
        self.switch((level, factor, e), key, drop, v, [true; 2], &|i, mut kept, d| {
            // A product of two phases over pi^e lacks one factor pi^e.
            for (part, (d, pi)) in d.chunks_mut(PART).zip(self.pi(e, i)).enumerate() {
                let (x, y) = (
                    parts_of(terms.iter().map(|t| t.0), i, part),
                    parts_of(terms.iter().map(|t| t.1), i, part),
                );
                let mut kept =
                    kept.as_mut().map(|kept| kept.each_mut().map(|half| &mut half[part * PART..][..PART]));
                let rest = rest.map(|r| r.c.each_ref().map(|half| &half[i][part * PART..][..PART]));
                // The kernel sums four products at a time.
                let (kernel, few) = (&self.kernels[i], terms.len().min(4));
                let first = kept.as_mut().map(|kept| kept.each_mut().map(|half| &mut **half));
                kernel.tensor(first, d, [&x[0][..few], &x[1][..few]], [&y[0][..few], &y[1][..few]], rest, pi);
                if few < terms.len() {
                    let [mut t0, mut t1, mut t2] = [(); 3].map(|()| vec![0; PART]);
                    let (x, y) = ([&x[0][few..], &x[1][few..]], [&y[0][few..], &y[1][few..]]);
                    kernel.tensor(Some([&mut t0, &mut t1]), &mut t2, x, y, None, pi);
                    kernel.add(d, &t2);
                    kept.into_iter().flatten().zip([t0, t1]).for_each(|(out, more)| kernel.add(out, &more));
                }
            }
        })
    }

    pub fn mul(&self, a: &Ciphertext, b: &Ciphertext, key: &SwitchingKey, drop: usize) -> Ciphertext {
        self.mul_sum(&[(a, b)], None, a.level.min(b.level), mul_full(a.factor, b.factor), key, drop)
    }

    /// The key switch of a sum of products.
    pub fn relinearize(&self, a: Product, key: &SwitchingKey, drop: usize) -> Ciphertext {
        self.switch((a.level, a.factor, a.e), key, drop, a.bound, [true; 2], &|i, kept, d| {
            d.copy_from_slice(&a.c[2][i]);
            kept.into_iter().flatten().zip(&a.c).for_each(|(out, half)| out.copy_from_slice(&half[i]));
        })
    }

    /// The image under the key's map, or for the key to the opening key the same phase under that key.
    pub fn apply(&self, a: &Ciphertext, key: &SwitchingKey) -> Ciphertext {
        let v = match &key.map {
            Some(map) => rotated(a, map),
            None => a.bound.as_deref().cloned(),
        };
        self.switch((a.level, a.factor, a.e), key, 0, v, [true, false], &|i, kept, d| {
            for (out, half) in [(Some(d), &a.c[1]), (kept.map(|[c0, _]| c0), &a.c[0])] {
                match (out, &key.map) {
                    (Some(out), Some(map)) => self.kernels[i].permute(out, &half[i], map.map()),
                    (Some(out), None) => out.copy_from_slice(&half[i]),
                    (None, _) => {}
                }
            }
        })
    }

    /// The digits of c1, to serve several maps whose keys have one shape.
    pub fn hoist(&self, a: &Ciphertext, special: usize, key: &SwitchingKey) -> Digits {
        let (all, digits) = (places(a.level, special), key.digits(a.level));
        let divisor = a.bound.as_ref().map(|_| size(&places(0, special)));
        let front: Front = &|i, _, d| d.copy_from_slice(&a.c[1][i]);
        let (y, bound) = self.cut((a.level, special), key, divisor, front);
        let (y, mut limbs) = (y.slices(), Vec::from_iter(digits.iter().map(|_| Limbs::new(all.len()))));
        let extend = |(outs, &i): (Vec<&mut [u32]>, &usize)| {
            for (out, digit) in outs.into_iter().zip(&digits) {
                if digit.contains(&i) {
                    out.copy_from_slice(&a.c[1][i]);
                    self.kernels[i].smul(out, Self::unused(key, special, i));
                } else {
                    self.kernels[i].extend(
                        out,
                        &self.extensions(digit)[i],
                        &y[digit[0]..][..digit.len()],
                        true,
                    );
                }
            }
        };
        let (bound, ()) = join(bound, || by_prime(&mut limbs).into_par_iter().zip(&all).for_each(extend));
        Digits { limbs, bound }
    }

    /// The image of a under the key's map from hoisted digits, times the special primes, before the division.
    pub fn moved(&self, a: &Ciphertext, special: usize, digits: &Digits, key: &SwitchingKey) -> Halves {
        let (all, map) = (places(a.level, special), key.auto().map());
        let mut sum = halves(all.len());
        pairs(&mut sum).into_par_iter().zip(all).enumerate().for_each(|(j, ([o0, o1], i))| {
            with_scratch(|room: [&mut [u32]; DIGITS]| {
                let (kernel, at) = (&self.kernels[i], if j < a.level { j } else { key.level + j - a.level });
                let mut keyed = vec![];
                for ((digit, row), slots) in digits.limbs.iter().zip(&key.rows).zip(room) {
                    kernel.permute(slots, &digit[j], map);
                    keyed.push((Term::Slots(slots), [&row[0][at], &row[1][at]]));
                }
                let keep = (j < a.level).then(|| {
                    kernel.permute(o0, &a.c[0][j], map);
                    product_at(LEVELS..LEVELS + special, i)
                });
                kernel.accumulate([o0, o1], [keep, None], &keyed, 1, [None; 2]);
            })
        });
        sum
    }

    /// a times the special primes, on the primes of its level and these special primes.
    pub fn extend(&self, a: &Ciphertext, special: usize) -> Halves {
        let mut out = self.truncate(a, a.level).c;
        pairs(&mut out).into_par_iter().enumerate().for_each(|(i, halves)| {
            halves.into_iter().for_each(|x| self.kernels[i].smul(x, product_at(LEVELS..LEVELS + special, i)));
        });
        out.iter_mut().for_each(|half| half.append(Limbs::zeros(special)));
        out
    }

    /// The images under several maps, which share one cut into digits.
    pub fn apply_all(&self, a: &Ciphertext, keys: &[&SwitchingKey]) -> Vec<Ciphertext> {
        let shape = |key: &SwitchingKey| (key.special, key.digits(a.level));
        assert!(keys.iter().all(|key| shape(key) == shape(keys[0])));
        let special = self.special_for(a.level, keys[0], 0);
        let digits = self.hoist(a, special, keys[0]);
        let image = |key: &&SwitchingKey| {
            let term = digits.bound.as_ref().map(|bound| key.auto().permuted(bound));
            let before = rotated(a, key.auto()).map(|v| Before { v, key: term, sub: false });
            let c = self.moved(a, special, &digits, key);
            let image = Ciphertext { c, level: a.level, factor: a.factor, e: a.e, bound: None };
            self.step_down(image, special, 0, before)
        };
        keys.par_iter().map(image).collect()
    }

    /// A row for a key of this level: a times the special primes, over the primes from that level up.
    pub fn key_row(&self, a: &Ciphertext, level: usize, special: usize) -> Halves {
        let (from, to) = (Vec::from_iter(level..a.level), places(level, special));
        let times = |i: usize| product_at(LEVELS..LEVELS + special, i);
        let mut out = self.truncate(a, a.level).c;
        let mut top = out.each_mut().map(|half| half.split_off(level));
        self.centre_top(&mut top, &from, &Vec::from_iter(from.iter().map(|&i| times(i))), false);
        out.iter_mut().for_each(|half| half.append(Limbs::new(special)));
        pairs(&mut out).into_par_iter().zip(to).for_each(|(out, i)| {
            // The product vanishes modulo the special primes.
            let keep = [(i < level).then(|| times(i)); 2];
            with_scratch(|[t0, t1]| self.divide(i, out, keep, &[], (&from, &top), [t0, t1]))
        });
        out
    }
}

#[cfg(test)]
mod tests;
