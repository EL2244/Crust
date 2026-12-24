//! Each operation on real ciphertexts: the phase is opened with long integers, and the true noise meets its
//! bound.
use super::*;
use crate::dealer::into_main;
use crate::noise::{H, KEY_BOUNDS};
use crate::plaintext::{P, P4};
use crate::testing::{Rng, basis_at, phase, scaled_to};

const LEVEL: usize = 3;

struct World {
    cx: Context,
    secret: Vec<i64>,
    r: Rng,
}

impl World {
    fn new() -> Self {
        let mut r = Rng(7);
        Self { cx: Context::new(), secret: r.ternary(DEGREE, 32), r }
    }

    /// (error - a key, a) on these primes.
    fn sample(&mut self, key: &[i64], error: &[i64], on: &[usize]) -> Halves {
        let (mut b, key, mut t) = (self.cx.slots(error, on), self.cx.slots(key, on), vec![0; DEGREE]);
        let a = Vec::from_iter((0..b.len()).map(|j| self.r.below(PRIMES[on[j / DEGREE]]) as u32));
        for (((b, a), key), &i) in b.chunks_mut(DEGREE).zip(a.chunks(DEGREE)).zip(key.chunks(DEGREE)).zip(on)
        {
            self.cx.kernels[i].mul(&mut t, a, key);
            self.cx.kernels[i].sub(b, &t);
        }
        [b, a].map(|half| Limbs::from_words(&half))
    }

    /// A key of one digit with two special primes, so that the term of its error shows above the rounding.
    fn key(&mut self, map: Option<Automorphism>, opening: Option<&[i64]>, error: &[i64]) -> SwitchingKey {
        let under = opening.unwrap_or(&self.secret).to_vec();
        let mut row = self.sample(&under, error, &places(LEVEL, 2));
        for (i, c0) in row[0].iter_mut().take(LEVEL).enumerate() {
            let (kernel, s, mut source) =
                (&self.cx.kernels[i], self.cx.slots(&self.secret, &[i]), vec![0; DEGREE]);
            match &map {
                Some(map) => map.apply_to(&s, &mut source, 0),
                None if opening.is_some() => source.copy_from_slice(&s),
                None => kernel.mul(&mut source, &s, &s),
            }
            kernel.smul(&mut source, product(PRIMES[LEVELS..LEVELS + 2].iter().copied(), PRIMES[i]));
            kernel.add(c0, &source);
        }
        let (to_opening, error, map) = (opening.is_some(), KEY_BOUNDS.row, map.map(Box::new));
        let mut key =
            SwitchingKey { to_opening, map, level: LEVEL, special: 2, starts: &[0], error, rows: vec![] };
        self.cx.put_row(&mut key, 0, row);
        key
    }

    /// A ciphertext whose bound is its exact value, so that only the terms of the next step are left.
    fn exact(&mut self, e: u32) -> Ciphertext {
        let (error, key) = (self.r.error(DEGREE), self.secret.clone());
        let c = self.sample(&key, &error, &places(LEVEL, 0));
        let mut ct = Ciphertext { c, level: LEVEL, factor: 1, e, bound: None };
        let (a, error) = self.cx.embedding.embed(&phase(&self.cx, &key, &ct));
        let mut bound = NoiseBound::opaque(error);
        bound.a.copy_from_slice(&a);
        ct.bound = Some(Arc::new(bound.seal()));
        ct
    }

    /// The largest ratio of the true rest v - a - b sk to its bound. Above 1 the certificate is broken.
    fn ratio(&self, under: &[i64], ct: &Ciphertext) -> f64 {
        let (embedding, x) = (&self.cx.embedding, ct.bound.as_ref().unwrap().fold());
        let (v, s) = (embedding.embed(&phase(&self.cx, under, ct)).0, embedding.embed_int(&self.secret).0);
        let at =
            |j: usize| v[j].sub(x.a[j]).sub(x.b[j].mul(s[j])).abs() / (x.g[j] * KEY_BOUNDS.smax + x.e[j]);
        (0..H).map(at).fold(0.0, f64::max)
    }
}

/// The true rest over the bound for each kind of switch, with an error of this norm that leans toward one
/// embedding.
fn switches(norm: f64) -> Vec<f64> {
    let toward = Vec::from_iter(basis_at(4_321).iter().map(|b| b.re));
    let (mut w, error) = (World::new(), scaled_to(&toward, norm - 0.3 * (DEGREE as f64).sqrt()));
    let opening = into_main(&w.r.ternary(PART, 4));
    let map = w.key(Some(Automorphism::new([5, 0, 0, 0])), None, &error);
    let (square, down) = (w.key(None, None, &error), w.key(None, Some(&opening), &error));
    let (a, b, cx) = (w.exact(FULL), w.exact(FULL), &w.cx);
    let under_main = [
        cx.apply(&a, &map),
        cx.apply_all(&a, &[&map]).remove(0),
        cx.mul(&a, &b, &square, 0),
        cx.mul(&a, &b, &square, 1),
    ];
    let switched = cx.apply(&a, &down);
    assert!(cx.rescale(switched.clone(), 1).bound.is_none(), "only a read-out may follow the switch");
    under_main.iter().map(|ct| w.ratio(&w.secret, ct)).chain([w.ratio(&opening, &switched)]).collect()
}

#[test]
fn the_term_of_a_key_is_bounded_and_nearly_met() {
    let (inside, outside) = (switches(KEY_BOUNDS.row), switches(4.0 * KEY_BOUNDS.row));
    assert!(inside.iter().all(|&q| q > 0.3 && q <= 1.0), "{inside:?}");
    assert!(outside.iter().all(|&q| q > 1.0), "control: {outside:?}");
}

#[test]
fn linear_steps_keep_their_bounds() {
    let mut w = World::new();
    let (a, b, one) = (w.exact(FULL), w.exact(FULL), w.exact(1));
    let (cx, x) = (&w.cx, Vec::from_iter((0..DEGREE as i64).map(|i| i * 7_919 % 23 - 11)));
    let (plain, mut added, mut raised) = (cx.plain(&x, LEVEL), one.clone(), one.clone());
    cx.add_plain(&mut added, &plain);
    cx.raise(&mut raised);
    let sum = cx.lincomb(&[&a, &b], &[3, P4 - 5_000], 7_000_001, 2, 9);
    let all = [cx.ptmul(&a, &plain), cx.add(&a, &b, true), cx.rescale(a.clone(), 1), cx.widen(one.clone())];
    for ct in all.iter().chain([&sum, &added, &raised]) {
        assert!(w.ratio(&w.secret, ct) <= 1.0);
    }
    for mut changed in [added, raised] {
        changed.bound = one.bound.clone();
        assert!(w.ratio(&w.secret, &changed) > 1.0, "control: the bound before the step fails");
    }
}

#[test]
fn leaf_products_equal_products_of_stored_leaves() {
    let mut w = World::new();
    let error = w.r.error(DEGREE);
    let (key, a, b, g) = (w.key(None, None, &error), w.exact(1), w.exact(1), [(); 7].map(|()| w.exact(1)));
    let jobs = |level: usize| Vec::from_iter((0..8).map(|j| (vec![3 + j, 700 - j], 11 * j, level, 5)));
    let (cx, groups) = (&w.cx, [jobs(2), jobs(LEVEL)]);
    for (jobs, sum) in groups.iter().zip(cx.leaf_products(&[&a, &b], &g.each_ref(), &groups)) {
        let leaves = Vec::from_iter(jobs.iter().map(|job| cx.lincomb_mod(&[&a, &b], job.clone(), 1)));
        let (fused, terms) = (cx.relinearize(sum, &key, 1), Vec::from_iter(leaves.iter().zip(&g)));
        assert!(fused.c == cx.mul_sum(&terms, Some(&leaves[7]), jobs[0].2, 5, &key, 1).c);
        assert!(fused.c != cx.mul_sum(&terms[1..], Some(&leaves[7]), jobs[0].2, 5, &key, 1).c, "control");
        assert!(w.ratio(&w.secret, &fused) <= 1.0);
    }
}

#[test]
fn the_primes_split_in_the_ring() {
    let prime = |p: u64| (2..).take_while(|d| d * d <= p).all(|d| !p.is_multiple_of(d));
    assert!(PRIMES.iter().all(|&p| prime(p) && p % (512 * 385) == 1 && p < 1 << 30) && !prime(P * P));
    assert_eq!(PRIMES[..6], crate::opening::PRIMES);
}
