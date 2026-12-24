//! Tests the link of the whole and half forms, from the prover to the verifier, on random plane blocks.
#![cfg(not(any(feature = "gf128", feature = "gf192")))]
include!("kit/name.rs");

use flat_prove::writer;
use flat_verify::Check;
use flat_verify::Form;
use flat_verify::Res;
use flat_verify::Serial;
use flat_verify::e;
use flat_verify::e::E;
use flat_verify::fp::Fp;
use flat_verify::fq::F;
use flat_verify::link;
use flat_verify::link::BitClaim;
use flat_verify::link::Link;
use flat_verify::link::Point;
use flat_verify::link::Shape;
use flat_verify::link::bases::Prime;
use flat_verify::pins::PINS;
use flat_verify::planes;
use flat_verify::planes::Part;
use flat_verify::transcript::Reader;
use std::array::from_fn;

/// A small generator of test words.
struct Random(u64);
impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}
/// The bits of grinding in the link's rounds.
const GRIND: u32 = 3;
/// A plane block with random points and segment weights over `F` and `F'`.
struct Case {
    form: Form,
    shape: Shape,
    block: Vec<u64>,
    ring: (Point<F>, Vec<F>),
    digest: (Point<Fp>, Vec<Fp>),
}
/// Draws a random point and random segment weights over one prime.
fn side<T: Prime<D>, const D: usize>(r: &mut Random, n: usize, segments: usize) -> (Point<T>, Vec<T>) {
    let mut draw = |k: usize| (0..k).map(|_| T::of(from_fn(|_| r.word()))).collect::<Vec<_>>();
    (Point { slot: draw(n), coefficient: draw(8) }, draw(segments))
}
impl Case {
    /// Fills the plane block with random words at the words and slots in use, and zeros elsewhere.
    fn new(seed: u64, form: Form, n: usize, r: usize, slots: usize) -> Self {
        let mut g = Random(seed);
        let words = if form == Form::Whole { 1024 } else { 896 };
        let word = |i: usize| {
            if i >> n < words && i % (1 << n) < slots { g.word() } else { 0 }
        };
        let block = (0..1024 << n).map(word).collect();
        let segments = if form == Form::Whole { 12 } else { 11 };
        Self {
            form,
            shape: Shape { n, r, slots },
            block,
            ring: side(&mut g, n, segments),
            digest: side(&mut g, n, 16),
        }
    }
    fn prove(&self) -> (Vec<u64>, BitClaim) {
        let mut tr = writer::keyed(&PINS[0], &[1]);
        let (ring, digest) = (&self.ring, &self.digest);
        let c = flat_prove::link::prove(
            &mut tr,
            self.form,
            self.shape,
            GRIND,
            &self.block,
            &ring.0,
            &ring.1,
            &digest.0,
            &digest.1,
        );
        (tr.proof, c)
    }
    fn verify(&self, proof: &[u64]) -> Res<Link> {
        let (ring, digest) = (&self.ring, &self.digest);
        let mut tr = Reader::keyed(PINS[0].byte, &[1], proof);
        let l = link::rounds(&mut tr, self.shape, GRIND, &ring.0, &digest.0, &Serial)?;
        tr.finish()?;
        link::check_leaves(
            &Serial, self.form, self.shape, &l.leaves, &ring.0, &ring.1, &digest.0, &digest.1,
        )?;
        Ok(l)
    }
    /// Reads plane `plane` of coefficient `u` at slot `slot` from the plane block.
    fn bit(&self, slot: usize, plane: usize, u: usize) -> u64 {
        self.block[(16 * (plane / 4) + u / 16) << self.shape.n | slot] >> (4 * (u % 16) + plane % 4) & 1
    }
    /// Computes from the bits the weighted sum of the segments at the side's point.
    fn segments<T: Prime<D>, const D: usize>(&self, parts: &[Part], side: &(Point<T>, Vec<T>)) -> T {
        let (slots, coefficients) = (T::eq_table(&side.0.slot), T::eq_table(&side.0.coefficient));
        let mut sum = T::of([0; D]);
        for j in 0..self.shape.slots {
            for u in 0..256 {
                let mut x = vec![0; side.1.len()];
                for p in parts {
                    x[p.segment] += self.bit(j, p.plane, u) * u64::from(p.weight)
                }
                let scalar = |x: u64| T::of(from_fn(|t| if t == 0 { x } else { 0 }));
                let at = x.iter().zip(&side.1).fold(T::of([0; D]), |s, (x, w)| s + *w * scalar(*x));
                sum = sum + at * slots[j] * coefficients[u]
            }
        }
        sum
    }
    /// Tells whether the bit claim holds on the plane block, evaluated directly.
    fn bits_hold(&self, c: &BitClaim) -> bool {
        let (slots, words, bits) = (e::eq_table(&c.slot), e::eq_table(&c.word), e::eq_table(&c.bit));
        let bytes: Vec<Vec<E>> = bits
            .chunks(8)
            .map(|b| {
                (0..256).map(|v: usize| (0..8).filter(|i| v >> i & 1 == 1).map(|i| b[i]).sum()).collect()
            })
            .collect();
        let word = |w: u64| (0..8).map(|k| bytes[k][(w >> (8 * k) & 255) as usize]).sum::<E>();
        let column = |c: &[u64]| c.iter().zip(&slots).map(|(w, s)| word(*w) * *s).sum::<E>();
        let value: E = self.block.chunks(slots.len()).zip(&words).map(|(c, w)| column(c) * *w).sum();
        value == c.value
    }
}
#[test]
fn honest_runs() {
    let shapes = [(0, 4, 1), (2, 4, 3), (3, 5, 5), (6, 5, 1), (6, 5, 53), (6, 5, 64), (7, 5, 75)];
    for (k, (n, r, slots)) in shapes.into_iter().enumerate() {
        for form in [Form::Whole, Form::Half] {
            let c = Case::new(k as u64 + 1, form, n, r, slots);
            let (proof, bits) = c.prove();
            let l = c.verify(&proof).unwrap_or_else(|e| panic!("{form:?} {n} {r} {slots}: {e:?}"));
            assert_eq!((&l.bits.slot, &l.bits.word, &l.bits.bit), (&bits.slot, &bits.word, &bits.bit));
            assert_eq!(l.bits.value, bits.value);
            assert!(c.bits_hold(&l.bits));
            assert_eq!(l.ring_rows, c.segments(&planes::over_f(form), &c.ring));
            assert_eq!(l.digest_rows, c.segments(&planes::over_fp(form), &c.digest));
        }
    }
}
#[test]
fn changed_inputs_are_refused() {
    let c = Case::new(20, Form::Whole, 2, 5, 4);
    let (proof, _) = c.prove();
    assert!(c.verify(&proof).is_ok());
    let mut seen = std::collections::BTreeMap::new();
    for i in 0..proof.len() {
        let mut bad = proof.clone();
        bad[i] ^= 1 << (i % 64);
        *seen.entry(c.verify(&bad).expect_err("a flip").0).or_insert(0) += 1
    }
    assert!(seen.len() >= 6, "{seen:?}");
    assert!(c.verify(&proof[..proof.len() - 1]).is_err());
    assert!(c.verify(&[&proof[..], &[0]].concat()).is_err());
    let refused = |change: &dyn Fn(&mut Case)| {
        let mut d = Case::new(20, Form::Whole, 2, 5, 4);
        change(&mut d);
        d.verify(&proof).err().map(|e| e.0)
    };
    assert_eq!(refused(&|_| ()), None);
    for m in 0..12 {
        assert_eq!(refused(&|d| d.ring.1[m] = d.ring.1[m] + F::ONE), Some(Check::Leaves))
    }
    for g in 0..16 {
        assert_eq!(refused(&|d| d.digest.1[g] = d.digest.1[g] + Fp::ONE), Some(Check::Leaves))
    }
    assert_eq!(refused(&|d| d.ring.0.coefficient[0] = F::ONE), Some(Check::Leaves));
    assert_eq!(refused(&|d| d.digest.0.slot[1] = Fp::ONE), Some(Check::Leaves));
    assert_eq!(refused(&|d| d.form = Form::Half), Some(Check::Leaves));
    assert_eq!(refused(&|d| d.shape.slots = 2), Some(Check::Leaves));
    assert_eq!(refused(&|d| d.ring.1.truncate(11)), Some(Check::Unweighed));
    assert_eq!(refused(&|d| d.digest.1.truncate(15)), Some(Check::Unweighed));
}
/// A plane block with every bit set gives each segment its largest value.
#[test]
fn extreme_planes() {
    let mut c = Case::new(50, Form::Whole, 6, 4, 64);
    c.block.fill(u64::MAX);
    let l = c.verify(&c.prove().0).unwrap();
    assert!(c.bits_hold(&l.bits));
    assert_eq!(l.ring_rows, c.segments(&planes::over_f(c.form), &c.ring));
    assert_eq!(l.digest_rows, c.segments(&planes::over_fp(c.form), &c.digest));
}
/// A set bit in a word that no plane weights still enters the bit claim.
#[test]
fn a_lone_word_without_weight_counts() {
    for (form, block) in [(Form::Whole, 63), (Form::Half, 55)] {
        for (slot, word) in [(0, 0), (0, 15), (1, 0), (2, 0), (5, 7)] {
            let mut c = Case::new(3, form, 3, 5, 6);
            c.block.fill(0);
            c.block[(16 * block + word) << 3 | slot] = 1 << 40;
            let l = c.verify(&c.prove().0).unwrap();
            assert!(c.bits_hold(&l.bits) && l.bits.value != E::ZERO)
        }
    }
}
