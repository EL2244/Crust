//! Tests of the tree of powers and the twist in step 12 of moraine-flat-registered.md, section 3.
use super::*;
use crate::Check;
use crate::Serial;
use crate::e::mle;
use alloc::vec;
use core::array::from_fn;

/// A fixed generator of test values.
struct Draw(u64);
impl Draw {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        self.0 ^ self.0 >> 29
    }
    fn e(&mut self) -> E {
        E(from_fn(|_| self.word()))
    }
    fn es(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| self.e()).collect()
    }
    fn f(&mut self) -> F {
        F::from_draw(&from_fn(|_| self.word()))
    }
    fn fp(&mut self) -> Fp {
        Fp::from_words(&from_fn(|_| self.word() >> 23))
    }
}
/// A tree of powers with `top` 72 and one slot.
fn tree(n: usize, r: usize) -> Tree {
    Tree { n, r, top: 72, slots: 1 }
}
#[test]
fn each_bit_has_one_base_and_power() {
    let mut count = vec![0; 512];
    for g in 0..BASES {
        for a in 0..64 {
            if let Some(k) = bit(g, a) {
                count[k] += 1
            }
        }
    }
    assert!(count[..412].iter().all(|c| *c == 1));
    assert!(count[412..].iter().all(|c| *c == 0));
}
#[test]
fn the_twist_weight_is_the_table_s_extension() {
    let (t, mut d) = (tree(6, 4), Draw(11));
    let (e, hx) = (t.log_places(), t.log_nodes());
    let (point, place, at, lt) = (d.es(hx + 16), d.es(e + 1), d.es(LOG_BASES), d.e());
    let p = Points::new(t, &point);
    let root = |x: &[E], a: usize| x.iter().map(|v| v.frob(E::BITS - a)).collect::<Vec<E>>();
    let table = |plain_last: bool| {
        let mut table = vec![E::ZERO; 32 << (e + 1)];
        for a in 0..POWERS {
            let la = lt.pow(a as u64);
            let (kf, vf) = (eq_table(&root(&p.entry_bits, a)), eq_table(&root(&p.entries, a)));
            let (kr, vr) = (eq_table(&root(&p.record_bits, a)), eq_table(&root(&p.records, a)));
            let last = if plain_last { p.last } else { p.last.frob(E::BITS - a) };
            for g in 0..BASES {
                let Some(k) = bit(g, a) else { continue };
                for x in 0..1 << e {
                    table[x + (g << (e + 1))] += la * kf[k] * vf[x]
                }
                for x in 0..1 << hx {
                    table[(1 << e) + x + (g << (e + 1))] += la * last * kr[k] * vr[x]
                }
            }
        }
        mle(&table, &[&place[..], &at].concat())
    };
    let closed = twist_weight(t, &point, &place, &at, lt);
    assert_eq!(closed, table(false));
    assert_ne!(closed, table(true));
}
#[test]
fn the_leaf_table_is_the_table_s_extension() {
    let mut d = Draw(12);
    let (eta, point): ([E; ROW_WORDS], Vec<E>) = (from_fn(|_| d.e()), d.es(LOG_LEAVES));
    let table = |width: fn(usize) -> usize| {
        let mut hp = vec![E::ONE; 1 << LOG_LEAVES];
        for g in 0..BASES {
            let b = base(g);
            for u in 0..b.degree {
                let (s, twice) = generator(g, u);
                let z = if twice { eta[s].sq() } else { eta[s] };
                for a in 0..width(b.width) {
                    hp[256 * g + b.width * u + a] = z.frob(a)
                }
            }
        }
        hp
    };
    let closed = leaf_table(&eta, &point);
    let mut hp = table(|w| w);
    assert_eq!(closed, mle(&hp, &point));
    assert_ne!(closed, mle(&table(|w| w.min(23)), &point));
    hp[256 * 2 + 23 + 3] *= eta[0];
    assert_ne!(closed, mle(&hp, &point));
}
/// Packs each place's exponents, the ring field's and then three digest pieces, into the words of its blocks.
fn blocks(ring: &[F], digest: &[Fp], weight: (F, Fp)) -> Vec<[[u64; 4]; BLOCKS]> {
    let (ring, digest) = (fq::eq_table(ring), fp::eq_table(digest));
    let pack = |c: &[u64], bits: usize| {
        let mut out = [0u64; 4];
        for (t, v) in c.iter().enumerate() {
            for b in 0..bits {
                let at = bits * t + b;
                out[at / 64] |= (v >> b & 1) << (at % 64)
            }
        }
        out
    };
    let place = |(x, y): (&F, &Fp)| {
        let fa = (weight.0 * *x).0.map(u64::from);
        let fb = |d: usize| (weight.1 * *y).scale(1 << (DIGIT_BITS * d)).0;
        [
            pack(&fa, RING_BITS),
            pack(&fb(0), DIGEST_BITS),
            pack(&fb(1), DIGEST_BITS),
            pack(&fb(2), DIGEST_BITS),
        ]
    };
    ring.iter().zip(&digest).map(place).collect()
}
/// Sums the data's bits at the claim's point directly, with one bit flipped when `plant` holds.
fn plain_bit_sum(t: Tree, c: &tree::Bits, ring: &[F], digest: &[Fp], w: &Weights, plant: bool) -> E {
    let e = t.log_places();
    let mut places = blocks(&ring[..e], &digest[..e], w.entries);
    places.resize(1 << e, [[0; 4]; BLOCKS]);
    places.extend(blocks(&ring[4..e], &digest[4..e], w.records));
    places.resize(2 << e, [[0; 4]; BLOCKS]);
    if plant {
        places[3][1][0] ^= 1 << 5
    }
    let (rows, words, bits) = (eq_table(&c.row), eq_table(&c.word), eq_table(&c.bit));
    let mut total = E::ZERO;
    for (x, blocks) in places.iter().enumerate() {
        for g in 0..BASES {
            for (cw, word) in blocks[base(g).block].iter().enumerate() {
                for l in (0..64).filter(|l| word >> l & 1 == 1) {
                    total += rows[x] * words[cw + 4 * g] * bits[l]
                }
            }
        }
    }
    total
}
fn bit_sums_meet_plain_sums(n: usize, r: usize) {
    let (t, mut d) = (tree(n, r), Draw(13));
    let e = t.log_places();
    let c = tree::Bits {
        row: d.es(e + 1),
        word: d.es(LOG_BASES + LOG_BLOCK_WORDS),
        bit: d.es(6),
        value: E::ZERO,
    };
    let (ring, digest): (Vec<F>, Vec<Fp>) =
        ((0..e).map(|_| d.f()).collect(), (0..e).map(|_| d.fp()).collect());
    let w = Weights { entries: (d.f(), d.fp()), records: (d.f(), d.fp()) };
    let fast = bit_sum(&Serial, t, &c, &ring, &digest, &w);
    assert_eq!(fast, plain_bit_sum(t, &c, &ring, &digest, &w, false));
    assert_ne!(fast, plain_bit_sum(t, &c, &ring, &digest, &w, true));
}
#[test]
fn the_bit_sum_meets_a_plain_sum() {
    for (n, r) in [(2, 3), (6, 5), (6, 2)] {
        bit_sums_meet_plain_sums(n, r)
    }
}
#[cfg(feature = "vector")]
#[test]
fn the_two_forms_of_the_sums_agree() {
    use crate::lanes::{Best, Plain};
    let mut d = Draw(16);
    for len in [0, 1, 3, 9] {
        let place = d.es(len);
        let ring: Vec<F> = (0..len).map(|_| d.f()).collect();
        let digest: Vec<Fp> = (0..len).map(|_| d.fp()).collect();
        let weight = (d.f(), d.fp());
        let want = plain::part_sums(&Serial, &place, &ring, &digest, weight);
        assert_eq!(quick::on_lanes::<Plain>(&Serial, &place, &ring, &digest, weight)[..], want);
        assert_eq!(quick::on_lanes::<Best>(&Serial, &place, &ring, &digest, weight)[..], want)
    }
}
#[test]
fn a_zero_weight_leaves_only_a_claim_of_zero() {
    let (t, mut d) = (tree(6, 4), Draw(15));
    let e = t.log_places();
    let eta: [E; ROW_WORDS] = from_fn(|_| d.e());
    let point = d.es(t.log_words() + 6);
    let ring: Vec<F> = (0..e).map(|_| d.f()).collect();
    let digest: Vec<Fp> = (0..e).map(|_| d.fp()).collect();
    let w = Weights { entries: (d.f(), d.fp()), records: (d.f(), d.fp()) };
    let mut bits = tree::Bits {
        row: d.es(e + 1),
        word: d.es(LOG_BASES + LOG_BLOCK_WORDS),
        bit: d.es(6),
        value: E::ZERO,
    };
    bits.value = bit_sum(&Serial, t, &bits, &ring, &digest, &w);
    let at = d.es(LOG_LEAVES);
    let mut rounds = Rounds {
        ya: from_fn(|_| d.e()),
        batch: d.e(),
        place: d.es(e + 1),
        base: vec![E::ONE; LOG_BASES],
        twisted: E::ZERO,
        value: d.e(),
        bits,
        leaves: (at.clone(), leaf_table(&eta, &at)),
    };
    let weight = twist_weight(t, &point, &rounds.place, &rounds.base, rounds.batch);
    assert_eq!(weight, E::ZERO);
    let end = |r: &Rounds| side_one(&Serial, t, r, &point, &eta, &ring, &digest, &w);
    assert_eq!(end(&rounds), Ok(frobenius_sum(&rounds.ya)));
    for limb in 0..E::WORDS {
        rounds.twisted = E(from_fn(|l| (l == limb).into()));
        assert_eq!(end(&rounds).err().map(|x| x.0), Some(Check::TwistEnd))
    }
}
#[test]
fn the_frobenius_sum_is_the_sum_of_powers() {
    let mut d = Draw(14);
    let ya: [E; POWERS] = from_fn(|_| d.e());
    let direct: E = ya.iter().enumerate().map(|(a, y)| y.frob(a)).sum();
    assert_eq!(frobenius_sum(&ya), direct);
}
