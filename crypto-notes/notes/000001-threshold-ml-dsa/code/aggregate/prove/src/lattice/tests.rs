//! Tests of the kernels against plain forms.
use super::bottom::prove_table;
use super::claims::*;
use super::dense::ProductTrees;
use super::fq::{Q, intt, mulq, ntt};
use super::inner::witness::digits;
use super::products::*;
use super::set::{K, L, OMEGA, SIG_BYTES, TAU, shake256};
use super::signature::*;
use crate::boolean::field::{E, eq_table};
use crate::boolean::simd::E8;
use crate::boolean::slot::plane_block;
use crate::boolean::transcript::Prover;
use crate::outer::hash::NO_SALT;
use mldsa::Set::MlDsa65;

/// A stream of words.
pub(crate) struct Words(pub u64);
impl Words {
    pub(crate) fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ x >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ x >> 31
    }
    fn elements(&mut self, n: usize) -> Vec<E> {
        (0..n).map(|_| E(core::array::from_fn(|_| self.word()))).collect()
    }
}

#[test]
fn products_on_lanes() {
    let mut r = Words(1);
    for round in 0..50 {
        let (mut a, b) = (r.elements(8), r.elements(8));
        if round == 0 {
            a[0] = E([!0; ED])
        }
        let (x, y, c) = (E8::from_slice(&a), E8::from_slice(&b), b[round % 8]);
        let (by, mut o, mut sum) = (By::new(c), [x; 3], Acc::new());
        let w = start(x, y, (), &mut o[2]);
        let w = start_by(y, &by, w, &mut o[0]);
        w.end(&mut o[1]);
        sum.add2(x, y, y, y);
        let got = [o[0], o[1], sqr8(x), mul(x, y), sum.reduce_add(x)].map(|v| v.to_array());
        for i in 0..8 {
            let ab = a[i] * b[i];
            assert_eq!(got.map(|v| v[i]), [ab, a[i] + b[i] * c, a[i] * a[i], ab, ab + b[i] * b[i] + a[i]])
        }
    }
}
#[test]
fn transforms_are_the_standard_ones() {
    let mut r = Words(2);
    for round in 0..20 {
        let x: [u32; 256] =
            core::array::from_fn(|_| if round == 0 { Q - 1 } else { (r.word() % Q as u64) as u32 });
        let (mut got, mut want) = ([0; 256], x.map(|v| (v + 7) % Q));
        ntt(&x, 7, &mut got);
        mldsa::ring::ntt(&mut want);
        assert_eq!(got, want);
        want = x;
        intt(&x, 32, Q - 1, &mut got);
        mldsa::ring::intt(&mut want);
        assert_eq!(got, want.map(|v| (mulq(v, 32) + Q - 1) % Q))
    }
}
#[test]
fn pieces_of_a_signature() {
    #[cfg(feature = "wide")]
    let _held = crate::SWITCH.lock();
    let sigs: Vec<[u8; SIG_BYTES]> = (0..8u8).map(|i| [i.wrapping_mul(37); SIG_BYTES]).collect();
    let streams = xof8(core::array::from_fn(|i| &sigs[i]));
    (0..8).for_each(|i| assert_eq!(streams[i], shake256(&[&sigs[i][..48]])));
    for cap in [136, 264] {
        let mut b = [255u8; STREAM_BYTES];
        (0..TAU).for_each(|k| b[cap - TAU + k] = k as u8);
        assert_eq!(ball(&b, cap).unwrap().iter().filter(|v| **v != 0).count(), TAU);
        b[cap - TAU] = 255;
        assert!(ball(&b, cap).is_none())
    }
    let mut hint = [0u8; OMEGA + K];
    hint[..2].copy_from_slice(&[3, 20]);
    hint[OMEGA..].fill(2);
    assert_eq!(hint_masks(&hint).map(|h| (h.0[0], h.0[1], h.1[0])), Some((8, 16, 2)));
    for (at, byte) in [(1, 3), (1, 2), (2, 1), (OMEGA - 1, 1), (OMEGA + 1, 1), (OMEGA + K - 1, 56)] {
        let mut bad = hint;
        bad[at] = byte;
        assert!(hint_masks(&bad).is_none(), "byte {at}")
    }
    // All 55 hints in the first row pass, and one more in the last row, read from the first count, does not.
    let mut full: [u8; OMEGA + K] = core::array::from_fn(|i| i.min(OMEGA) as u8);
    assert!(hint_masks(&full).is_some());
    full[OMEGA + K - 1] += 1;
    assert!(hint_masks(&full).is_none());
    for (sig, stream) in sigs.iter().zip(&streams) {
        assert_eq!(ball(stream, 264), Some(mldsa::sample::challenge(MlDsa65, &sig[..48])))
    }
}
#[test]
fn digits_of_a_plane_block() {
    let mut r = Words(3);
    for round in 0..10 {
        let b: [u64; plane_block::WORDS] = core::array::from_fn(|_| [0, u64::MAX, r.word()][round.min(2)]);
        let nibble = |block: usize, u: usize| (b[16 * block + u / 16] >> (4 * (u % 16)) & 15) as u32;
        let got = digits(|q| b[q]);
        for u in 0..256 {
            for m in 0..L {
                let v: u32 = (0..5).map(|e| nibble(plane_block::b_z(m, e), u) << (4 * e)).sum();
                let want = [(v & 1023) + 631 * (v >> 19), (v >> 10 & 511) + 511 * (v >> 19)];
                assert_eq!([got[m][u], got[L + m][u]].map(u32::from), want)
            }
            let hints: u32 = (0..K).map(|k| (nibble(plane_block::b_y(k, 5), u) >> 2 & 1) << k).sum();
            assert_eq!(u32::from(got[2 * L][u]), hints + 64 * (nibble(plane_block::B_POSNEG, u) >> 2))
        }
    }
}
/// Proves a claim on the roots of trees over words, and holds the roots and the two last claims against their sums.
fn trees(log_rows: usize, log_words: usize, cut: usize) {
    let mut r = Words(4);
    let data: Vec<u64> = (0..1 << (log_rows + log_words)).map(|_| r.word()).collect();
    let map: Vec<u32> = (0..1 << log_words).map(|v| if v % 5 == 3 { ABSENT } else { v }).collect();
    let bits = Bits { data: &data, stride: 1 << log_rows, log_rows, log_words, map: &map, second: NO_SECOND };
    let g = r.elements(64 << log_words);
    let (trees, span) = (ProductTrees::build(bits, &g, cut), 1 << (log_words - cut));
    let (roots, set) = (trees.roots(), |v: usize, i: usize| bits.word(v).map_or(0, |w| w[i]));
    for (x, i) in [(0, 0), ((1 << cut) - 1, 5)] {
        let factors = (x * span..(x + 1) * span).flat_map(|v| (0..64).map(move |l| (v, l)));
        let want: E = factors.filter(|(v, l)| set(*v, i) >> l & 1 == 1).map(|(v, l)| g[64 * v + l]).product();
        assert_eq!(roots[x << log_rows | i], want)
    }
    let (row, pos) = (r.elements(log_rows), r.elements(cut));
    let value = eq_table(&[&row[..], &pos].concat()).iter().zip(&roots).map(|(e, x)| *e * *x).sum();
    let mut tr = Prover::salted(1, &NO_SALT);
    let nibbles = trees.prove(&mut tr, &LevelClaim { row: row.clone(), pos: pos.clone(), value });
    let (b, t) = prove_table(&mut tr, &bits, &g, &nibbles);
    let (er, ew, eb) = (eq_table(&b.row), eq_table(&b.word), eq_table(&b.bit));
    let word = |w: u64| (0..64).filter(|l| w >> l & 1 == 1).map(|l| eb[l]).sum::<E>();
    let column = |v: usize| (0..1 << log_rows).map(|i| er[i] * word(set(v, i))).sum::<E>();
    assert_eq!(b.value, (0..1 << log_words).map(|v| ew[v] * column(v)).sum());
    let (tau, at) = (eq_table(&t.tau), eq_table(&t.r));
    let leaf = |x: usize| (0..4).map(|k| E::ONE + t.rs[k] * g[4 * x + k]).product::<E>();
    assert_eq!(t.value, (0..16 << log_words).map(|x| tau[x] * at[x] * leaf(x)).sum());
    #[cfg(feature = "wide")]
    {
        use crate::forms::boolean_half::e;
        use crate::forms::inner::rounds::{Level, bot, dense};
        use crate::outer::context::Native;
        let check = |value: E| {
            let (mut c, lift) = (Native::new(), |p: &[E]| p.iter().map(|x| e(*x)).collect());
            let mut v = crate::outer::transcript::Verifier::new_const(&mut c, &tr.proof, 1);
            let root = Level { row: lift(&row), pos: lift(&pos), value: e(value) };
            let l = dense(&mut c, &mut v, log_words + 4 - cut, root);
            let (got, _) = bot(&mut c, &mut v, log_words, l);
            c.result().is_ok() && got.value == e(b.value) && v.consumed() == tr.proof.len()
        };
        assert!(check(value) && !check(value + E::ONE))
    }
}
#[test]
fn trees_of_odd_and_even_height() {
    trees(3, 4, 0);
    trees(6, 3, 0);
    trees(5, 4, 2);
    trees(9, 5, 1);
    trees(11, 3, 0)
}
