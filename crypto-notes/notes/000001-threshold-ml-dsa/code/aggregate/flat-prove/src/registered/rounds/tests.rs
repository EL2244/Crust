//! Tests of the registered form's C2 entries, records and sums over keys, as the prover forms them.

use super::*;
use crate::Pool;

/// Scrambles an index into a pseudo-random value below `2^56`.
fn mix(x: usize) -> u64 {
    let z = (x as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (z ^ z >> 29).wrapping_mul(0xbf58_476d_1ce4_e5b9) >> 8
}
#[test]
fn unpack_reduces_each_field() {
    let at = |more: u64| {
        let f = F([fq::Q + more as u32; fq::DEGREE]);
        unpack(&pack(f, Fp([fp::P + more; fp::DEGREE])))
    };
    assert_eq!(at(0), (F::ZERO, Fp::ZERO));
    assert_eq!(at(5), (F([5; fq::DEGREE]), Fp([5; fp::DEGREE])))
}
#[test]
fn records_hold_their_values() {
    let back = |record: &records::Record, t: usize| {
        let read = |f: records::Field| {
            (0..f.bits).map(|b| (record[(f.at + b) / 64] >> ((f.at + b) % 64) & 1) << b).sum::<u64>()
        };
        let (q, r) = (records::quotient(t), records::remainder(t));
        read(q) * records::modulus(t) + read(r)
    };
    let values: [u64; ROW_WORDS] = from_fn(|t| records::modulus(t) * (3 << t) + t as u64 + 5);
    let largest: [u64; ROW_WORDS] = from_fn(|t| if t < 9 { (1 << 55) - 1 } else { (1 << 58) - 1 });
    for row in [values, largest] {
        let record = record(&row);
        assert_eq!(from_fn::<_, ROW_WORDS, _>(|t| back(&record, t)), row)
    }
    let mut other = record(&values);
    other[7] ^= 1;
    assert_ne!(back(&other, 0), values[0])
}
#[test]
fn entries_are_reduced() {
    let columns = Columns::from_values(6, |_, _, _| 1, &Pool);
    let first = |more: u32| {
        let (mut ring, mut digest) = (vec![F::ZERO; RING_COLUMNS], vec![Fp::ZERO; HALF]);
        (ring[0], ring[1]) = (F::base(fq::Q - 1), F::base(1 + more));
        (digest[0], digest[1]) = (Fp::base(fp::P - 1), Fp::base(1));
        entries(&columns, &ring, &digest)[0]
    };
    assert_eq!(first(0), [0; 8]);
    assert_eq!(first(1), [1, 0, 0, 0, 0, 0, 0, 0])
}
#[test]
fn the_matrices_are_reduced() {
    let value = |c: usize, index: usize, l: usize| match c < RING_COLUMNS {
        true => 0,
        false => mix(c << 12 | index << 6 | l) % fp::P,
    };
    let columns = Columns::from_values(6, value, &Pool);
    let weight = |j: usize| Fp(from_fn(|t| mix(1 << 30 | j << 3 | t) % fp::P));
    let (indices, weights): (Vec<_>, Vec<_>) = (0..64).map(|j| (j, weight(j))).unzip();
    let all = matrices(&columns, &indices, &weights);
    assert!(all.iter().flat_map(|x| x.0).all(|x| x < fp::P))
}
#[test]
fn the_matrices_sum_many_signers() {
    let value = |c: usize, _, _| if c < RING_COLUMNS { 0 } else { fp::P - 1 };
    let columns = Columns::from_values(6, value, &Pool);
    let top = Fp([fp::P - 1; fp::DEGREE]);
    let one = top * Fp([fp::P - 1, fp::P - 1, 0, 0, 0]);
    for s in [1023, 1024, 1025, 2047, 2048, 2049, 1 << 14] {
        let all = matrices(&columns, &vec![5; s], &vec![top; s]);
        assert_eq!(all, [one.scale(s as u64); DEGREE], "{s} signers")
    }
}
#[test]
fn the_entries_weights_are_reduced() {
    let ring = |place| ring_entry_weights(&[F::base(place); PLACES], &[F::ONE], F::ONE, &[1]);
    assert_eq!(ring(fq::Q - 1), [F::ZERO; PLACES]);
    assert_eq!(ring(0), [F::ONE; PLACES]);
    let digest = |place| digest_entry_weights(&[Fp::base(place); PLACES], &[Fp::ONE], Fp::ONE, &[1]);
    assert_eq!(digest(fp::P - 1), [Fp::ZERO; PLACES]);
    assert_eq!(digest(0), [Fp::ONE; PLACES])
}
#[test]
fn records_need_a_row_for_each_run_of_entries() {
    let rows = vec![[7u64; ROW_WORDS]; 4];
    let put = |entries: usize| {
        std::panic::catch_unwind(|| put_records(&rows, &mut vec![Entry::default(); entries])).is_ok()
    };
    assert_eq!([put(64), put(48), put(80)], [true, false, false])
}
