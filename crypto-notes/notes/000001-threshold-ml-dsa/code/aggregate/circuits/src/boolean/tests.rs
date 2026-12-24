//! Tests of the fields, the hashes and the slot circuit against plain definitions.
use super::field::*;
use super::keccak::keccak_p8;
use super::linear_check::closing::selector;
use super::merkle::*;
use super::simd::*;
use super::slot;

/// Words of SHAKE128 under a seed.
fn words(seed: u8, n: usize) -> Vec<u64> {
    let mut bytes = vec![0; 8 * n];
    mldsa::Xof::shake128().with(&[seed]).finish().squeeze(&mut bytes);
    bytes.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect()
}
fn elements(seed: u8, n: usize) -> Vec<E> {
    words(seed, ED * n).as_chunks().0.iter().map(|x| E(*x)).collect()
}
fn lanes(v: V) -> [u64; 8] {
    let mut out = [0; 8];
    // SAFETY: out holds the eight words that store writes.
    unsafe { store(out.as_mut_ptr(), v) };
    out
}
fn vector(w: &[u64]) -> V {
    // SAFETY: the slice holds the eight words that load reads.
    unsafe { load(w[..8].as_ptr()) }
}

#[test]
fn the_fields_have_their_moduli_and_laws() {
    assert_eq!(K(1 << 63) * K(2), K(0x1b));
    let y = E::Y;
    let top = if ED == 4 { y.pow(3) + y * K(3) + E::ONE } else { y + E::ONE };
    assert_eq!(y.pow(ED as u64), top);
    for x in elements(1, 30).as_chunks::<3>().0 {
        let [a, b, c] = *x;
        assert_eq!((a * b) * c, a * (b * c));
        assert_eq!(a * (b + c), a * b + a * c);
        assert_eq!(a.sqr(), a * a);
        assert_eq!(a * a.inv(), E::ONE);
        assert_eq!(a.frob64(), a.frob(64));
        assert_eq!(phi_inv(phi(a.0[0])), a.0[0]);
    }
}
#[test]
fn eight_elements_at_once_give_the_scalar_results() {
    let (a, b, k) = (elements(2, 8), elements(3, 8), words(4, 8));
    let (x, y) = (E8::from_slice(&a), E8::load_aos(&b));
    let mut sum = Acc8::new();
    sum.add_prod(x, y);
    sum.add_prod(y, y);
    let (product, square, scaled, sum) =
        (x.mul(y).to_array(), x.sqr().to_array(), x.mul_k(vector(&k)).to_array(), sum.reduce().to_array());
    for i in 0..8 {
        assert_eq!(product[i], a[i] * b[i]);
        assert_eq!(square[i], a[i] * a[i]);
        assert_eq!(scaled[i], a[i] * K(k[i]));
        assert_eq!(sum[i], (a[i] + b[i]) * b[i]);
    }
}
#[test]
fn eight_states_at_once_run_keccak() {
    let w = words(5, 200);
    for rounds in [12, 24] {
        let mut states: [V; 25] = core::array::from_fn(|l| vector(&w[8 * l..]));
        keccak_p8(&mut states, rounds);
        for i in 0..8 {
            let mut one: [u64; 25] = core::array::from_fn(|l| w[8 * l + i]);
            mldsa::keccak::keccak_p(&mut one, rounds);
            assert_eq!(states.map(|v| lanes(v)[i]), one);
        }
    }
}
#[test]
fn eight_hashes_at_once_are_the_inner_hash() {
    let salt = crate::outer::hash::cleared(words(6, 7).try_into().unwrap());
    let tag = Tag { level: 1, salt, start: None };
    for len in [1, 16, 17, 63] {
        let w = words(7, 8 * len);
        let rows: Vec<&[u64]> = w.chunks(len).collect();
        let one: Vec<Digest> = rows.iter().map(|r| hash_many_salted(leaf_tag(1), &salt, &[r])[0]).collect();
        assert_eq!(hash_many_salted(leaf_tag(1), &salt, &rows), one);
        let column = |k: usize| vector(&rows.iter().map(|r| r[k]).collect::<Vec<_>>());
        let eight = leaves8(tag, zero(), len, column).map(lanes);
        assert!((0..8).all(|i| eight.map(|d| d[i]) == one[i]));
        assert_ne!(hash_many_salted(leaf_tag(1), &[0; 7], &rows[..1])[0], one[0]);
    }
    let children = words(8, 2 * DIG);
    let eight = nodes8(tag, 1, zero(), |side, k| splat(children[side * DIG + k]));
    assert_eq!(eight.map(|d| lanes(d)[3]), node_at(tag, 1, 0, &children));
}
#[test]
fn the_slot_circuit_has_the_shape_of_the_specification() {
    let (c, layout) = slot::slot_circuit_with(&[], &slot::SlotOptions::with_tr(28 << 8));
    assert_eq!((c.log_words(), c.units.len(), c.gen_rows.len()), (13, 10, 519));
    assert_eq!(c.used, [(0, 249), (256, 6989), (7168, 8192)]);
    assert_eq!(layout.public_lanes().len(), 27);
    assert!(slot::slot_circuit_with(&[], &slot::SlotOptions::with_mu(28 << 8)).1.public_lanes().is_empty());
}
#[test]
fn the_selector_sums_over_the_first_slots() {
    let r = elements(9, 6);
    for s in [1, 43, 63, 64] {
        assert_eq!(selector(&r, s), eq_table(&r)[..s].iter().copied().sum());
    }
}
#[cfg(feature = "wide")]
mod schedules {
    use crate::boolean::opening::*;
    use crate::boolean::queries::*;

    fn pinned(queries: &'static [usize]) -> Params {
        let oracles = vec![(0..63).collect()];
        let group = Group { kappa: 6, log_msg: 15, log_inv_rate: 4, queries: 0, level: 1, oracles };
        let schedule = Schedule { queries, levels: &[(3, 6, 72), (4, 8, 52)], pows: &[16, 12, 13] };
        Params::pinned(vec![group], &schedule, 203.0)
    }
    #[test]
    fn a_schedule_that_meets_the_target_is_taken() {
        assert!(pinned(&[104]).security_bits(10) >= 203.0);
    }
    #[test]
    #[should_panic(expected = "miss the target")]
    fn a_schedule_with_too_few_queries_is_refused() {
        pinned(&[88]);
    }
    #[test]
    fn queries_take_their_strata_and_their_fields() {
        let sets = [QuerySpec { count: 5, depth: 10 }];
        let words = [0x11 | 0x33 << 21 | 0x155 << 42, 0x22 | 0x44 << 21];
        assert_eq!(index_words(&sets), 2);
        assert_eq!(query_positions(&sets, &words), [[0x11, 0x222, 0x133, 0x344, 0x155]]);
    }
}
