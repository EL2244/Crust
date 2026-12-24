use super::*;
use crate::field::{P, Q};

#[test]
fn values_are_written_low_bit_first_with_no_gap() {
    let mut out = Vec::new();
    Vector::integers(3, 4).write_words(&mut out, &[1, 15, 6]);
    assert_eq!(out, [0xf1, 0x06]);
    assert_eq!(Vector::integers(3, 4).read_words(&out), [1, 15, 6]);
    // Control: another width gives other values.
    assert_ne!(Vector::integers(3, 5).read_words(&out), [1, 15, 6]);
}

#[test]
fn each_width_gives_back_its_values() {
    for bits in 1..=64u32 {
        let values = Vec::from_iter((0..67u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - bits)));
        let (vector, mut out, mut plain) = (Vector::integers(67, bits), Vec::new(), Vec::new());
        vector.write_words(&mut out, &values);
        vector.write(&mut plain, values.iter().copied());
        assert!(out == plain && out.len() == vector.len() && vector.read_words(&out) == values, "{bits}");
        assert!(vector.read(&out).eq(values), "{bits}");
    }
    for bits in 65..=128u32 {
        let odd = 0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835u128;
        let values = Vec::from_iter((0..35u128).map(|i| i.wrapping_mul(odd) >> (128 - bits)));
        let (vector, mut out) = (Vector::integers(35, bits), Vec::new());
        vector.write_wide(&mut out, &values);
        assert!(out.len() == vector.len() && vector.read_wide(&out) == values, "{bits}");
        let bit = |at: usize| (out[at / 8] >> (at % 8) & 1) as u128;
        assert_eq!((0..bits as usize).map(|i| bit(bits as usize + i) << i).sum::<u128>(), values[1]);
    }
}

#[test]
#[should_panic(expected = "wider than its vector")]
fn a_value_that_is_too_wide_is_refused() {
    Vector::integers(1, 4).write_words(&mut Vec::new(), &[16]);
}

#[test]
fn field_values_give_themselves_back() {
    let (p, q) = ([0, 1, P - 1].map(Fp::reduce), [0, 1, Q as u64 - 1].map(Fq::reduce));
    assert_eq!((write_values(&p).len(), write_values(&q).len()), (17, 9));
    assert!(read_values::<Fp>(&write_values(&p)) == p && read_values::<Fq>(&write_values(&q)) == q);
}

#[test]
fn fits_tests_the_length_the_range_and_the_last_bits() {
    let (forms, mut bytes) = ([Vector::values(3), Vector::bytes(2)], Vec::new());
    Vector::integers(3, 44).write_words(&mut bytes, &[0, P - 1, 5]);
    bytes.extend([255, 255]);
    assert!(fits(&forms, &bytes) && len(&forms) == 19);
    assert!(!fits(&forms, &bytes[..18]) && !fits(&forms, &[&bytes[..], &[0]].concat()), "the length");
    let mut over = Vec::new();
    Vector::integers(3, 44).write_words(&mut over, &[0, P, 5]);
    assert!(!fits(&forms[..1], &over), "a value at the modulus");
    bytes[16] |= 0x80;
    assert!(!fits(&forms, &bytes), "a bit past the last value");
}

#[test]
fn a_vector_takes_as_many_values_as_its_form_names() {
    let takes = |count| {
        std::panic::catch_unwind(|| Vector::values(3).write_words(&mut Vec::new(), &vec![1; count])).is_ok()
    };
    assert_eq!([2, 3, 4].map(takes), [false, true, false]);
}
