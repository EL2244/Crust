use super::*;

#[test]
fn a_weight_has_no_padding() {
    let terms = Terms { n: 3, f: 1, holders: [0; 64], long: crate::keys::Long::Aes, slots: 1 };
    let Weight { panel, slot, m, row, k, residue, ring, prime, short, _fill } = Weight::new(&terms, 7, 0, 0);
    let words = size_of_val(&slot) + size_of_val(&m) + size_of_val(&prime) + size_of_val(&_fill);
    let halves = size_of_val(&panel) + size_of_val(&row) + size_of_val(&residue) + size_of_val(&short);
    assert_eq!(size_of::<Weight>(), words + halves + size_of_val(&k) + size_of_val(&ring));
}
