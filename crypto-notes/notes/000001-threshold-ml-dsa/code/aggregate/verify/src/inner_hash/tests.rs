//! The inner hash against the crate of registration, and its bounds.
use super::*;

#[test]
fn digests_agree_with_the_plain_form() {
    for n in [0, 1, 15, 16, 17, 32, 33, 100] {
        let m: alloc::vec::Vec<u64> = (1..=n).collect();
        let want = aggregate_registry::hash(&m, 0x20, 3, &[0; 7]);
        assert_eq!(hash::<4>(&m, 0x20, 3).unwrap().words(), want);
    }
    let s = iv_salted(1, 2, 3, &[11, 12, 13, 14, 15, 32, 17]).unwrap();
    assert_eq!(s[16..], [0, 11, 12, 13, 14, 15, 32, 1 + (2 << 16) + (3 << 40), 17]);
}

#[test]
fn fields_out_of_range_are_refused() {
    assert!(iv(TAG_BOUND - 1, DOM_BOUND - 1, LEN_BOUND - 1).is_ok());
    for (tag, dom, len) in [(TAG_BOUND, 1, 0), (0, DOM_BOUND, 0), (0, 1, LEN_BOUND), (0, 0, 0), (0, 0x2c, 0)]
    {
        assert!(iv(tag, dom, len).is_err());
    }
    assert_eq!(dom::registry(dom::KEY_ROW, 8, 6, 3), Ok(0xd800a + (8 << 8)));
    assert!(
        dom::registry(0, 64, 0, 0).or(dom::registry(0, 0, 16, 0)).or(dom::registry(0, 0, 0, 64)).is_err()
    );
    let mut h = Hasher::<4>::new(2, 1, 0).unwrap();
    assert!(h.feed(&[1]).is_ok() && h.finish().is_err() && h.feed(&[2, 3]).is_err());
}

#[test]
fn grinding_reads_low_bits_and_one_byte() {
    assert!(passes(8, 3) && !passes(4, 3) && passes(1, 0));
    for e in 1..8 {
        let (g, edge) = (5 + 64 * e as u32, (256.0 * 0.5f64.powf(e as f64 / 8.0)) as u64);
        assert_eq!(EIGHTHS[e], edge);
        assert!(passes((edge - 1) << 5, g) && !passes(edge << 5, g) && !passes(1, g));
    }
    assert!(!passes(0, 5 + 64 * 8));
}
