//! The marks change no value.

#[test]
fn marks_return_their_argument() {
    assert_eq!(ct::open(7u32), 7);
    assert_eq!(ct::secret([1u8, 2, 3]), [1, 2, 3]);
    let values = [4u64, 5];
    ct::open_slice(&values);
    assert_eq!(values, [4, 5]);
}

#[test]
fn a_wiped_body_gives_its_value() {
    fn half(x: u8) -> Option<u8> {
        ct::wiped!(1024, {
            if x % 2 == 1 {
                return None;
            }
            let half = x.checked_div(2)?;
            Some(half)
        })
    }
    assert_eq!((half(6), half(7)), (Some(3), None));
}
