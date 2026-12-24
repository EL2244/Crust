//! The transcript of the inner hash (tools 2).
use aggregate_reference::inner_hash::Transcript;

#[test]
fn a_list_starts_a_call_of_its_own() {
    let draw = |boundary: bool| {
        let mut t = Transcript::new(&Default::default(), 1, &[1, 2, 3, 4, 5, 6, 7, 8]);
        t.absorb(9);
        if boundary {
            t.boundary();
        }
        t.read_list(2).unwrap();
        t.chal_w().unwrap()
    };
    assert_eq!(draw(false), draw(true));
}
