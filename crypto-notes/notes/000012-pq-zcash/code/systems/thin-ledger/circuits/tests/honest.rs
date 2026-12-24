use circuits::{sample::*, *};

#[test]
fn payments_pass() {
    for p in [LOW, HIGH, LOW.with_swap()] {
        for (name, shape, w) in payments(p, 20) {
            assert_eq!(check(&p, shape, &w), Vec::<&str>::new(), "{name}");
        }
    }
}
#[test]
fn swaps_pass() {
    for p in [LOW.with_swap(), HIGH.with_swap()] {
        for (name, shape, w) in swaps(p) {
            assert_eq!(check(&p, shape, &w), Vec::<&str>::new(), "{name}");
        }
    }
}
