//! Kani harness for `bytes_eq`. Under Kani the value barrier is the identity, so this covers the
//! mask arithmetic only.

use super::*;

/// Element-wise, so that the unwinding bound is the element count, not that of a `memcmp`.
fn same<T: PartialEq>(a: &[T], b: &[T]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `unwind(MAX_LEN + 2)` covers the loops.
const MAX_LEN: usize = 3;

#[kani::proof]
#[kani::unwind(5)]
fn bytes_eq_spec() {
    let a: [u8; MAX_LEN] = kani::any();
    let b: [u8; MAX_LEN] = kani::any();
    let la: usize = kani::any_where(|&n| n <= MAX_LEN);
    let lb: usize = kani::any_where(|&n| n <= MAX_LEN);
    let (a, b) = (&a[..la], &b[..lb]);
    assert_eq!(bytes_eq(a, b).declassify(), same(a, b));
}
