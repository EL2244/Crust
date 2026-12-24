//! Rising lists of places below n, in lexicographic order. All values are public.

/// The first list of count places.
pub(crate) fn first(count: usize) -> Vec<usize> {
    let mut pick = vec![0; count];
    for a in 0..count {
        pick[a] = a;
    }
    pick
}
/// One more than the last entry that can still rise, or 0 if there is none.
fn rising(pick: &[usize], n: usize) -> usize {
    let mut a = pick.len();
    while a > 0 && pick[a - 1] == n - pick.len() + a - 1 {
        a -= 1;
    }
    a
}
/// Raises entry a - 1 by one, and sets the entries after it as low as they go.
fn raise(pick: &mut [usize], a: usize) {
    pick[a - 1] += 1;
    for b in a..pick.len() {
        pick[b] = pick[b - 1] + 1;
    }
}
/// Moves to the next list, and says whether there is one.
pub(crate) fn next(pick: &mut [usize], n: usize) -> bool {
    let a = rising(pick, n);
    if a != 0 {
        raise(pick, a);
    }
    a != 0
}
