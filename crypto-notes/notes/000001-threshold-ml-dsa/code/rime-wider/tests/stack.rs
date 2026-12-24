//! The dealers leave no piece of the key on the stack.
#![cfg(target_os = "linux")]
#[path = "../../common/ct/tests/support/left.rs"]
mod left;

#[test]
fn a_deal_wipes_its_frames() {
    let row = rime_wider::Row::find(7, 10, 0).unwrap();
    let keys: Vec<_> = (1..=10).map(|i| rime_wider::enrol(&[i; 64])).collect();
    let left = left::left(|| drop(rime_wider::deal(&row, &keys, &[77; 64]).unwrap()));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
}

#[test]
fn each_call_of_a_big_deal_wipes_its_frames() {
    use rime_wider::big::{Spec, finish, partial};
    let (rho2, noise) = ([(5184, 100), (2_175_625, 1_000_000)], vec![(1400, 100), (800, 100)]);
    let spec = Spec { set: 65, t: 5, n: 7, rho2, alpha: (40, 10), noise, recentre: Some((100, 1)) };
    let (asked, mut parts) = ([(1, 0b11111), (2, 0b1111111)], Vec::new());
    let first = left::left(|| parts.push(partial(&spec, &[77; 64], &asked, 0, 1).unwrap()));
    let second = left::left(|| drop(finish(&spec, &[77; 64], &asked, std::mem::take(&mut parts)).unwrap()));
    for left in [first, second] {
        assert!(left.wiped() && left.bytes < 256, "{left:?}");
    }
}
