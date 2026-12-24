//! The solver that the plays share.
use attacks_moraine::sum_to;

#[test]
fn sums_reach_their_targets() {
    let word = |i: u64| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(i as u32 % 61) ^ i << 7;
    let vectors = |n: u64| (0..n).map(move |i| vec![word(2 * i), word(2 * i + 1)]);
    for target in [[0, 0], [5, 9]] {
        let set = sum_to(&target, vectors(200)).unwrap();
        let all: Vec<_> = vectors(200).collect();
        assert!(!set.is_empty());
        assert_eq!(set.iter().fold([0, 0], |a, &i| [a[0] ^ all[i][0], a[1] ^ all[i][1]]), target);
        assert_eq!(sum_to(&target, vectors(20)), None)
    }
}
