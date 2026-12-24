//! The shares of the work that a big deal adds.
use rime_wider::Abort;
use rime_wider::big::{Spec, finish, partial};

#[test]
fn the_shares_are_those_of_one_step() {
    let (rho2, noise) = ([(5184, 100), (2_175_625, 1_000_000)], vec![(1400, 100), (800, 100)]);
    let spec = Spec { set: 65, t: 5, n: 7, rho2, alpha: (40, 10), noise, recentre: None };
    let asked = [(1, 0b11111)];
    let added = |list: &[(usize, usize)]| {
        let part = |&(from, step)| partial(&spec, &[9; 64], &asked, from, step).unwrap();
        finish(&spec, &[9; 64], &asked, list.iter().map(part).collect()).err()
    };
    assert_eq!(added(&[(1, 2), (0, 2)]), None);
    for list in [&[(0, 2), (1, 3)][..], &[(0, 2), (1, 2), (2, 2)], &[(1, 1)], &[]] {
        assert_eq!(added(list), Some(Abort::Refused), "{list:?}");
    }
}
