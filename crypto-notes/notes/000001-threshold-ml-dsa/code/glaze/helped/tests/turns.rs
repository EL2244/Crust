//! The runs of the benchmark spread the turns over all holders.
#[allow(dead_code)]
mod common;

use common::{ahead, keys};
use glaze_helped::rows::{self, Kind};

fn most(n: usize, sets: &[Vec<usize>]) -> usize {
    (0..n).map(|i| sets.iter().filter(|s| s.contains(&i)).count()).max().unwrap()
}

/// The most turns of a holder are the mean, rounded up. The cyclic order of sets gives some holder more.
#[test]
fn idle_seats_on_teams_even_out() {
    for (n, teams, pools) in [(25, 6, 36), (19, 9, 16), (25, 12, 10)] {
        let plan = keys::plan(&rows::find(Kind::Teams, false, n, teams).unwrap());
        let (t, turns) = (plan.row().base.t, keys::turns(&plan, pools));
        for (p, (set, active)) in turns.iter().enumerate() {
            assert!(set.len() == t && active.iter().all(|i| set.contains(i)));
            assert_eq!(*active, keys::sets(&plan, p).1);
        }
        let least = (t * pools).div_ceil(n);
        assert!(100 * least * n < 103 * t * pools);
        assert_eq!(most(n, &turns.into_iter().map(|x| x.0).collect::<Vec<_>>()), least);
        assert!(most(n, &(0..pools).map(|p| keys::sets(&plan, p).0).collect::<Vec<_>>()) > least);
    }
}

#[test]
fn all_other_holders_help_equally_often() {
    for row in rows::ahead() {
        let (plan, b) = (ahead::plan(&row), row.base);
        let (sets, signers) = ahead::helpers(&plan);
        assert_eq!((&sets[0], &signers), (&ahead::sets(&plan, 0).0, &ahead::sets(&plan, 0).1));
        assert_eq!(sets.len(), if b.n == b.t { 1 } else { 2 });
        for i in 0..b.n {
            let turns = sets.iter().filter(|s| s.len() == b.t && s.contains(&i)).count();
            assert_eq!(turns, if signers.contains(&i) { sets.len() } else { 1 });
        }
    }
}
