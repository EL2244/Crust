//! The search on graphs of rejections alone: against a plain form of the specification, and against its theorem.
use harness::seed::fixed;
use quorum_lock::MAX_N;
use quorum_lock::search::{Set, plan};
use std::collections::BTreeSet;

type Parties = BTreeSet<usize>;

fn conflicts(rej: &[Set], w: &Parties, u: usize) -> Parties {
    w.iter().copied().filter(|&x| rej[x][u] || rej[u][x]).collect()
}

fn trim(rej: &[Set], mut w: Parties, t: usize) -> Parties {
    while let Some(&u) =
        w.iter().find(|&&u| w.len() >= t && (rej[u][u] || conflicts(rej, &w, u).len() > w.len() - t))
    {
        w.remove(&u);
    }
    w
}

fn finish(rej: &[Set], w: &Parties, t: usize) -> Option<Parties> {
    let rest: Vec<_> = w.iter().copied().filter(|&x| !w.iter().any(|&j| rej[x][j])).collect();
    (rest.len() >= t).then(|| rest[..t].iter().copied().collect())
}

fn plain(rej: &[Set], w0: Parties, t: usize, rho: usize) -> Vec<Parties> {
    let (mut sets, mut w) = (Vec::new(), trim(rej, w0, t));
    while let Some(&u) = w.iter().find(|&&u| w.len() >= t && w.iter().filter(|&&x| rej[x][u]).count() >= rho)
    {
        sets.extend(finish(rej, &trim(rej, &w - &conflicts(rej, &w, u), t), t));
        w.remove(&u);
        w = trim(rej, w, t);
    }
    sets.extend(finish(rej, &w, t));
    sets
}

/// A graph in which each false row lacks "short" of the rho honest rejecters that sound tags promise. It gives
/// whether some listed set holds true rows alone, and the number of sets.
fn play(round: u64, short: usize) -> (bool, usize, usize) {
    let coins: [u8; 1024] = fixed("graphs", round);
    let mut coins = coins.into_iter();
    let mut coin = |below: usize| coins.next().unwrap() as usize % below;
    let n = 4 + coin(16);
    let (f, mut order) = ((n - 1) / 3, (0..n).collect::<Vec<_>>());
    let (t, rho) = (n - f, f / 2 + 1);
    (1..n).rev().for_each(|k| order.swap(k, coin(k + 1)));
    let corrupt = order.split_off(n - f + coin(2) * coin(f + 1));
    order.truncate(t + coin(order.len() - t + 1));
    let (mut rej, mut wrong, eager) = (vec![[false; MAX_N]; n], Parties::new(), coin(4));
    for &j in &corrupt {
        if coin(2) == 0 {
            wrong.insert(j);
            order.rotate_left(coin(2) * coin(3));
            let least = order.len() - t + rho - short;
            order[..least + coin(2) * coin(2)].iter().for_each(|&i| rej[i][j] = true);
        }
        // Cheaters accuse the lowest honest parties together, and others at random.
        let lowest = *order.iter().min().unwrap();
        rej[j][lowest] = coin(2) == 0;
        (0..n).for_each(|i| rej[j][i] |= coin(12) < eager);
    }
    let w0: Parties = order.iter().chain(&corrupt).copied().collect();
    let mut voters = [false; MAX_N];
    w0.iter().for_each(|&i| voters[i] = true);
    let listed: Vec<Parties> =
        plan(&rej, &voters, t, rho).iter().map(|s| (0..n).filter(|&i| s[i]).collect()).collect();
    assert_eq!(listed, plain(&rej, w0, t, rho));
    (listed.iter().any(|set| set.is_disjoint(&wrong)), listed.len(), f)
}

#[test]
fn under_sound_tags_a_true_set_is_listed_within_the_bound() {
    let mut met = 0;
    for round in 0..40_000 {
        let (found, sets, f) = play(round, 0);
        assert!(found && sets <= f.div_ceil(2) + 1);
        met += (f > 2 && sets == f.div_ceil(2) + 1) as usize;
    }
    assert!(met > 0);
}

#[test]
fn with_one_rejecter_less_the_search_can_miss() {
    assert!((0..2000).any(|round| !play(round, 1).0));
}
