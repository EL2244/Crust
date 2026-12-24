//! Copies of a process, with their controls and their judge.
use super::krate::{Abort, Parties};
use super::table::*;

/// The step after which a process is copied. A copy after Open gets the same request of Refine in both lines, so it is
/// a copy after Refine.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum After {
    Commit,
    Refine,
}
/// A line of a copy: the table, the number of requests that honest parties served before the copy, and the flags.
pub struct Line {
    pub t: Table,
    pub before: usize,
    pub f: Result<Flags, Abort>,
}
/// The first honest party of the set.
pub fn victim(t: &Table) -> usize {
    ids(t.set).into_iter().find(|&i| !t.cheats(i)).expect("an honest party")
}
/// Runs a session up to the flags. In the second line the adversary commits on other bytes, or sends other refinements.
/// enter acts on the table at the moment of the copy.
pub fn line(mut t: Table, at: After, second: bool, enter: impl FnOnce(&mut Table)) -> Line {
    let (k, all) = (t.c.group().row().attempts(), ids(t.set));
    let ours: Vec<usize> = (0..all.len()).filter(|&a| t.cheats(all[a])).collect();
    let (s, r) = t.begin();
    if at == After::Commit {
        let at = all.iter().position(|&i| i == victim(&t)).expect("a place");
        let first = t.send(all[at], &r[at]).expect("a commitment");
        let before = t.heard.len();
        enter(&mut t);
        if second {
            t.rename(ours.iter().map(|&a| 1 << all[a]).sum(), "other bytes");
        }
        // A new cue starts a new state, and the coordinator sets the echo that its session expects.
        let mut reply = |a: usize| {
            if a == at {
                return Ok(first.clone());
            }
            let cued = [&r[a][..72], &[r[a][72] ^ u8::from(second)]].concat();
            Ok([&h("echo", &[&r[a], &[]])[..16], &t.send(all[a], &cued)?[16..]].concat())
        };
        let commits: Result<Vec<_>, _> = (0..all.len()).map(&mut reply).collect();
        let f = commits.and_then(|x| t.refine(s, &x)).and_then(|x| t.flags(x.0, &x.1));
        return Line { t, before, f };
    }
    let commits = t.round(&r).expect("commitments");
    let (s, mut refined) = t.refine(s, &commits).expect("refinements");
    let before = t.heard.len();
    enter(&mut t);
    if second {
        zeroed(&mut refined[ours[0]], k);
    }
    let f = t.flags(s, &refined);
    Line { t, before, f }
}
/// The quotient of the responses of two lines, less their masks with cheaters, on the first attempt that both have
/// flagged on unlike challenges.
pub fn quotient(a: &mut Line, b: &mut Line) -> Option<Vector> {
    let (f, g) = (a.f.as_ref().ok()?, b.f.as_ref().ok()?);
    let both = |j| Some((a.t.pick(f, j)?, b.t.pick(g, j)?)).filter(|x| x.0.c() != x.1.c());
    let (x, y) = (0..f.bits[0].len()).find_map(both)?;
    let i = victim(&a.t);
    let (z, w) = (a.t.bare(f, i, &x).ok()?, b.t.bare(g, i, &y).ok()?);
    a.t.share(&z, &x, &w, &y)
}

/// What a number of trials gave: pairs of responses on unlike challenges, true shares and forgeries.
#[derive(Default)]
pub struct Count {
    pub trials: usize,
    pub pairs: usize,
    pub shares: usize,
    pub keys: usize,
}
impl std::fmt::Display for Count {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let Count { trials, pairs, shares, keys } = self;
        write!(f, "{pairs} pairs of responses in {trials} trials, {shares} true shares, {keys} forgeries")
    }
}
/// Judges the quotient of each trial as the sum of the shares of the honest parties, and as their part of the key
/// beside the shares of the cheaters.
pub fn count(trials: usize, trial: impl Fn(usize) -> (Table, Option<Vector>) + Sync) -> Count {
    let judged = spread(trials, |n| {
        let (t, found) = trial(n);
        let z = found?;
        let mut truth = vec![[0; 256]; z.len()];
        ids(t.set)
            .into_iter()
            .filter(|&i| !t.cheats(i))
            .for_each(|i| add(&mut truth, &answer(&t.key.signer(i), t.set)));
        let truth = centred(&truth, t.key.modulus());
        Some((z == truth, t.forges(&t.with_cheaters(z, t.set))))
    });
    let all: Vec<_> = judged.into_iter().flatten().collect();
    let (shares, keys) = (all.iter().filter(|x| x.0).count(), all.iter().filter(|x| x.1).count());
    Count { trials, pairs: all.len(), shares, keys }
}

/// A table on a set whose first parties are honest, with the credit that the next Open brings to the price.
pub fn ready(key: &super::Key, name: &str, set: Parties, honest: usize) -> Table {
    let good: Parties = ids(set)[..honest].iter().map(|i| 1 << i).sum();
    let mut t = Table::seated(key, name, good, set ^ good);
    t.meet(set);
    let row = t.c.group().row().clone();
    t.earn((honest as u64 * row.price()).saturating_sub(row.attempts() as u64)).expect("credit");
    t
}
/// One copy of the process of the honest party: both lines are equal up to it.
pub fn copy(make: &dyn Fn(&str) -> Table, at: After, n: usize) -> (Table, Option<Vector>) {
    let name = format!("copy {at:?} {n}");
    let (mut a, mut b) = (line(make(&name), at, false, |_| ()), line(make(&name), at, true, |_| ()));
    assert!(a.t.heard[..a.before] == b.t.heard[..b.before], "equal up to the copy");
    let found = quotient(&mut a, &mut b);
    (a.t, found)
}
pub fn one_copy(make: &(dyn Fn(&str) -> Table + Sync), at: After, trials: usize) -> Count {
    count(trials, |n| copy(make, at, n))
}
/// No copy: the requests of the second line go to the one process, after those of the first. It gives the number of
/// these requests, and of the new replies.
pub fn no_copy(make: &dyn Fn(&str) -> Table, at: After) -> (usize, usize) {
    let (mut a, b) = (line(make("one"), at, false, |_| ()), line(make("one"), at, true, |_| ()));
    let (later, old) = (&b.t.heard[b.before..], a.t.heard.clone());
    let new =
        |x: &&(usize, Vec<u8>, Vec<u8>)| a.t.send(x.0, &x.1).is_ok_and(|y| old.iter().all(|z| z.2 != y));
    (later.len(), later.iter().filter(new).count())
}
/// Two processes on bytes of their own in place of a copy.
pub fn apart(make: &(dyn Fn(&str) -> Table + Sync), at: After, trials: usize) -> Count {
    count(trials, |n| {
        let (x, y) = (make(&format!("left {n}")), make(&format!("right {n}")));
        let (mut a, mut b) = (line(x, at, false, |_| ()), line(y, at, true, |_| ()));
        let found = quotient(&mut a, &mut b);
        (a.t, found)
    })
}
/// The copies at both points, then the controls with no copy and with processes on bytes of their own.
pub fn copies(make: &(dyn Fn(&str) -> Table + Sync), trials: usize) -> String {
    let (early, late) = (one_copy(make, After::Commit, trials), one_copy(make, After::Refine, trials));
    let (x, y) = (no_copy(make, After::Commit), no_copy(make, After::Refine));
    let (asked, new, apart) = (x.0 + y.0, x.1 + y.1, apart(make, After::Refine, trials));
    format!(
        "after Commit {early}; after Refine {late}; no copy {new} new replies to {asked} requests; apart {apart}"
    )
}
/// One copy after Commit beside a second honest signer. Its one process serves both lines in turn, or it is copied too.
pub fn beside_a_second(make: &(dyn Fn(&str) -> Table + Sync), copied: bool, trials: usize) -> Count {
    count(trials, |n| {
        let name = format!("second {n}");
        let mut a = line(make(&name), After::Commit, false, |_| ());
        let (first, l) = (ids(a.t.set)[0], ids(a.t.set)[1]);
        let lend = |from: &mut Table, to: &mut Table| {
            if !copied {
                (to.seats[l], to.sources[l]) = (from.seats[l].take(), from.sources[l].clone());
            }
        };
        let f = a.f.as_ref().expect("flags");
        let picks: Vec<_> = (0..f.bits[0].len()).map(|j| a.t.pick(f, j)).collect();
        let mut b = line(make(&name), After::Commit, true, |t| lend(&mut a.t, t));
        let g = b.f.as_ref().expect("flags");
        let both = picks.into_iter().flatten().find_map(|x| Some((b.t.pick(g, x.j)?, x)));
        let sum = |t: &mut Table, f: &Flags, x: &Pick| {
            let mut z = t.bare(f, first, x).expect("a response");
            add(&mut z, &t.bare(f, l, x).expect("a response"));
            z
        };
        let w = both.as_ref().map(|(y, _)| sum(&mut b.t, g, y));
        lend(&mut b.t, &mut a.t);
        let found = both.zip(w).and_then(|((y, x), w)| {
            let z = sum(&mut a.t, f, &x);
            a.t.share(&z, &x, &w, &y)
        });
        (a.t, found)
    })
}
