//! Lists of sets of parties.
use crate::Parties;
use crate::Party;
use crate::sets;

/// The set of the parties pick[a] + 1.
fn picked(pick: &[usize]) -> Parties {
    let mut s = 0u64;
    for a in 0..pick.len() {
        s |= 1 << pick[a];
    }
    s
}
/// One more than the last place that can still rise, or 0 if there is none.
fn rising(pick: &[usize], n: usize) -> usize {
    let mut a = pick.len();
    while a > 0 && pick[a - 1] == n - pick.len() + a - 1 {
        a -= 1;
    }
    a
}
/// Raises place a - 1 by one, and sets the places after it as low as they go.
fn raise(pick: &mut [usize], a: usize) {
    pick[a - 1] += 1;
    for b in a..pick.len() {
        pick[b] = pick[b - 1] + 1;
    }
}
/// All sets of count parties among 1..n, in rising order of their members: the first differs first in its least member.
/// It is the list of sets::all, in plain loops.
pub(crate) fn all(n: u16, count: u16) -> Vec<Parties> {
    let (n, count) = (usize::from(n), usize::from(count));
    let mut out = Vec::new();
    if count > n {
        return out;
    }
    let mut pick = vec![0; count];
    for a in 0..count {
        pick[a] = a;
    }
    let mut more = true;
    while more {
        out.push(picked(&pick));
        let a = rising(&pick, n);
        more = a != 0;
        if more {
            raise(&mut pick, a);
        }
    }
    out
}
/// Whether each set of the list has count parties in 1..n, with i among them.
pub(crate) fn quorums(count: u16, n: u16, list: &[Parties], i: Party) -> bool {
    let mut all = true;
    for a in 0..list.len() {
        all &= sets::quorum(count, n, list[a], i);
    }
    all
}
/// Whether the list holds s.
pub(crate) fn listed(list: &[Parties], s: Parties) -> bool {
    let mut found = false;
    for a in 0..list.len() {
        found |= list[a] == s;
    }
    found
}
/// The sets of the list that hold party i.
pub(crate) fn with(list: &[Parties], i: Party) -> Vec<Parties> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        if sets::has(list[a], i) {
            out.push(list[a]);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_list_is_that_of_sets() {
        for n in 0..13 {
            for count in 0..n + 2 {
                assert_eq!(all(n, count), sets::all(n, count));
            }
        }
        assert_eq!(all(64, 62), sets::all(64, 62));
        assert_eq!(all(4, 2), [0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100]);
    }
}
