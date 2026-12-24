//! Parties and sets of parties. Party i, from 1 to 64, is bit i - 1 of a set. Each list rises.
use crate::Parties;
use crate::Party;

/// Whether party i is in s. A number outside 1..64 is in no set.
pub(crate) fn has(s: Parties, i: Party) -> bool {
    i != 0 && i <= 64 && (s >> (i - 1)) & 1 == 1
}
/// The set that holds party i alone.
pub(crate) fn one(i: Party) -> Parties {
    1 << (i - 1)
}
/// The number of parties in s.
pub(crate) fn size(s: Parties) -> usize {
    let mut count = 0;
    for b in 0..64 {
        count += ((s >> b) & 1) as usize;
    }
    count
}
/// The members of s.
pub(crate) fn members(s: Parties) -> Vec<Party> {
    let mut out = Vec::new();
    for i in 1..65 {
        if has(s, i) {
            out.push(i);
        }
    }
    out
}
/// The number of members of s below i.
pub(crate) fn place(s: Parties, i: Party) -> usize {
    let mut count = 0;
    for j in 1..i {
        if has(s, j) {
            count += 1;
        }
    }
    count
}
/// All sets of count parties among 1..n, in rising order of their members: the first differs first in its least member.
pub(crate) fn all(n: u16, count: u16) -> Vec<Parties> {
    let (n, count) = (usize::from(n), usize::from(count));
    let mut out = Vec::new();
    if count > n {
        return out;
    }
    let mut pick: Vec<usize> = (0..count).collect();
    loop {
        let mut s = 0u64;
        for a in 0..count {
            s |= 1 << pick[a];
        }
        out.push(s);
        // The last place that can still rise, if any.
        let mut a = count;
        while a > 0 && pick[a - 1] == n - count + a - 1 {
            a -= 1;
        }
        if a == 0 {
            return out;
        }
        pick[a - 1] += 1;
        for b in a..count {
            pick[b] = pick[b - 1] + 1;
        }
    }
}
/// The sets of the list that hold all of g.
pub(crate) fn holding(list: &[Parties], g: Parties) -> Vec<usize> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        if list[a] & g == g {
            out.push(a);
        }
    }
    out
}
/// Whether s has count parties in 1..n, with i among them.
pub(crate) fn quorum(count: u16, n: u16, s: Parties, i: Party) -> bool {
    size(s) == usize::from(count) && place(s, n + 1) == usize::from(count) && has(s, i)
}
