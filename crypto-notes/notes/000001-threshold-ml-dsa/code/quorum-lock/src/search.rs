//! The search for T true rows. It reads only who rejects whom, so it lists the sets to test before any test.
use crate::MAX_N;

/// A set of parties, by index. Places from N on are not read.
pub type Set = [bool; MAX_N];

/// The number of members among the first n places.
pub fn size(w: &Set, n: usize) -> usize {
    let mut count = 0;
    for x in 0..n {
        if w[x] {
            count += 1;
        }
    }
    count
}

/// The first t members.
pub fn first(w: &Set, n: usize, t: usize) -> Set {
    let mut out = [false; MAX_N];
    let mut count = 0;
    for x in 0..n {
        if w[x] && count < t {
            out[x] = true;
            count += 1;
        }
    }
    out
}

/// The members that reject u. The entry rej[x][u] says that x rejects u, and N is the length of rej.
fn rejecters(rej: &[Set], w: &Set, u: usize) -> Set {
    let mut out = [false; MAX_N];
    for x in 0..rej.len() {
        out[x] = w[x] && rej[x][u];
    }
    out
}

/// The members that conflict with u.
fn conflicts(rej: &[Set], w: &Set, u: usize) -> Set {
    let mut out = [false; MAX_N];
    for x in 0..rej.len() {
        out[x] = w[x] && (rej[x][u] || rej[u][x]);
    }
    out
}

/// The members of w outside v.
fn without(w: &Set, v: &Set, n: usize) -> Set {
    let mut out = [false; MAX_N];
    for x in 0..n {
        out[x] = w[x] && !v[x];
    }
    out
}

/// Whether u is a member that rejects itself or has more than |W| - T conflicts, where |W| = all is at least T.
fn removable(rej: &[Set], w: &Set, all: usize, t: usize, u: usize) -> bool {
    all >= t && w[u] && (rej[u][u] || all < t + size(&conflicts(rej, w, u), rej.len()))
}

/// The first member that trimming may remove, or N.
fn next_removable(rej: &[Set], w: &Set, t: usize) -> usize {
    let all = size(w, rej.len());
    let mut u = 0;
    while u < rej.len() && !removable(rej, w, all, t, u) {
        u += 1;
    }
    u
}

fn trim(rej: &[Set], mut w: Set, t: usize) -> Set {
    let mut u = next_removable(rej, &w, t);
    while u < rej.len() {
        w[u] = false;
        u = next_removable(rej, &w, t);
    }
    w
}

/// Whether u is a member with rho or more rejecters, where |W| = all is at least T.
fn suspect(rej: &[Set], w: &Set, all: usize, t: usize, rho: usize, u: usize) -> bool {
    all >= t && w[u] && size(&rejecters(rej, w, u), rej.len()) >= rho
}

/// The first such member, or N.
fn next_suspect(rej: &[Set], w: &Set, t: usize, rho: usize) -> usize {
    let all = size(w, rej.len());
    let mut u = 0;
    while u < rej.len() && !suspect(rej, w, all, t, rho, u) {
        u += 1;
    }
    u
}

/// Whether x rejects the row of a member.
fn accuses(rej: &[Set], w: &Set, x: usize) -> bool {
    let mut any = false;
    for j in 0..rej.len() {
        any = any || (w[j] && rej[x][j]);
    }
    any
}

/// Sets aside the members that reject a row of w, and lists T of the others if that many are left.
fn finish(rej: &[Set], w: &Set, t: usize, sets: &mut Vec<Set>) {
    let mut rest = [false; MAX_N];
    for x in 0..rej.len() {
        rest[x] = w[x] && !accuses(rej, w, x);
    }
    if size(&rest, rej.len()) >= t {
        sets.push(first(&rest, rej.len(), t));
    }
}

/// The sets to test, in order, after a first test on the voters w0 has failed. The entry rej[x][u] says that x
/// rejects u, for at most MAX_N parties.
pub fn plan(rej: &[Set], w0: &Set, t: usize, rho: usize) -> Vec<Set> {
    let mut sets = Vec::new();
    let mut w = trim(rej, *w0, t);
    let mut u = next_suspect(rej, &w, t, rho);
    while u < rej.len() {
        let if_honest = trim(rej, without(&w, &conflicts(rej, &w, u), rej.len()), t);
        finish(rej, &if_honest, t, &mut sets);
        w[u] = false;
        w = trim(rej, w, t);
        u = next_suspect(rej, &w, t, rho);
    }
    finish(rej, &w, t, &mut sets);
    sets
}
