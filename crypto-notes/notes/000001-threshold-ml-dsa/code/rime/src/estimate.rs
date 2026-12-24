//! Share estimates, in suites 7 and 8 (accept bits first, keys from seeds): each pair of parties derives the same noisy sum of the pieces that both
//! hold, and a party's test and key check read its share less the weighted estimates, which is much shorter. Estimates,
//! their noise and what they leave are secret, and they are never sent or stored.
use crate::Abort;
use crate::Parties;
use crate::arith::Pair;
use crate::fips::Poly;
use crate::frame::h;
use crate::group::Group;
use crate::params::Row;
use crate::sets;
use crate::share::Share;
use crate::share::noisy_sum;
use crate::share::seeds_of;
use crate::wipe::Wiped;

/// The key of F that parties i and j share, which hashes the seeds of the pieces that both hold; at j = i, the
/// party's own key. All devices of a party derive the same keys.
fn pair_key(g: &Group, share: &Share, j: crate::Party) -> Wiped<crate::Key> {
    let i = share.i;
    let seeds = seeds_of(share, &sets::common(g.row.t, g.row.n, i, j));
    let mut frame = h(&g.row, b"pair").part(&g.sid).word((1 << (i - 1)) | (1 << (j - 1)));
    for m in 0..seeds.0.len() / 32 {
        frame = frame.part(&seeds.0[32 * m..32 * m + 32]);
    }
    frame.secret()
}
/// The own key and the pair keys of a share.
pub(crate) fn keys(g: &Group, share: &mut Share) {
    share.key = pair_key(g, share, share.i);
    for j in 1..g.row.n + 1 {
        if j != share.i {
            let key = pair_key(g, share, j);
            share.pairs.push((j, key));
        }
    }
}
/// The estimates of a share: one with each other party and one of its own, each where the row has such.
pub(crate) fn derive(g: &Group, share: &mut Share) -> Result<(), Abort> {
    let e = g.row.estimate;
    if e[0] != 0 {
        for m in 0..share.pairs.len() {
            let j = share.pairs[m].0;
            let x = noisy_sum(g, share, j, &share.pairs[m].1.0, &e[0..2])?;
            share.estimates.push((j, x));
        }
    }
    if e[4] != 0 {
        let x = noisy_sum(g, share, share.i, &share.key.0, &e[4..6])?;
        share.estimates.push((share.i, x));
    }
    Ok(())
}
fn add_poly(weight: i64, p: &Poly, acc: &mut [i64; 256]) {
    for i in 0..256 {
        acc[i] += weight * p[i] as i64;
    }
}
fn lessen_poly(acc: &[i64; 256], p: &mut Poly) {
    for i in 0..256 {
        p[i] -= (acc[i] >> 16) as i32;
    }
}
/// Takes the weighted sum of the estimates, in units of 2^-16 and rounded down, from x.
pub(crate) fn lessen(row: &Row, share: &Share, s: Parties, x: &mut Pair) {
    let level = row.level;
    let mut acc = Wiped::new(vec![[0i64; 256]; level.l + level.k]);
    for m in 0..share.estimates.len() {
        let j = ct::open(share.estimates[m].0);
        let weight = row.estimate[2 + usize::from(sets::has(s, j)) + 3 * usize::from(j == share.i)];
        let est = &share.estimates[m].1.0;
        for l in 0..level.l {
            add_poly(weight, &est.one[l], &mut acc.0[l]);
        }
        for l in 0..level.k {
            add_poly(weight, &est.two[l], &mut acc.0[level.l + l]);
        }
    }
    for l in 0..level.l {
        lessen_poly(&acc.0[l], &mut x.one[l]);
    }
    for l in 0..level.k {
        lessen_poly(&acc.0[level.l + l], &mut x.two[l]);
    }
}
