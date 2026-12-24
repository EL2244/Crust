//! A party's share and rest for a signer set. The share splits each piece evenly among its holders in the set. The
//! rest subtracts a public combination of the party's group estimates, rounded on the share's grid, so that what is
//! subtracted depends on the estimates alone. Both are scaled by D = 2^grid L to be integral.
use crate::Parties;
use crate::Party;
use crate::params::Estimates;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::params::WEIGHT;
use crate::piece::Long;
use crate::piece::Vector;
use crate::piece::zero_long;
use crate::sets;
use crate::wipe::Wiped;
use mldsa::SignedPoly;

/// C(n, k) for small n.
fn choose(n: i64, k: i64) -> i64 {
    if k < 0 || k > n {
        return 0;
    }
    let mut out = 1;
    for j in 0..k {
        out = out * (n - j) / (j + 1);
    }
    out
}

/// The weight of a piece that k signers hold, i among them, in the combination of i's group estimates: each group of
/// the row's size inside the piece that holds i and a further members of the set weighs beta[a].
pub(crate) fn piece_weight(row: &Row, k: i64) -> i64 {
    match &row.estimates {
        Estimates::Every { size, beta } => weight(row.g() as i64, *size as i64, beta, k),
        Estimates::Family { .. } => 0,
    }
}

/// The same, for g holders of a piece and groups of s parties.
fn weight(g: i64, s: i64, beta: &[i64; 3], k: i64) -> i64 {
    let mut w = 0;
    for a in 0..s {
        w += beta[a as usize] * choose(k - 1, a) * choose(g - k, s - 1 - a);
    }
    w
}

/// The weight of a group's estimate that holds a further members of the signer set.
fn group_weight(row: &Row, a: usize) -> i64 {
    let Estimates::Every { beta, .. } = &row.estimates else { return 0 };
    beta[a]
}

/// The scale D = 2^grid L of shares and rests.
pub(crate) fn scale(row: &Row) -> i64 {
    row.lcm() << row.grid
}

/// Coefficients of a vector.
pub(crate) const SIZE: usize = 256 * (L + K);

/// For each held piece and each set of the list, the place of the piece's class among the sums of one polynomial.
fn places(g: usize, list: &[Parties], held: &[Parties]) -> Vec<usize> {
    let count = list.len();
    let mut place = vec![0usize; held.len() * count];
    for m in 0..held.len() {
        for b in 0..count {
            let k = (held[m] & list[b]).count_ones() as usize;
            let at = (b * g + k - 1) * 256;
            place[m * count + b] = at;
        }
    }
    place
}

/// Sets all values to zero.
fn clear(v: &mut [i64]) {
    for c in 0..v.len() {
        v[c] = 0;
    }
}

/// Adds the 256 values of pieces from place from on to those of sums from place at on.
#[inline(always)]
fn add_row(sums: &mut [i64], at: usize, pieces: &[i32], from: usize) {
    let (sum, piece) = (&mut sums[at..at + 256], &pieces[from..from + 256]);
    // A sum holds at most 2^20 pieces, each below 2^20 in size, so it cannot wrap; wrapping adds let the loop run on
    // vector lanes.
    for c in 0..256 {
        sum[c] = sum[c].wrapping_add(i64::from(piece[c]));
    }
}

/// Adds polynomial l of each held piece to the sum of its class in each of count sets.
fn add_rows(sums: &mut [i64], place: &[usize], count: usize, held: usize, pieces: &[i32], l: usize) {
    for m in 0..held {
        for b in 0..count {
            add_row(sums, place[m * count + b], pieces, SIZE * m + 256 * l);
        }
    }
}

/// Moves the count sums of polynomial l to their places.
fn move_rows(out: &mut [i64], sums: &[i64], count: usize, l: usize) {
    for bk in 0..count {
        out[bk * SIZE + 256 * l..bk * SIZE + 256 * (l + 1)].copy_from_slice(&sums[bk * 256..(bk + 1) * 256]);
    }
}

/// For each signer set of the list, the sums, for k = 1 to g, of the held pieces that k members of the set hold, each
/// of SIZE coefficients. held lists the holder sets of the pieces, and pieces holds their coefficients one piece after
/// the other. Each piece is read once for the whole list.
fn classes(row: &Row, list: &[Parties], held: &[Parties], pieces: &[i32]) -> Wiped<Vec<i64>> {
    let (g, count) = (kinds(row), list.len());
    let place = places(g, list, held);
    // One polynomial at a time, the sums of all sets and classes lie side by side, so that they stay in the cache
    // while the pieces stream past; then they move to their places.
    let mut out = Wiped::new(vec![0i64; count * g * SIZE]);
    let mut sums = Wiped::new(vec![0i64; count * g * 256]);
    for l in 0..L + K {
        clear(&mut sums.0);
        add_rows(&mut sums.0, &place, count, held.len(), pieces, l);
        move_rows(&mut out.0, &sums.0, count * g, l);
    }
    out
}

/// The scaled share and the scaled rest of party i in each signer set of the list. noises lists each of i's groups
/// with the noise of its estimate.
pub(crate) fn shares_and_rests(
    row: &Row,
    i: Party,
    list: &[Parties],
    held: &[Parties],
    pieces: &[i32],
    noises: &[(Parties, Wiped<Vector>)],
    residuals: &[i64],
) -> Vec<(Wiped<Long>, Wiped<Long>)> {
    let p = classes(row, list, held, pieces);
    let g = kinds(row);
    let mut out = Vec::with_capacity(list.len());
    for b in 0..list.len() {
        let class = &p.0[b * g * SIZE..(b + 1) * g * SIZE];
        out.push(from_classes(row, i, list[b], held, class, noises, residuals));
    }
    out
}

/// The same in one signer set.
pub(crate) fn share_and_rest(
    row: &Row,
    i: Party,
    s: Parties,
    held: &[Parties],
    pieces: &[i32],
    noises: &[(Parties, Wiped<Vector>)],
    residuals: &[i64],
) -> (Wiped<Long>, Wiped<Long>) {
    let p = classes(row, &[s], held, pieces);
    from_classes(row, i, s, held, &p.0, noises, residuals)
}

/// The scaled share and rest in the signer set s, from the sums of its classes.
fn from_classes(
    row: &Row,
    i: Party,
    s: Parties,
    held: &[Parties],
    class: &[i64],
    noises: &[(Parties, Wiped<Vector>)],
    residuals: &[i64],
) -> (Wiped<Long>, Wiped<Long>) {
    if residuals.is_empty() {
        finish(row, i, s, class, noises)
    } else {
        finish_family(row, s, held, class, residuals)
    }
}

/// The counts that a piece's holders in a signer set can take, 1 to min(g, T).
pub(crate) fn kinds(row: &Row) -> usize {
    usize::from(row.g().min(row.t))
}

/// Adds w times the vector of v from place at on to x. For pieces within the sampler's tails the class sums of the
/// rows here stay far below 2^32 in size, and the scales and weights below 2^22, so these sums stay far below 2^63;
/// a row of Row::groups would need about 2^31 held pieces to reach it. Wrapping operations let the loop run with no
/// test per step.
fn add_class(x: &mut [[i64; 256]], w: i64, v: &[i64], at: usize) {
    let class = &v[at..at + SIZE];
    for l in 0..L + K {
        for j in 0..256 {
            x[l][j] = x[l][j].wrapping_add(w.wrapping_mul(class[256 * l + j]));
        }
    }
}

/// Adds w times a noise to x.
fn add_noise(x: &mut [[i64; 256]], w: i64, noise: &[SignedPoly]) {
    for l in 0..L + K {
        for j in 0..256 {
            x[l][j] = x[l][j].wrapping_add(w.wrapping_mul(i64::from(noise[l][j])));
        }
    }
}

/// The scaled share, from the sums of the classes.
fn scaled_share(row: &Row, class: &[i64]) -> Wiped<Long> {
    let mut x = zero_long();
    for k in 1..kinds(row) + 1 {
        add_class(&mut x.0, row.lcm() / k as i64, class, (k - 1) * SIZE);
    }
    x
}

/// Adds w times the vector of v from place at on to acc.
fn add_wide(acc: &mut [i128], w: i64, v: &[i64], at: usize) {
    let y = &v[at..at + SIZE];
    for c in 0..SIZE {
        acc[c] += i128::from(w) * i128::from(y[c]);
    }
}

/// The scaled share and rest with group estimates: the rest subtracts, piece by piece with the share's weights,
/// each piece's mean given the party's own estimates, which residuals holds in units of 2^-fixed.
fn finish_family(
    row: &Row,
    s: Parties,
    held: &[Parties],
    class: &[i64],
    residuals: &[i64],
) -> (Wiped<Long>, Wiped<Long>) {
    match &row.estimates {
        Estimates::Family { fixed, .. } => less_means(row, *fixed, s, held, class, residuals),
        Estimates::Every { .. } => (zero_long(), zero_long()),
    }
}

/// The same, at the row's fixed point.
fn less_means(
    row: &Row,
    fixed: u32,
    s: Parties,
    held: &[Parties],
    class: &[i64],
    residuals: &[i64],
) -> (Wiped<Long>, Wiped<Long>) {
    let x = scaled_share(row, class);
    let mut acc = Wiped::new(vec![0i128; SIZE]);
    for m in 0..held.len() {
        add_wide(&mut acc.0, row.lcm() / (held[m] & s).count_ones() as i64, residuals, SIZE * m);
    }
    let mut rest = zero_long();
    for l in 0..L + K {
        for j in 0..256 {
            let mean = (acc.0[256 * l + j] + (1 << (fixed - 1))) >> fixed;
            let left = x.0[l][j] - mean as i64;
            rest.0[l][j] = left;
        }
    }
    (x, rest)
}

/// Adds the piece from place from on to the vector of out from place at on.
fn add_piece(out: &mut [i64], at: usize, pieces: &[i32], from: usize) {
    for c in 0..SIZE {
        out[at + c] += i64::from(pieces[from + c]);
    }
}

/// Writes the estimate of a group into out from place at on: its noise plus the pieces that all of it hold.
fn estimate(
    out: &mut [i64],
    at: usize,
    group: Parties,
    noise: &[SignedPoly],
    held: &[Parties],
    pieces: &[i32],
) {
    for c in 0..SIZE {
        out[at + c] = i64::from(noise[c / 256][c % 256]);
    }
    for m in 0..held.len() {
        if held[m] & group == group {
            add_piece(out, at, pieces, SIZE * m);
        }
    }
}

/// Writes into out, from place at on, the sum of the estimates under these weights.
fn mean(out: &mut [i64], at: usize, weights: &[i64], estimates: &[i64]) {
    let mut acc = Wiped::new(vec![0i128; SIZE]);
    for g in 0..weights.len() {
        add_wide(&mut acc.0, weights[g], estimates, g * SIZE);
    }
    for c in 0..SIZE {
        out[at + c] = acc.0[c] as i64;
    }
}

/// The mean of each held piece given the party's own estimates, in units of 2^-fixed: with h_G the estimate of group
/// G (the sum of the pieces that all of G hold, plus its noise), it is the sum over G of the weight of G times h_G.
pub(crate) fn residuals(
    held: &[Parties],
    pieces: &[i32],
    noises: &[(Parties, Wiped<Vector>)],
    weights: &[i64],
) -> Wiped<Vec<i64>> {
    let (np, ng) = (held.len(), noises.len());
    let mut estimates = Wiped::new(vec![0i64; ng * SIZE]);
    for g in 0..ng {
        estimate(&mut estimates.0, g * SIZE, noises[g].0, &noises[g].1.0, held, pieces);
    }
    let mut out = Wiped::new(vec![0i64; np * SIZE]);
    for m in 0..np {
        mean(&mut out.0, SIZE * m, &weights[m * ng..(m + 1) * ng], &estimates.0);
    }
    out
}

/// The scaled share of party i in the signer set s, and its scaled rest, from the sums of its classes of pieces.
pub(crate) fn finish(
    row: &Row,
    i: Party,
    s: Parties,
    p: &[i64],
    noises: &[(Parties, Wiped<Vector>)],
) -> (Wiped<Long>, Wiped<Long>) {
    let (lcm, x, mut acc) = (row.lcm(), scaled_share(row, p), zero_long());
    for k in 1..kinds(row) + 1 {
        add_class(&mut acc.0, piece_weight(row, k as i64), p, (k - 1) * SIZE);
    }
    for m in 0..noises.len() {
        let a = sets::size(noises[m].0 & s & !sets::one(i));
        add_noise(&mut acc.0, group_weight(row, a), &noises[m].1.0);
    }
    let mut rest = zero_long();
    for l in 0..L + K {
        for j in 0..256 {
            let cut = (lcm * acc.0[l][j] + (1 << (WEIGHT - 1))) >> WEIGHT;
            let left = x.0[l][j] - cut;
            rest.0[l][j] = left;
        }
    }
    (x, rest)
}
