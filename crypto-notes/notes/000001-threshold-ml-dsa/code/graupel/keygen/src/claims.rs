//! The claims of rounds 27 to 29, which tie the rows, t and the dealt shares to the secrets under the MAC.
//!
//! A claim gives weights modulo a prime on the values of the long row. The engine computes modulo another prime, so
//! each weight is cut into balanced ternary digits, and the parties open the short sum for each digit under a mask.
use graupel::fips::{LEN_K, LEN_L, Q};
use graupel::hash::{Digest, matrix};
use graupel::sharing::lagrange;
use graupel::table::SEED;
use graupel::wire;
use graupel_fhe::adjoint::{Adjoint, Weights};
use graupel_fhe::dealer::residues;
use graupel_fhe::opening::{LIMBS, PRIMES};
use graupel_fhe::table::{Row, RowKind};
use moulin_core::field::{F3, Fp};
use moulin_core::secret::Secret;

use crate::draws::places::{
    A, BARE_GAMMA, BARE_M, DIGITS, G, G_OK, GAMMA, GROUPS, LONG_GROUPS, MAIN, OK, OPENING, PROJECTION, S,
    SECRETS, SK, SK2,
};
use crate::ext;
use crate::hash::claim_weights;
use crate::layout::LONG_MASKS;
use crate::parallel::spread;
use crate::projection::{HIGH, Projection};
use crate::upload::{Claim, GAMMA_WEIGHT, half, narrow, rows_in_order, widen};

/// The place of the first bare mask in the long row.
pub const BARE_AT: usize = SECRETS + 2;
/// The values of a coin.
pub const COIN: usize = 12;
/// The claims on t, the claims on shares at each prime of Q, and the primes that the tie needs.
const ON_T: usize = 6;
const ON_SHARES_EACH: usize = 10;
const TIE_PRIMES: usize = 3;
/// All claims on shares.
pub const ON_SHARES: usize = LIMBS * ON_SHARES_EACH;
/// Digits are read five at a time, as numbers below 3^5, and no weight has more than twenty.
const RUN: usize = 5;
const RUN_VALUES: usize = 243;
const RUNS: usize = 4;
const ROW: usize = 256;

/// The numbers from 1 to count, which is at most 128.
pub fn numbers(count: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(count % 256);
    for i in 0..count as u8 {
        out.push(i + 1);
    }
    out
}

/// The primes of the table, in the order of the row that holds them all.
fn primes(rows: &[Row]) -> Vec<u64> {
    let mut r = 0;
    while !matches!(rows[r].kind, RowKind::Relinearize) {
        r += 1;
    }
    rows[r].primes.clone()
}

/// The least d with 3^d at or above p.
fn digits(p: u64) -> usize {
    let (mut d, mut power) = (0, 1);
    while power < p {
        (d, power) = (d + 1, 3 * power);
    }
    d
}

fn on_rows(p: u64) -> usize {
    if p < 1 << 27 { 6 } else { 5 }
}

/// Appends count claims at a prime.
fn add(out: &mut Vec<Claim>, prime: u64, count: usize, on_shares: bool) {
    let claim = Claim { prime, digits: digits(prime), on_shares };
    for _ in 0..count {
        out.push(claim);
    }
}

/// All claims in order: on rows prime by prime, on t, and on shares prime by prime.
pub fn claims() -> Vec<Claim> {
    let (mut out, chain) = (Vec::new(), primes(&rows_in_order()));
    for i in 0..chain.len() {
        add(&mut out, chain[i], on_rows(chain[i]), false);
    }
    add(&mut out, Q, ON_T, false);
    for i in 0..LIMBS {
        add(&mut out, PRIMES[i], ON_SHARES_EACH, true);
    }
    out
}

/// The count of digits of each claim.
pub fn digit_counts() -> Vec<usize> {
    let (all, mut out) = (claims(), Vec::new());
    for c in 0..all.len() {
        out.push(all[c].digits);
    }
    out
}

/// The count of digits of these claims together.
fn digits_of(claims: &[Claim]) -> usize {
    let mut sum = 0;
    for c in 0..claims.len() {
        sum += claims[c].digits;
    }
    sum
}

/// The group of each row in the table's order, with the quarter that a row of the small ring fills. Groups follow the
/// table, but for the three seed rows, whose groups come last.
pub fn groups() -> Vec<[usize; 2]> {
    let (rows, mut out, mut filled) = (rows_in_order(), Vec::new(), 0);
    for r in 0..rows.len() {
        let seed = matches!(rows[r].kind, RowKind::Seed);
        out.push(group(seed, rows[r].number, filled));
        filled += if seed { 0 } else { rows[r].count };
    }
    out
}

/// The group and quarter of a seed row with this number, or of another row after rows with this many values.
fn group(seed: bool, number: usize, filled: usize) -> [usize; 2] {
    if seed { [LONG_GROUPS + number, 0] } else { [filled / MAIN, filled % MAIN / OPENING] }
}

/// The public values of rounds 23 to 32, as far as they are known.
pub struct Public {
    /// The session's identifier.
    pub sid: Digest,
    /// The coins omega_1 to omega_4 in a row.
    pub omega: Vec<Fp>,
    /// The seed of A.
    pub rho: [u8; 32],
    /// The table's bytes.
    pub table: Vec<u8>,
    /// The vector t.
    pub t: Vec<u32>,
    /// The summed projections of the 55 groups.
    pub projected: Vec<i128>,
}

impl Public {
    /// Coin number k from 0.
    pub fn coin(&self, k: usize) -> &[Fp] {
        &self.omega[COIN * k..COIN * (k + 1)]
    }
}

fn times(a: u64, b: u64, p: u64) -> u64 {
    a * b % p
}

fn dot(a: &[u64], b: &[u64], p: u64) -> u64 {
    let mut sum = 0;
    for i in 0..a.len() {
        sum = (sum + a[i] * b[i]) % p;
    }
    sum
}

/// The residues of public integers.
fn reduced(x: &[i64], p: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push(x[i].rem_euclid(p as i64) as u64);
    }
    out
}

/// The same for projections, each below 2^50 in size.
fn reduced_wide(x: &[i128], p: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(x.len());
    for i in 0..x.len() {
        out.push((x[i] as i64).rem_euclid(p as i64) as u64);
    }
    out
}

/// Both halves of a row at a prime, or nothing. The box makes an empty entry one word, with no old bytes of the stack.
type Halves = Option<Box<[Vec<u32>; 2]>>;

/// The halves of a row at the prime p, if the bytes hold its limb at that prime, and else those found so far.
fn limb(found: Halves, bytes: &[u8], seed: &[u8], row: &Row, prime: u64, p: u64) -> Halves {
    if prime != p {
        return found;
    }
    match wire::read(bytes, row.count, p) {
        Ok(c0) => Some(Box::new([narrow(&c0), narrow(&half(seed, row, p))])),
        Err(_) => panic!("the party wrote the table"),
    }
}

/// Both halves of each row at a prime, or nothing for a row that does not hold it.
fn limbs(table: &[u8], rows: &[Row], p: u64) -> Vec<Halves> {
    let (mut out, mut at) = (Vec::with_capacity(rows.len()), SEED);
    for r in 0..rows.len() {
        let mut halves = None;
        for i in 0..rows[r].primes.len() {
            let end = at + wire::length(rows[r].count, rows[r].primes[i]);
            halves = limb(halves, &table[at..end], &table[..SEED], &rows[r], rows[r].primes[i], p);
            at = end;
        }
        out.push(halves);
    }
    out
}

/// Whether each group, and then the tie, holds the prime p.
fn held(groups: &[[usize; 2]], halves: &[Halves], p: u64) -> Vec<bool> {
    let mut held = vec![false; GROUPS + 1];
    for r in 0..groups.len() {
        held[groups[r][0]] |= halves[r].is_some();
    }
    for i in 0..TIE_PRIMES {
        held[GROUPS] |= PRIMES[i] == p;
    }
    held
}

fn count(held: &[bool]) -> usize {
    let mut count = 0;
    for b in 0..held.len() {
        count += held[b] as usize;
    }
    count
}

/// The drawn weights in turn at the groups that hold the prime, and 0 at the others.
fn spaced(held: &[bool], drawn: &[u64]) -> Vec<u64> {
    let (mut alpha, mut next) = (Vec::with_capacity(held.len()), 0);
    for b in 0..held.len() {
        alpha.push(if held[b] { drawn[next] } else { 0 });
        next += held[b] as usize;
    }
    alpha
}

/// The weights of a claim on rows on the secrets and on Gamma, where tie is the weight of the tie.
fn on_secrets(pulled: &Weights, eta: &[u64], tie: u64, p: u64) -> Vec<u64> {
    let mut weights = vec![0; LONG_MASKS];
    weights[SK].copy_from_slice(&pulled.main);
    weights[SK2].copy_from_slice(&pulled.square);
    weights[OK].copy_from_slice(&pulled.opening);
    weights[G].copy_from_slice(&pulled.lock_keys);
    weights[G_OK].copy_from_slice(&pulled.lock_products);
    weights[S].copy_from_slice(&pulled.signing);
    for k in 0..GAMMA {
        let tie = times(tie, eta[k], p);
        let on_gamma = (pulled.gamma[k] + times(tie, (1 << 24) % p, p)) % p;
        let on_a = (p - times(tie, GAMMA_WEIGHT[(k > 0) as usize] as u64 % p, p)) % p;
        weights[BARE_AT + BARE_GAMMA.start + k] = on_gamma;
        weights[A.start + k] = on_a;
    }
    weights
}

/// Sets the weights on the projection masks.
fn on_masks(weights: &mut [u64], alpha: &[u64], beta: &[u64], p: u64) {
    let (first, high) = (BARE_AT + BARE_M.start, BARE_AT + BARE_M.end - PROJECTION);
    for i in 0..(GROUPS + 1) * PROJECTION {
        weights[first + i] = times(alpha[i / PROJECTION], beta[i % PROJECTION], p);
    }
    for k in 0..PROJECTION {
        weights[high + k] = times(weights[high - PROJECTION + k], HIGH as u64, p);
    }
}

/// What the claims read beside the public values of a run.
struct Tables {
    all: Vec<Claim>,
    /// The first claim of each stretch at one prime (a prime of Q has two), and then the count of claims.
    starts: Vec<usize>,
    rows: Vec<Row>,
    groups: Vec<[usize; 2]>,
    adjoint: Adjoint,
    columns: Vec<[[u32; ROW]; LEN_K / ROW]>,
}

impl Tables {
    fn new(rho: &[u8; 32]) -> Self {
        let (all, mut starts, mut last) = (claims(), Vec::new(), 0);
        for c in 0..all.len() {
            if all[c].prime != last {
                starts.push(c);
            }
            last = all[c].prime;
        }
        starts.push(all.len());
        let (rows, groups, adjoint) = (rows_in_order(), groups(), ext::adjoint());
        Self { all, starts, rows, groups, adjoint, columns: columns(rho) }
    }

    /// The halves of the rows at the prime of claim c, if it is a claim on rows.
    fn halves(&self, public: &Public, c: usize) -> Vec<Halves> {
        if c < self.all.len() - ON_SHARES - ON_T {
            limbs(&public.table, &self.rows, self.all[c].prime)
        } else {
            Vec::new()
        }
    }

    /// One claim on rows: the sum over the groups b at this prime of alpha_b <beta, Pi E_b + m_b> is the sum of alpha_b
    /// <beta, pr_b>. It gives the weights and the total.
    fn on_rows(&self, public: &Public, pi: &Projection, halves: &[Halves], c: usize) -> (Vec<u64>, u64) {
        let p = self.all[c].prime;
        let held = held(&self.groups, halves, p);
        let count = count(&held);
        let drawn = claim_weights(&public.sid, public.coin(2), c, count + PROJECTION, p);
        let (alpha, beta) = (spaced(&held, &drawn), &drawn[count..]);
        let eta = reduced(&pi.transposed(beta, MAIN), p);
        let pulled = ext::pull_back(&self.adjoint, p, &eta, &self.rows, &self.groups, halves, &alpha);
        let mut weights = on_secrets(&pulled, &eta, alpha[GROUPS], p);
        on_masks(&mut weights, &alpha, beta, p);
        let mut total = p - pulled.constant;
        for b in 0..GROUPS + 1 {
            let projected = reduced_wide(&public.projected[b * PROJECTION..(b + 1) * PROJECTION], p);
            total += times(alpha[b], dot(beta, &projected, p), p);
        }
        (weights, total % p)
    }

    /// The weights of claim c on the values of the long row, and its total, or 0 for a claim on shares.
    fn drawn(&self, public: &Public, pi: &Projection, halves: &[Halves], c: usize) -> (Vec<u64>, u64) {
        let on_shares_from = self.all.len() - ON_SHARES;
        if c < on_shares_from - ON_T {
            self.on_rows(public, pi, halves, c)
        } else if c < on_shares_from {
            on_t(public, &self.columns, c)
        } else {
            let (mut weights, k) = (vec![0; LONG_MASKS], c - on_shares_from);
            weights[OK].copy_from_slice(&on_shares(&public.sid, public.coin(2), on_shares_from, k).0);
            (weights, 0)
        }
    }

    /// The shares of the sums <v_k, z> of the claims of stretch number j, and their totals.
    fn sums(&self, public: &Public, pi: &Projection, values: &[Fp], j: usize) -> (Secret<Vec<Fp>>, Vec<u64>) {
        let (mut sums, mut totals) = (Secret::new(Vec::with_capacity(DIGITS)), Vec::new());
        let halves = self.halves(public, self.starts[j]);
        for c in self.starts[j]..self.starts[j + 1] {
            let (weights, total) = self.drawn(public, pi, &halves, c);
            sums.extend_from_slice(&Secret::new(digit_sums(self.all[c], &weights, values)));
            totals.push(total);
        }
        (sums, totals)
    }

    /// What the claims of stretch j add to the factor of each mask, under these weights on all digit sums.
    fn factors(&self, public: &Public, pi: &Projection, forms: &[F3], j: usize) -> Vec<F3> {
        let (mut sums, mut first) = (vec![F3::ZERO; LONG_MASKS], digits_of(&self.all[..self.starts[j]]));
        let halves = self.halves(public, self.starts[j]);
        for c in self.starts[j]..self.starts[j + 1] {
            let (claim, weights) = (self.all[c], self.drawn(public, pi, &halves, c).0);
            add_factors(claim, &weights, &forms[first..first + claim.digits], &mut sums);
            first += claim.digits;
        }
        sums
    }
}

/// The shares of the sums <v_k, z> and the totals, for each stretch of claims at one prime in turn.
pub fn all_sums(public: &Public, pi: &Projection, values: &[Fp]) -> Vec<(Secret<Vec<Fp>>, Vec<u64>)> {
    let tables = Tables::new(&public.rho);
    spread!(tables.starts.len() - 1, |j| tables.sums(public, pi, values, j))
}

/// What each stretch of claims at one prime adds to the factors of the masks.
pub fn all_factors(public: &Public, pi: &Projection, forms: &[F3]) -> Vec<Vec<F3>> {
    let tables = Tables::new(&public.rho);
    spread!(tables.starts.len() - 1, |j| tables.factors(public, pi, forms, j))
}

/// The entries of A by coefficient, column after column.
fn columns(rho: &[u8; 32]) -> Vec<[[u32; ROW]; LEN_K / ROW]> {
    let (a, mut out) = (matrix(rho), Vec::new());
    for column in 0..LEN_L / ROW {
        let (mut unit, mut image) = ([[0; ROW]; LEN_L / ROW], [[0; ROW]; LEN_K / ROW]);
        unit[column][0] = 1;
        a.times(&unit, &mut image);
        out.push(image);
    }
    out
}

/// Coefficient i of an entry times X^j, or q for 0.
fn shifted(entry: &[u32; ROW], i: usize, j: usize) -> u64 {
    if i >= j { entry[i - j] as u64 } else { Q - entry[ROW + i - j] as u64 }
}

/// One claim on t: <beta, [A | I] s> is <beta, t> modulo q.
fn on_t(public: &Public, columns: &[[[u32; ROW]; LEN_K / ROW]], c: usize) -> (Vec<u64>, u64) {
    let beta = claim_weights(&public.sid, public.coin(2), c, LEN_K, Q);
    let mut weights = vec![0; LONG_MASKS];
    for at in 0..LEN_L {
        let mut sum = 0;
        // Each product is below 2^46, so the sum of 1,536 fits a word.
        for ri in 0..LEN_K {
            sum += beta[ri] * shifted(&columns[at / ROW][ri / ROW], ri % ROW, at % ROW);
        }
        sum %= Q;
        weights[S.start + at] = sum;
    }
    weights[S.start + LEN_L..S.end].copy_from_slice(&beta);
    (weights, dot(&beta, &widen(&public.t), Q))
}

/// The weights on ok of claim number k on shares, with its prime's place in Q.
fn on_shares(sid: &Digest, coin: &[Fp], first: usize, k: usize) -> (Vec<u64>, usize) {
    let limb = k / ON_SHARES_EACH;
    (claim_weights(sid, coin, first + k, OPENING, PRIMES[limb]).to_vec(), limb)
}

/// A weight centred and raised by (3^d - 1)/2, whose digits in base 3 are the balanced digits plus 1.
fn raised(weight: u64, claim: Claim) -> u32 {
    let half = (3i64.pow(claim.digits as u32) as u64 - 1) / 2;
    (if weight > claim.prime / 2 { half + weight - claim.prime } else { half + weight }) as u32
}

/// Balanced digit k of a weight, from the run of five raised digits that holds it.
fn digit(run: usize, k: usize) -> i64 {
    (run / 3i64.pow((k % RUN) as u32) as usize % 3) as i64 - 1
}

/// Adds a value at the places that the runs of digits of its weight name, unless the weight is 0.
fn add_value(sums: &mut [u64], weight: u64, claim: Claim, value: Fp) {
    if weight != 0 {
        let mut rest = raised(weight, claim) as usize;
        for run in 0..RUNS {
            let at = run * RUN_VALUES + rest % RUN_VALUES;
            sums[at] = sums[at].wrapping_add(value.value());
            rest /= RUN_VALUES;
        }
    }
}

/// This party's shares of the sums <v_k, z> of a claim. Values with the same run of digits are summed first, in
/// places that the public weights name. A value is below 2^44, so a sum of 256,974 stays below 2^62.
pub fn digit_sums(claim: Claim, weights: &[u64], values: &[Fp]) -> Vec<Fp> {
    let mut sums = zeroize::Zeroizing::new(vec![0u64; RUNS * RUN_VALUES]);
    for i in 0..weights.len() {
        add_value(&mut sums, weights[i], claim, values[i]);
    }
    let mut out = vec![Fp::ZERO; claim.digits];
    for k in 0..claim.digits {
        for v in 0..RUN_VALUES {
            out[k] = out[k] + Fp::reduce(sums[k / RUN * RUN_VALUES + v]) * Fp::from_i64(digit(v, k));
        }
    }
    out
}

/// A factor plus the sums at the places that the runs of digits of a weight name, unless the weight is 0.
fn add_factor(mut factor: F3, weight: u64, claim: Claim, sums: &[F3]) -> F3 {
    if weight != 0 {
        let mut rest = raised(weight, claim) as usize;
        for run in 0..RUNS {
            factor = factor + sums[run * RUN_VALUES + rest % RUN_VALUES];
            rest /= RUN_VALUES;
        }
    }
    factor
}

/// Adds to each mask's factor the sum over the claim's digits of the form's weight times the digit.
pub fn add_factors(claim: Claim, weights: &[u64], forms: &[F3], factors: &mut [F3]) {
    let mut sums = vec![F3::ZERO; RUNS * RUN_VALUES];
    for k in 0..claim.digits {
        for v in 0..RUN_VALUES {
            let at = k / RUN * RUN_VALUES + v;
            sums[at] = sums[at] + forms[k].scale(Fp::from_i64(digit(v, k)));
        }
    }
    for i in 0..weights.len() {
        factors[i] = add_factor(factors[i], weights[i], claim, &sums);
    }
}

/// The sum of 3^k J_k modulo the claim's prime, on centred values.
fn joined(claim: Claim, sums: &[Fp]) -> u64 {
    let (p, mut x) = (claim.prime, 0);
    for k in 0..sums.len() {
        x = (3 * x + sums[sums.len() - 1 - k].centred().rem_euclid(p as i64) as u64) % p;
    }
    x
}

/// K4: each opened digit sum is short, and those of a claim with a total join to it.
pub fn digit_sums_hold(opened: &[Fp], totals: &[u64], uploaders: usize) -> bool {
    let (bound, mut holds) = ((183 * uploaders as i128) << 70, true);
    for k in 0..opened.len() {
        let j = opened[k].centred() as i128;
        holds = holds && j * j <= bound;
    }
    let (all, mut at) = (claims(), 0);
    for c in 0..all.len() {
        let end = at + all[c].digits;
        holds = holds && (all[c].on_shares || joined(all[c], &opened[at..end]) == totals[c]);
        at = end;
    }
    holds
}

/// The values y that a party lists, from its sum of points: 15,360 values on ok and then one for each claim, limb
/// after limb. The factors are below 2^28, so a residue and 32 products sum below 2^62.
pub fn listed(sid: &Digest, coin: &[Fp], points: &[u32]) -> Vec<u64> {
    ct::wiped!(1 << 14, {
        let (first, mut out) = (claims().len() - ON_SHARES, Vec::with_capacity(ON_SHARES));
        for k in 0..ON_SHARES {
            let (beta, limb) = on_shares(sid, coin, first, k);
            let point = &points[limb * (OPENING + ON_SHARES)..(limb + 1) * (OPENING + ON_SHARES)];
            let mut sum = point[OPENING + k] as u64;
            for run in 0..OPENING / 32 {
                for i in 32 * run..32 * (run + 1) {
                    sum = sum.wrapping_add(beta[i].wrapping_mul(point[i] as u64));
                }
                sum = residues(&[sum as i64], PRIMES[limb])[0] as u64;
            }
            out.push(sum);
        }
        out
    })
}

/// The Lagrange weights of these points in the value at x.
pub fn weights_at(points: &[u8], x: usize) -> Vec<[u64; LIMBS]> {
    let mut out = Vec::with_capacity(points.len());
    for i in 0..points.len() {
        out.push(lagrange(points, x as u8, points[i]));
    }
    out
}

/// Whether the polynomials through the lists of the parties at these first points take the values due at x.
fn fit_at(points: &[u8], x: usize, lists: &[u64], due: &[u64]) -> bool {
    let (weights, mut holds) = (weights_at(points, x), true);
    for k in 0..ON_SHARES {
        let (limb, mut value) = (k / ON_SHARES_EACH, 0);
        for i in 0..points.len() {
            value = (value + weights[i][limb] * lists[i * ON_SHARES + k]) % PRIMES[limb];
        }
        holds = holds && value == due[k];
    }
    holds
}

/// K5: for each claim on shares, the value at 0 that the digit sums give and the listed values of all parties lie on
/// one polynomial of degree below T. lists holds each party's 60 values in turn.
pub fn shares_fit(
    sid: &Digest,
    coin: &[Fp],
    sums: &[Fp],
    opened_ok: &[i64],
    lists: &[u64],
    threshold: usize,
) -> bool {
    let (all, parties, points) = (claims(), lists.len() / ON_SHARES, numbers(threshold));
    let first = all.len() - ON_SHARES;
    let (mut at, mut due) = (sums.len() - digits_of(&all[first..]), Vec::with_capacity(ON_SHARES));
    for k in 0..ON_SHARES {
        let (claim, beta) = (all[first + k], on_shares(sid, coin, first, k).0);
        let opened = dot(&beta, &reduced(opened_ok, claim.prime), claim.prime);
        due.push((joined(claim, &sums[at..at + claim.digits]) + claim.prime - opened) % claim.prime);
        at += claim.digits;
    }
    let mut holds = fit_at(&points, 0, lists, &due);
    for x in threshold..parties {
        holds = holds && fit_at(&points, x + 1, lists, &lists[x * ON_SHARES..(x + 1) * ON_SHARES]);
    }
    holds
}

#[cfg(test)]
mod tests;
