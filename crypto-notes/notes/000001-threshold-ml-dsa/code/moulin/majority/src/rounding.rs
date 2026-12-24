//! From P to q. Before the nonce exists, 2f + 1 parties round additive shares of a uniform mask from Z_P to Z_q, each
//! with a secret dither. The coordinator then draws some of these candidates for an audit, and the others serve attempts.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Q, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::gauss::sample;
use moulin_core::gauss::widths::{Gaussian, honest_majority_share};
use moulin_core::hash::{Digest, Stream, g, g_under};
use moulin_core::lift::round_to_q;
use moulin_core::pack::{Vector, read_into};
use moulin_core::params::Params;
use moulin_core::secret::Secret;
use moulin_core::shamir::Fit;

use crate::channel::{COMMITMENT, Channel, Entry, Message, empty, entry};
use crate::committee::{KEY, Task};
use crate::group::Group;
use crate::suite::{AUDIT, DITHER, FIELD_PAD, ROUND_PAD, SEED};
use crate::wire::{Cut, Field, Route};

/// The random subset sums that the audit tests.
const ROWS: usize = 40;

/// All candidates: one for each attempt, and those that the audit opens.
pub fn candidates(task: &Task) -> usize {
    task.attempts + task.audits
}

/// The commitment to the dither seed of candidate c.
pub fn seed_commitment(seed: &[u8], nonce: &[u8], number: [u8; 2], c: usize) -> [u8; COMMITMENT] {
    g_under(seed, SEED, &[nonce, &number, &(c as u16).to_le_bytes()]).bytes()
}

/// round((q (lift x mod P) + dither)/P) mod q, on one candidate.
pub fn rounded(params: &Params, x: &[Fp], dithers: &[i64]) -> Secret<Vec<Fq>> {
    let mut y = Secret::new(vec![Fq::ZERO; COORDINATES]);
    for g in 0..COORDINATES {
        y[g] = round_to_q(x[g] * Fp::reduce(params.lift(g)), dithers[g] as i128);
    }
    y
}

/// A rounding party's additive share of x: its weight times its points, plus a pad.
fn additive(ch: &Channel, rounders: &[usize], weight: Fp, x: &[Fp]) -> Secret<Vec<Fp>> {
    let mut share = Secret::new(vec![Fp::ZERO; x.len()]);
    for k in 0..x.len() {
        share[k] = weight * x[k];
    }
    ch.pad(ROUND_PAD, 0, rounders, &mut share);
    share
}

/// Appends the rounded values less the weight times the mask.
fn less(out: &mut Secret<Vec<Fq>>, rounded: &[Fq], weight: Fq, mask: &[Fq]) {
    for g in 0..COORDINATES {
        out.push(rounded[g] - weight * mask[g]);
    }
}

/// What dithers read beside their seed: the session, and a string from the coordinator that comes after the commitments.
pub struct Dithers {
    /// The session identifier.
    pub session: Digest,
    /// The coordinator's string.
    pub salt: Vec<u8>,
    /// The distribution of one party's dither on each part.
    pub widths: [Gaussian; 2],
}

impl Dithers {
    /// The dithers of a task, before the string is known. Any f + 1 of them add up to the whole.
    pub fn new(task: &Task, session: Digest) -> Self {
        let (whole, f) = (task.params.dithers, task.group.f);
        Self {
            session,
            salt: Vec::new(),
            widths: [honest_majority_share(whole[0], f), honest_majority_share(whole[1], f)],
        }
    }

    fn stream(&self, seed: &[u8], number: [u8; 2], c: usize, j: u16) -> Stream {
        g_under(
            seed,
            DITHER,
            &[&self.session, &self.salt, &number, &(c as u16).to_le_bytes(), &j.to_le_bytes()],
        )
    }

    fn part(&self, seed: &[u8], number: [u8; 2], c: usize, part: u16) -> Secret<Vec<i64>> {
        let (a, b) = (self.stream(seed, number, c, 4 * part), self.stream(seed, number, c, 4 * part + 1));
        let (d, e) = (self.stream(seed, number, c, 4 * part + 2), self.stream(seed, number, c, 4 * part + 3));
        sample([a, b, d, e], self.widths[part as usize], if part == 0 { LEN_L } else { LEN_K })
    }

    /// The dithers of candidate c at one party.
    fn of(&self, seed: &[u8], number: [u8; 2], c: usize) -> Secret<Vec<i64>> {
        let mut both = self.part(seed, number, c, 0);
        both.extend_from_slice(&self.part(seed, number, c, 1));
        both
    }

    /// The field in which each rounding party tells its rounded share of x less its share of the mask y, under a pad.
    pub fn round(
        &self,
        ch: &Channel,
        params: &Params,
        seeds: &[u8],
        x: &[Fp],
        y: &[Fq],
        count: usize,
    ) -> (Field, Entry) {
        let rounders = ch.group.rounders();
        let field = Field::plain(&ch.group, Route::Tell, &rounders, &[Vector::values_q(COORDINATES * count)]);
        if !ch.among(&rounders) {
            return (field, empty());
        }
        let (weight, weight_q): (Fp, Fq) =
            (ch.group.weight(&rounders, ch.me), ch.group.weight(&rounders, ch.me));
        let (share, mut out) =
            (additive(ch, &rounders, weight, &x[..COORDINATES * count]), Secret::new(Vec::new()));
        for c in 0..count {
            let dithers = self.of(&seeds[KEY * c..KEY * (c + 1)], ch.group.number(ch.me), c);
            let rounded = rounded(params, &share[COORDINATES * c..COORDINATES * (c + 1)], &dithers);
            less(&mut out, &rounded, weight_q, &y[COORDINATES * c..COORDINATES * (c + 1)]);
        }
        ch.pad(FIELD_PAD, 0, &rounders, &mut out);
        (field, entry(&out))
    }
}

fn audit_stream(session: &Digest, string: &[u8]) -> Stream {
    g(AUDIT, &[session, string])
}

/// A place below left, or left itself if the draw refuses all its words. It reads one byte a word, or two from 256
/// candidates on.
fn place(stream: &mut Stream, left: usize, all: usize) -> usize {
    let bits = usize::BITS - left.leading_zeros();
    if all < 256 {
        stream.draw::<1>(left as u64, bits) as usize
    } else {
        stream.draw::<2>(left as u64, bits) as usize
    }
}

/// The candidates that are left after so many draws.
fn unaudited(stream: &mut Stream, all: usize, audits: usize) -> Option<Vec<usize>> {
    let (mut live, mut served) = (crate::group::span(0, all), true);
    for _ in 0..audits {
        let x = place(stream, live.len(), all);
        if x < live.len() {
            live = crate::group::without(&live, live[x]);
        } else {
            served = false;
        }
    }
    if served { Some(live) } else { None }
}

/// The draw of the audit: the audited candidates, the others, and the bits of the subset sums.
#[derive(Default)]
pub struct Audit {
    audited: Vec<usize>,
    /// The candidates that serve attempts, rising.
    pub live: Vec<usize>,
    rows: Vec<u8>,
}

impl Audit {
    /// The draw on a string that the coordinator sends after the rounding, or None if a draw refuses all its words.
    pub fn draw(task: &Task, session: &Digest, string: &[u8]) -> Option<Self> {
        let (mut stream, all) = (audit_stream(session, string), candidates(task));
        let live = unaudited(&mut stream, all, task.audits)?;
        let (mut audited, mut rows) = (Vec::new(), vec![0; ROWS * COORDINATES / 8 * task.audits]);
        for c in 0..all {
            if !crate::group::has(&live, c) {
                audited.push(c);
            }
        }
        stream.fill(&mut rows);
        Some(Self { audited, live, rows })
    }

    /// The subset sums over the audited candidates, where candidate number k of the audit stands at places[k].
    fn sums<F: Scalar>(&self, all: &[F], places: &[usize]) -> Secret<Vec<F>> {
        let (mut sums, bytes) = (Secret::new(vec![0u64; ROWS]), self.rows.len() / ROWS);
        for n in 0..COORDINATES * places.len() {
            let value = all[COORDINATES * places[n / COORDINATES] + n % COORDINATES].value();
            for r in 0..ROWS {
                let bit = (self.rows[bytes * r + n / 8] >> (n % 8) & 1) as u64;
                sums[r] = sums[r].wrapping_add(value & 0u64.wrapping_sub(bit));
            }
        }
        let mut out = Secret::new(Vec::with_capacity(ROWS));
        for r in 0..ROWS {
            out.push(F::reduce(sums[r]));
        }
        out
    }

    /// The two fields for the coordinator: the audited seeds, and the holders' points of the subset sums.
    pub fn answer(
        &self,
        ch: &Channel,
        params: &Params,
        seeds: &[u8],
        x: &[Fp],
        y: &[Fq],
        (fields, entries): &mut Message,
    ) {
        let (group, mut shown, mut sums) = (&ch.group, empty(), empty());
        fields.push(Field::plain(
            group,
            Route::Tell,
            &group.rounders(),
            &[Vector::bytes(KEY * self.audited.len())],
        ));
        fields.push(Field::plain(
            group,
            Route::Tell,
            &group.holders,
            &[Vector::values(ROWS), Vector::values_q(ROWS)],
        ));
        for k in 0..if seeds.is_empty() { 0 } else { self.audited.len() } {
            shown.extend_from_slice(&seeds[KEY * self.audited[k]..KEY * (self.audited[k] + 1)]);
        }
        if ch.among(&group.holders) {
            let mut lifted =
                Secret::new(vec![Fp::ZERO; COORDINATES * (self.audited.len() + self.live.len())]);
            for n in 0..lifted.len() {
                lifted[n] = x[n] * Fp::reduce(params.lift(n % COORDINATES));
            }
            sums = entry(&self.sums(&lifted, &self.audited));
            sums.extend_from_slice(&entry(&self.sums(y, &self.audited)));
        }
        entries.push(shown);
        entries.push(sums);
    }

    /// The rounding parties with an audited seed that misses its commitment. The seeds stand in piece 2 of the
    /// messages told.
    pub fn false_seeds(
        &self,
        group: &Group,
        nonces: &[Vec<u8>],
        commitments: &[Vec<u8>],
        told: &[Cut],
    ) -> Vec<usize> {
        let (rounders, mut named) = (group.rounders(), Vec::new());
        for r in 0..rounders.len() {
            let (i, mut bound) = (rounders[r], true);
            for k in 0..self.audited.len() {
                let (c, seed) = (self.audited[k], &told[i].at(2)[KEY * k..KEY * (k + 1)]);
                let due = &commitments[i][COMMITMENT * c..COMMITMENT * (c + 1)];
                bound = bound && seed_commitment(seed, &nonces[i], group.number(i), c)[..] == *due;
            }
            if !bound {
                named.push(i);
            }
        }
        named
    }

    /// The sums over the rounding parties of their dithers on the audited candidates, in both fields.
    fn dithers(&self, group: &Group, dithers: &Dithers, told: &[Cut]) -> (Vec<Fp>, Vec<Fq>) {
        let (rounders, count) = (group.rounders(), COORDINATES * self.audited.len());
        let (mut d, mut d_q) = (vec![Fp::ZERO; count], vec![Fq::ZERO; count]);
        for r in 0..rounders.len() * self.audited.len() {
            let (i, k) = (rounders[r / self.audited.len()], r % self.audited.len());
            let own = dithers.of(&told[i].at(2)[KEY * k..KEY * (k + 1)], group.number(i), self.audited[k]);
            add_small(&mut d[COORDINATES * k..COORDINATES * (k + 1)], &own);
            add_small(&mut d_q[COORDINATES * k..COORDINATES * (k + 1)], &own);
        }
        (d, d_q)
    }

    /// Whether the holders' points fit, and each subset sum of rounding errors is as small as honest rounding leaves it.
    /// opened is the sum of the rounding field.
    pub fn passes(&self, group: &Group, dithers: &Dithers, opened: &[Fq], told: &[Cut]) -> bool {
        let (rounders, count) = (group.rounders(), COORDINATES * self.audited.len());
        let Some((a, b)) = subset_sums(group, told) else { return false };
        let (d, d_q) = self.dithers(group, dithers, told);
        let places = crate::group::span(0, self.audited.len());
        let (d, d_q, opened) =
            (self.sums(&d, &places), self.sums(&d_q, &places), self.sums(opened, &self.audited));
        let mut small = true;
        for r in 0..ROWS {
            let left = joined(-(Fp::small(Q as i64) * a[r]) - d[r], opened[r] + b[r] - d_q[r]);
            small = small && within(left, count * rounders.len());
        }
        small
    }
}

/// Adds small integers to values.
fn add_small<F: Scalar>(values: &mut [F], small: &[i64]) {
    for g in 0..values.len() {
        values[g] = values[g] + F::small(small[g]);
    }
}

/// The subset sums in both fields, if the holders' points of them fit.
fn subset_sums(group: &Group, told: &[Cut]) -> Option<(Vec<Fp>, Vec<Fq>)> {
    let (mut a, mut b, middle) = (Vec::new(), Vec::new(), Vector::values(ROWS).len());
    for h in 0..group.holders.len() {
        read_into::<Fp>(&told[group.holders[h]].at(4)[..middle], &mut a);
        read_into::<Fq>(&told[group.holders[h]].at(4)[middle..], &mut b);
    }
    let points = group.points(&group.holders);
    let a = Fit::at_zero(&points, group.f).open(&a)?;
    Some((a, Fit::at_zero(&points, group.f).open(&b)?))
}

/// Whether 500 x^2 <= 8,027 n P^2, for a size x below 2^66 and n terms. With x = a P + b the test reads
/// 500 b (2 a P + b) <= (8,027 n - 500 a^2) P^2, whose left side is under 2^33 P^2.
fn within(left: u128, terms: usize) -> bool {
    let p = P as u128;
    let (a, b) = (left / p, left % p);
    let (room, used) = (8_027 * terms as u128, 500 * a * a);
    if used > room {
        return false;
    }
    let rest = if room - used < 1 << 34 { room - used } else { 1 << 34 };
    500 * b * (2 * a * p + b) <= rest * p * p
}

/// The size of the least integer with these residues mod P and mod q. P is 1 mod q.
fn joined(x: Fp, y: Fq) -> u128 {
    let whole = P as u128 * Q as u128;
    let sum = x.value() as u128 + P as u128 * (y - Fq::reduce(x.value())).value() as u128;
    if sum > whole / 2 { whole - sum } else { sum }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_draw_that_refuses_all_its_words_gives_no_audit() {
        // Below 8 a word has four bits, so the byte 15 is refused. A draw reads at most 1,026 words.
        let stream = |refused: usize| Stream::given([vec![15; refused], vec![2; 4]].concat());
        assert_eq!(unaudited(&mut stream(1_025), 8, 1), Some(vec![0, 1, 3, 4, 5, 6, 7]));
        assert_eq!(unaudited(&mut stream(1_026), 8, 1), None);
        assert_eq!(unaudited(&mut stream(1_026), 8, 2), None);
    }

    #[test]
    fn a_draw_reads_two_bytes_a_word_from_256_candidates_on() {
        let gone = |all: usize| {
            let live = unaudited(&mut Stream::given(vec![3, 1, 5, 0xfe, 9, 1, 7, 0]), all, 3).unwrap();
            Vec::from_iter((0..all).filter(|c| !live.contains(c)))
        };
        // On two bytes the first word is 259, which a draw below 256 refuses, and a draw keeps the bits that its bound
        // has. The count of all candidates fixes the width, also once fewer are left. A later place skips those that went.
        assert_eq!([gone(255), gone(256), gone(300)], [[1, 3, 7], [5, 8, 10], [5, 259, 267]]);
    }

    #[test]
    fn the_bound_on_a_sum_holds_at_each_count() {
        // At 500 * 8,027 k^2 terms the bound is 8,027 k P. A crate above reaches 960 * 67 * 2,816, between k = 6 and 7.
        let (p, most) = (P as u128, P as u128 * Q as u128 / 2);
        for k in [0, 1, 6, 7, 500] {
            let (edge, terms) = (8_027 * k as u128 * p, 500 * 8_027 * k * k);
            assert!(within(edge, terms) && !within(edge + 1, terms), "{k}");
            assert!(k == 0 || !within(edge, terms - 1) && within(edge - p, terms - 1), "{k}");
        }
        assert!(!within(most, 1 << 39) && within(most, 1 << 40) && within(most, usize::MAX));
        for terms in [1, 2_816, 2_816 * 32 * 127] {
            let edge = (8_027 * terms as u128 * p * p / 500).isqrt();
            assert!(within(edge, terms) && !within(edge + 1, terms), "{terms}");
        }
    }
}
