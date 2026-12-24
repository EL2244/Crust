//! The rounding pairs of a batch, which this file calls candidates, and the audit of their rounding, as in
//! Algorithm 5 in section 7.2 of specs/moulin-majority.md. The file covers a rounding party's seeds and rounding
//! message, the draw that separates audited candidates from live ones, each party's shares of the rows, and
//! the coordinator's audit (Test::AuditedRounding).
use crate::coordinator::Relay;
use crate::dealt::Points;
use crate::dist::COORDINATES;
use crate::engine::gauss::{Short, dither};
use crate::field::{Fp, Fq, P, Q, Scalar};
use crate::hash::{Digest, Stream, g, g_under};
use crate::lift::round_to_q;
use crate::link::{Link, RUN_KEY, Received, TOLD};
use crate::params::Params;
use crate::quorum::{Quorum, Side};
use crate::secret::Secret;
use crate::shamir::Fit;
use crate::task::Kind;
use crate::wire::{Field, Route, Vector, read_into, write_values};
use crate::{End, Test, check};

const ROWS: usize = 40;

/// The hash of seed `c` of a party, which the party sends the coordinator in round 1.
pub fn seed_hash(seed: &[u8], nonce: &[u8], party: u16, c: usize) -> [u8; TOLD] {
    g_under(seed, "seed", &[nonce, &party.to_le_bytes(), &(c as u16).to_le_bytes()]).bytes()
}

/// Whether the party at this place is a rounding party.
fn is_rounder(quorum: &Quorum, place: usize) -> bool {
    place < quorum.places(Side::Rounders).end
}

/// The number of audited candidates of a batch. A plain batch audits one for each attempt. A packed batch
/// audits a quarter of the attempts, and at least four. A packed batch thus deals fewer candidates, and a
/// cheater can spoil more attempts before an audit meets it.
pub fn audits(kind: Kind, attempts: usize) -> usize {
    if kind == Kind::Packed { if attempts / 4 > 4 { attempts / 4 } else { 4 } } else { attempts }
}

/// The number of candidates of a batch: one for each attempt and one for each audited candidate.
pub fn candidates(kind: Kind, attempts: usize) -> usize {
    attempts + audits(kind, attempts)
}

/// The number of seeds that the party at this place draws: one for each candidate at a rounding party, and
/// none at any other party.
pub fn seeds_of(quorum: &Quorum, place: usize, attempts: usize) -> usize {
    if is_rounder(quorum, place) { candidates(quorum.kind, attempts) } else { 0 }
}

/// What the dithers of a batch read beside a seed. `f` is the committee's, and the 2f + 1 least parties of S
/// round. The dither distribution of each rounding party narrows with `f`. `first_salt` is the first salt.
pub struct Rounding {
    pub params: Params,
    pub f: usize,
    pub rid: Digest,
    pub first_salt: Digest,
}

impl Rounding {
    /// The rounding of a plain or a packed batch. `f` is always the committee's, never one derived from the
    /// size of S or of the signers, since each rounding party's dither narrows with it.
    pub fn of(params: Params, quorum: &Quorum, rid: Digest, first_salt: Digest) -> Self {
        Rounding { params, f: quorum.f, rid, first_salt }
    }

    /// Stream `j` of the eight streams of a seed.
    fn stream(&self, seed: &[u8], party: u16, c: usize, j: u16) -> Stream {
        let (party, number) = (party.to_le_bytes(), (c as u16).to_le_bytes());
        g_under(seed, "dither", &[&self.rid, &self.first_salt, &party, &number, &j.to_le_bytes()])
    }

    /// The dithers of part 1 or 2, from four streams of the seed.
    fn part(&self, seed: &[u8], party: u16, c: usize, part: usize) -> Short {
        let first = 4 * (part as u16 - 1);
        let streams = [
            self.stream(seed, party, c, first),
            self.stream(seed, party, c, first + 1),
            self.stream(seed, party, c, first + 2),
            self.stream(seed, party, c, first + 3),
        ];
        dither(streams, self.f, part)
    }

    /// The dithers of candidate `c` at a party, part 1 and then part 2.
    pub fn dithers(&self, seed: &[u8], party: u16, c: usize) -> Short {
        let mut both = self.part(seed, party, c, 1);
        both.extend_from_slice(&self.part(seed, party, c, 2));
        both
    }

    /// A rounding party's rounding message. It weights its shares `cx` by its Lagrange weight and adds a pad
    /// mod P. For each candidate it rounds the result with its dither, subtracts its weighted share of `mq`
    /// mod q, and adds a second pad over the rounding parties. Other parties have no entry.
    pub fn field(&self, link: &Link, cx: &[Fp], mq: &[Fq]) -> Vec<u8> {
        let (quorum, me) = (&*link.quorum, link.place);
        if !is_rounder(quorum, me) {
            return Vec::new();
        }
        let (weight, weight_q): (Fp, Fq) =
            (quorum.weight(Side::Rounders, me), quorum.weight(Side::Rounders, me));
        let mut x = Secret::new(vec![Fp::ZERO; cx.len()]);
        for k in 0..cx.len() {
            x[k] = weight * cx[k];
        }
        link.pad_run("round pad", 0, Side::Rounders, &mut x);
        let mut field = Secret::new(Vec::with_capacity(mq.len()));
        for c in 0..mq.len() / COORDINATES {
            let dithers = self.dithers(link.seed(c), quorum.number(me), c);
            let y = rounded(&self.params, candidate(&x, c), &dithers);
            less(&mut field, &y, weight_q, candidate(mq, c));
        }
        link.pad_run("field pad", 0, Side::Rounders, &mut field);
        write_values(&field)
    }
}

/// The values of candidate `c` among those of all candidates.
fn candidate<T>(all: &[T], c: usize) -> &[T] {
    &all[COORDINATES * c..COORDINATES * (c + 1)]
}

/// Appends `y` less the weight times `mq`.
fn less(field: &mut Secret<Vec<Fq>>, y: &[Fq], weight: Fq, mq: &[Fq]) {
    for g in 0..y.len() {
        field.push(y[g] - weight * mq[g]);
    }
}

/// Multiplies the values of candidates laid end to end, each by the lift of its part.
fn lift(params: &Params, x: &mut [Fp]) {
    for k in 0..x.len() {
        x[k] = x[k] * Fp::reduce(params.lift(k % COORDINATES));
    }
}

/// Step 2 of Lift on the values of one candidate: round((q \[Λx\]_P + e)/P) mod q, each value with its own
/// dither e.
pub fn rounded(params: &Params, x: &[Fp], dithers: &[i64]) -> Secret<Vec<Fq>> {
    assert!(x.len() == COORDINATES && dithers.len() == COORDINATES, "each value of a candidate has a dither");
    let mut y = Secret::new(vec![Fq::ZERO; COORDINATES]);
    for g in 0..COORDINATES {
        y[g] = round_to_q(x[g] * Fp::reduce(params.lift(g)), dithers[g] as i128);
    }
    y
}

/// The draw on the second salt: the audited candidates and the live ones, each list in rising order, and the
/// bits of the rows.
pub struct Drawn {
    audited: Vec<usize>,
    pub live: Vec<usize>,
    rows: Vec<u8>,
    /// Whether only the signers W send the rows, as in a packed batch, whose helpers hold no output values.
    signers: bool,
}

/// The number of bits of a number.
fn bits_of(x: usize) -> u32 {
    usize::BITS - x.leading_zeros()
}

/// The sum of the values at the bits of a row that are 1. The bits are public. The sum of at most 2^17 values
/// below 2^44 fits a word.
fn on_row(row: &[u8], values: &[u64]) -> u64 {
    let mut sum = 0u64;
    for at in 0..row.len() {
        let (bits, eight) = (row[at], &values[8 * at..8 * at + 8]);
        for i in 0..8 {
            sum = sum.wrapping_add(eight[i] & 0u64.wrapping_sub((bits >> i & 1) as u64));
        }
    }
    sum
}

impl Drawn {
    /// The draw of a plain batch.
    pub fn new(rid: &Digest, second_salt: &[u8], attempts: usize) -> Self {
        Self::counted(
            rid,
            second_salt,
            [audits(Kind::Batch, attempts), candidates(Kind::Batch, attempts)],
            false,
        )
    }

    /// The draw of a packed batch, whose audit takes fewer candidates.
    pub fn packed(rid: &Digest, second_salt: &[u8], attempts: usize) -> Self {
        Self::counted(
            rid,
            second_salt,
            [audits(Kind::Packed, attempts), candidates(Kind::Packed, attempts)],
            true,
        )
    }

    /// The draw of `count` audited candidates among `candidates`, from a stream on the run identifier and the
    /// second salt.
    fn counted(rid: &Digest, second_salt: &[u8], [count, candidates]: [usize; 2], signers: bool) -> Self {
        let (mut stream, mut live, mut taken) =
            (g("audit", &[rid, second_salt]), Vec::new(), vec![false; candidates]);
        for c in 0..candidates {
            live.push(c);
        }
        for _ in 0..count {
            let x = stream.draw::<1>(live.len() as u64, bits_of(live.len())) as usize;
            taken[live[x]] = true;
            let mut rest = live[..x].to_vec();
            rest.extend_from_slice(&live[x + 1..]);
            live = rest;
        }
        let (mut audited, mut rows) = (Vec::new(), vec![0; ROWS * COORDINATES / 8 * count]);
        for c in 0..candidates {
            if taken[c] {
                audited.push(c);
            }
        }
        stream.fill(&mut rows);
        Self { audited, live, rows, signers }
    }

    /// The values of the audited candidates laid end to end, from those of all candidates.
    fn of<F: Scalar>(&self, all: &[F]) -> Secret<Vec<F>> {
        let mut values = Secret::new(Vec::with_capacity(COORDINATES * self.audited.len()));
        for k in 0..self.audited.len() {
            values.extend_from_slice(candidate(all, self.audited[k]));
        }
        values
    }

    /// The sum of these values on each row.
    fn on_rows<F: Scalar>(&self, values: &[F]) -> Secret<Vec<F>> {
        let (mut words, mut sums) =
            (Secret::new(vec![0; values.len()]), Secret::new(Vec::with_capacity(ROWS)));
        for k in 0..values.len() {
            words[k] = values[k].value();
        }
        let bytes = values.len() / 8;
        for r in 0..ROWS {
            sums.push(F::reduce(on_row(&self.rows[bytes * r..bytes * (r + 1)], &words)));
        }
        sums
    }

    /// The two fields that go to the coordinator alone in round 4: the audited seeds from the rounding
    /// parties, and the shares of the rows, which in a packed batch come from the signers alone.
    pub fn fields(&self) -> Vec<Field> {
        let (seeds, mut fields) = ([Vector::bytes(RUN_KEY * self.audited.len())], Vec::with_capacity(2));
        fields.push(Field::of(Route::Told, seeds.to_vec()).from(Side::Rounders));
        let rows = Field::of(Route::Told, [Vector::values(ROWS), Vector::values_q(ROWS)].to_vec());
        fields.push(if self.signers { rows.between(Side::Signers, Side::Old) } else { rows });
        fields
    }

    /// A party's entries in these fields: its audited seeds if it is a rounding party, and its shares of φ_j
    /// = ⟨v_j, Λx̂⟩ mod P and φ'_j = ⟨v_j, ŷ⟩ mod q for each row.
    pub fn entries(&self, link: &Link, params: &Params, points: &Points) -> Vec<Vec<u8>> {
        let mut lifted = self.of(&points.kept);
        lift(params, &mut lifted);
        let first = Secret::new(write_values(&self.on_rows(&lifted)));
        let second = Secret::new(write_values(&self.on_rows(&self.of(&points.kept_q))));
        let count = if is_rounder(&link.quorum, link.place) { self.audited.len() } else { 0 };
        let mut seeds = Vec::with_capacity(RUN_KEY * count);
        for k in 0..count {
            seeds.extend_from_slice(link.seed(self.audited[k]));
        }
        let mut rows = Vec::with_capacity(first.len() + second.len());
        rows.extend_from_slice(&first);
        rows.extend_from_slice(&second);
        let mut entries = Vec::with_capacity(2);
        entries.push(seeds);
        entries.push(rows);
        entries
    }

    /// The places of the rounding parties with an audited seed that misses its hash from round 1.
    fn failing(&self, quorum: &Quorum, first: &Received, seeds: &[Vec<u8>]) -> Vec<usize> {
        let (hashes, mut identified) = (first.held(1), Vec::new());
        for i in quorum.places(Side::Rounders) {
            if !self.bound(&seeds[i], first.entry(0, i), quorum.number(i), &hashes[i]) {
                identified.push(i);
            }
        }
        identified
    }

    /// Whether each audited seed of a party matches the hash that the party sent.
    fn bound(&self, seeds: &[u8], nonce: &[u8], party: u16, hashes: &[u8]) -> bool {
        for k in 0..self.audited.len() {
            let c = self.audited[k];
            if seed_hash(seed(seeds, k), nonce, party, c)[..] != hashes[TOLD * c..TOLD * (c + 1)] {
                return false;
            }
        }
        true
    }

    /// The sums of the audited dithers over the rounding parties, mod P and mod q.
    fn dithers(&self, quorum: &Quorum, on: &Rounding, seeds: &[Vec<u8>]) -> (Vec<Fp>, Vec<Fq>) {
        let count = COORDINATES * self.audited.len();
        let (mut xi, mut xi_q) = (vec![Fp::ZERO; count], vec![Fq::ZERO; count]);
        for i in quorum.places(Side::Rounders) {
            for k in 0..self.audited.len() {
                let dithers = on.dithers(seed(&seeds[i], k), quorum.number(i), self.audited[k]);
                add_small(&mut xi[COORDINATES * k..COORDINATES * (k + 1)], &dithers);
                add_small(&mut xi_q[COORDINATES * k..COORDINATES * (k + 1)], &dithers);
            }
        }
        (xi, xi_q)
    }

    /// Whether each row leaves a sum of residues as small as an honest one. `a` and `b` are the values at 0
    /// of the rows mod P and mod q.
    fn rows_small(
        &self,
        quorum: &Quorum,
        on: &Rounding,
        dy: &[Fq],
        seeds: &[Vec<u8>],
        a: &[Fp],
        b: &[Fq],
    ) -> bool {
        // The test works mod P q, and the dithers enter it by their residues mod P and mod q.
        let (xi, xi_q) = self.dithers(quorum, on, seeds);
        let (xi, xi_q) = (self.on_rows(&xi), self.on_rows(&xi_q));
        let dy = self.on_rows(&self.of(dy));
        let count = COORDINATES * self.audited.len() * quorum.places(Side::Rounders).end;
        for r in 0..ROWS {
            if !small(joined(-(Fp::small(Q as i64) * a[r]) - xi[r], dy[r] + b[r] - xi_q[r]), count) {
                return false;
            }
        }
        true
    }

    /// The coordinator's audit of the rounding (Test::AuditedRounding), on round 1, the sums `dy` of round 3,
    /// and fields 1 and 2 of round 4. A seed that misses its hash identifies its party as a cheater.
    pub fn test(
        &self,
        relay: &mut Relay,
        on: &Rounding,
        first: &Received,
        dy: &[Fq],
        told: &Received,
    ) -> Result<(), End> {
        let (seeds, rows) = (told.held(1), told.held(2));
        let identified = self.failing(&relay.quorum, first, seeds);
        relay.name(&identified);
        check(Test::AuditedRounding, identified.is_empty())?;
        let middle = Vector::values(ROWS).len();
        let (a, off) = at_zero::<Fp>(&relay.quorum, rows, 0);
        let (b, off_q) = at_zero::<Fq>(&relay.quorum, rows, middle);
        check(Test::AuditedRounding, off.is_none() && off_q.is_none())?;
        check(Test::AuditedRounding, self.rows_small(&relay.quorum, on, dy, seeds, &a, &b))
    }
}

/// Seed number `k` of seeds laid end to end.
fn seed(seeds: &[u8], k: usize) -> &[u8] {
    &seeds[RUN_KEY * k..RUN_KEY * (k + 1)]
}

/// Adds integers to values.
fn add_small<F: Scalar>(values: &mut [F], integers: &[i64]) {
    for g in 0..values.len() {
        values[g] = values[g] + F::small(integers[g]);
    }
}

/// The values at 0 of the vector that starts at this byte of each entry, and the first value that does not
/// fit.
fn at_zero<F: Scalar>(quorum: &Quorum, entries: &[Vec<u8>], start: usize) -> (Vec<F>, Option<usize>) {
    // The signers send the rows, and they are the first w parties of S.
    let (mut rows, end) = (Vec::with_capacity(ROWS * quorum.w), start + Vector::of::<F>(ROWS).len());
    for i in 0..quorum.w {
        read_into(&entries[i][start..end], &mut rows);
    }
    Fit::at_zero(&quorum.old[..quorum.w], quorum.f).read(&rows)
}

/// The integer of least absolute value with these residues mod P and mod q. P is 1 mod q.
fn joined(x: Fp, y: Fq) -> i128 {
    let whole = P as i128 * Q as i128;
    let sum = x.value() as i128 + P as i128 * (y - Fq::reduce(x.value())).value() as i128;
    if sum > whole / 2 { sum - whole } else { sum }
}

/// Whether a sum of at most `count` residues is as small as an honest one: its size s must satisfy s^2 ≤
/// 16.054 count P^2. The bound 2^59 on s keeps the squares within range.
fn small(left: i128, count: usize) -> bool {
    let size = if left < 0 { -left } else { left } as u128;
    size < 1 << 59 && 500 * size * size <= 8_027 * count as u128 * P as u128 * P as u128
}
