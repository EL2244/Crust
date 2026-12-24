//! Tests of the circuit and the public test: attempts in the clear on a real key sign as the stock signer does,
//! packed lanes give the clear values at the right degrees, and controls with a check left out fail.
extern crate std;

use crate::circuit::{Attempts, N1, N2, Plant, R_CANDIDATES, Ready, XI_CANDIDATES, Y0};
use crate::field::{Q, add, cube_root, is_non_residue, mul, sub};
use crate::pack::{Geometry, dot, lane, point, weights};
use crate::public_test::{clauses, offset, response, signature, test, w1_of};
use crate::shows::{Fresh, Kind, Out, Program, View, apply, run_clear};
use alloc::vec;
use alloc::vec::Vec;
use mldsa::ring::{Matrix, Poly, SignedPoly, centred, challenge_times, from_signed};
use mldsa::round::{differences, high_bits, low_bits, weight};
use mldsa::{MAX_K, MAX_L, Set};
use std::println;
use std::sync::OnceLock;

const SET: Set = Set::MlDsa65;

/// A key from mldsa's key generation, with its parts.
struct Key {
    pk: Vec<u8>,
    a: Matrix,
    s1: [SignedPoly; 5],
    s2: [SignedPoly; 6],
    t0: [SignedPoly; 6],
    t1: [Poly; 6],
    tr: [u8; 64],
}

fn key() -> &'static Key {
    static KEY: OnceLock<Key> = OnceLock::new();
    KEY.get_or_init(|| {
        let seed: [u8; 32] = ct::open(harness::seed::fixed("gyre-helped/circuit-key", 0));
        let mut pk = vec![0u8; SET.pk_len()];
        let mut sk = vec![0u8; SET.sk_len()];
        assert!(mldsa::keygen(SET, &seed, &mut pk, &mut sk));
        let parts = mldsa::encode::sk_decode(SET, &sk);
        let mut t1 = [[0u32; 256]; MAX_K];
        mldsa::encode::pk_decode(SET, &pk, &mut t1);
        Key {
            a: mldsa::sample::expand_a(SET, &parts.rho),
            s1: core::array::from_fn(|i| centred(&parts.s1[i])),
            s2: core::array::from_fn(|i| centred(&parts.s2[i])),
            t0: core::array::from_fn(|i| centred(&parts.t0[i])),
            t1: core::array::from_fn(|i| t1[i]),
            tr: mldsa::hash::tr(&pk),
            pk,
        }
    })
}

/// The stream of fresh values for attempt n, as run_clear reads it.
fn stream(label: &[u8], n: u64) -> crate::hash::Stream {
    crate::hash::stream(b"gyre-helped/test-attempt", &[label, &n.to_le_bytes()])
}

/// One attempt in the clear, with a planted fault or none, and its rounds.
fn clear(plant: Plant, label: &[u8], n: u64) -> (Ready, usize) {
    let mut program = Attempts::planted(View::clear(), &key().a, plant);
    let rounds = run_clear(&mut program, &mut stream(label, n));
    assert!(program.done());
    (program.ready(), rounds)
}

/// Attempts 0 to 599 in the clear with no fault, shared by the tests that read them.
const RUNS: u64 = 600;
fn runs() -> &'static Vec<Ready> {
    static RUNS_CELL: OnceLock<Vec<Ready>> = OnceLock::new();
    RUNS_CELL.get_or_init(|| in_parallel(RUNS, |n| clear(Plant::None, b"plain", n).0))
}

/// f(0) to f(n - 1), on all cores.
fn in_parallel<T: Send>(n: u64, f: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let threads = std::thread::available_parallelism().map_or(4, |t| t.get()) as u64;
    let f = &f;
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || (t..n).step_by(threads as usize).map(|i| (i, f(i))).collect::<Vec<_>>())
            })
            .collect();
        let mut all: Vec<(u64, T)> = handles.into_iter().flat_map(|h| h.join().unwrap()).collect();
        all.sort_by_key(|p| p.0);
        all.into_iter().map(|p| p.1).collect()
    })
}

/// The values of one attempt.
struct Values<'a> {
    xi: &'a [u32],
    x: &'a [u32],
    e: &'a [u32],
    m: &'a [u32],
    d: &'a [u32],
}

fn values(r: &Ready) -> Values<'_> {
    Values { xi: &r.xi, x: &r.x, e: &r.e, m: &r.m, d: &r.d[0] }
}

/// What an attempt gives on a message: the clauses of the test, the signature that it assembles (whether or not it
/// passed), whether every stock verifier accepts that signature, and the stock signer's pass on y = y0 - m.
struct Outcome {
    clauses: [bool; 4],
    passed: bool,
    signature: Option<Vec<u8>>,
    verifies: bool,
    stock: Option<Vec<u8>>,
}

impl Outcome {
    /// Whether the attempt passes with the clauses that keep lists: an attempt that passes must sign as the stock
    /// signer.
    fn passes(&self, keep: [bool; 4]) -> bool {
        (0..4).all(|i| !keep[i] || self.clauses[i])
    }
    /// Whether its signature is missing, refused, or not the stock pass.
    fn wrong(&self) -> bool {
        self.signature.is_none() || !self.verifies || self.signature != self.stock
    }
}

fn times(c: &Poly, s: &[SignedPoly], n: usize) -> Vec<i64> {
    let mut out = Vec::with_capacity(256 * n);
    for i in 0..n {
        let p = challenge_times(c, &s[i]);
        out.extend(p.iter().map(|&v| v as i64));
    }
    out
}

fn evaluate(v: &Values, message: &[u8]) -> Outcome {
    let key = key();
    let q = Q as i64;
    let mu = mldsa::hash::mu(&key.tr, b"", message).unwrap();
    let d_low: Vec<u32> = v.d.iter().map(|&d| d % 1024).collect();
    let w1 = w1_of(&d_low, v.e);
    let mut w1p = [[0u32; 256]; 6];
    for j in 0..N2 {
        w1p[j / 256][j % 256] = w1[j];
    }
    let c_tilde = mldsa::hash::commitment_hash(SET, &mu, &w1p)[..48].to_vec();
    let c = mldsa::sample::challenge(SET, &c_tilde);
    let (cs1, cs2, ct0) = (times(&c, &key.s1, 5), times(&c, &key.s2, 6), times(&c, &key.t0, 6));
    let psi: Vec<u32> = (0..N1).map(|i| (v.xi[i] as i64 + 8 * cs1[i]).rem_euclid(q) as u32).collect();
    let psi2: Vec<u32> = (0..N2).map(|j| (v.x[j] as i64 - 16 * cs2[j]).rem_euclid(q) as u32).collect();
    let ct0: Vec<i32> = ct0.iter().map(|&t| t as i32).collect();
    let passed = test(&d_low, &w1, &psi, &psi2, &ct0);
    let z = response(&psi, v.m);
    let sig = signature(&key.a, &key.t1, &c_tilde, &c, &z, &w1);
    let verifies = sig.as_ref().is_some_and(|s| harness::stock::verifies(&key.pk, b"", message, s));
    let y: Vec<i64> =
        (0..N1).map(|i| v.xi[i] as i64 / 8 - Y0 as i64 - mldsa::ring::centre(v.m[i]) as i64).collect();
    Outcome {
        clauses: clauses(&d_low, &w1, &psi, &psi2, &ct0),
        passed,
        signature: sig,
        verifies,
        stock: stock_pass(&mu, &y),
    }
}

/// One pass of the stock signer's loop (FIPS 204, Algorithm 7, lines 11 to 30) on the nonce y.
fn stock_pass(mu: &[u8; 64], y: &[i64]) -> Option<Vec<u8>> {
    let key = key();
    let p = SET.params();
    let (g1, g2, beta) = (p.gamma1 as i64, p.gamma2 as i64, p.beta as i64);
    if y.iter().any(|&v| v > g1 || v <= -g1) {
        return None;
    }
    let mut yp = [[0u32; 256]; MAX_L];
    for i in 0..N1 {
        yp[i / 256][i % 256] = from_signed(y[i] as i32);
    }
    let mut w = [[0u32; 256]; MAX_K];
    key.a.times(&yp, &mut w);
    let mut w1 = [[0u32; 256]; 6];
    for r in 0..6 {
        w1[r] = high_bits(SET, &w[r]);
    }
    let c_tilde = mldsa::hash::commitment_hash(SET, mu, &w1)[..48].to_vec();
    let c = mldsa::sample::challenge(SET, &c_tilde);
    let (cs1, cs2, ct0) = (times(&c, &key.s1, 5), times(&c, &key.s2, 6), times(&c, &key.t0, 6));
    let mut zp = [[0u32; 256]; MAX_L];
    for i in 0..N1 {
        let z = y[i] + cs1[i];
        if z.abs() >= g1 - beta {
            return None;
        }
        zp[i / 256][i % 256] = from_signed(z as i32);
    }
    let mut h = [[false; 256]; MAX_K];
    let mut hints = 0;
    for r in 0..6 {
        let mut low = [0u32; 256];
        let mut raised = [0u32; 256];
        for j in 0..256 {
            low[j] = sub(w[r][j], from_signed(cs2[256 * r + j] as i32));
            if ct0[256 * r + j].abs() >= g2 {
                return None;
            }
            raised[j] = add(low[j], from_signed(ct0[256 * r + j] as i32));
        }
        if low_bits(SET, &low).iter().any(|&v| (v as i64).abs() >= g2 - beta) {
            return None;
        }
        h[r] = differences(&high_bits(SET, &raised), &high_bits(SET, &low));
        hints += weight(&h[r]);
    }
    if hints > p.omega as u32 {
        return None;
    }
    let mut sig = vec![0u8; SET.sig_len()];
    assert!(mldsa::encode::sig_encode(SET, &c_tilde, &zp, &h, &mut sig));
    Some(sig)
}

fn message(n: u64) -> Vec<u8> {
    std::format!("message {n}").into_bytes()
}

/// Counts over attempts: live ones, those that pass with the kept clauses, and those of them that sign wrongly.
fn tally(outcomes: &[Outcome], keep: [bool; 4]) -> (usize, usize, usize) {
    let passed: Vec<&Outcome> = outcomes.iter().filter(|o| o.passes(keep)).collect();
    (outcomes.len(), passed.len(), passed.iter().filter(|o| o.wrong()).count())
}

fn outcomes() -> &'static Vec<Outcome> {
    static OUTCOMES: OnceLock<Vec<Outcome>> = OnceLock::new();
    OUTCOMES.get_or_init(|| {
        let all = in_parallel(RUNS, |n| {
            let r = &runs()[n as usize];
            if r.void[0] { None } else { Some(evaluate(&values(r), &message(n))) }
        });
        all.into_iter().flatten().collect()
    })
}

const ALL: [bool; 4] = [true; 4];

#[test]
fn clear_attempts_that_pass_sign_as_the_stock_signer() {
    let all = outcomes();
    for o in all {
        assert_eq!(o.passed, o.passes(ALL), "test and its clauses differ");
    }
    let (live, passed, wrong) = tally(all, ALL);
    let rate = passed as f64 / live as f64;
    println!("clear: {RUNS} attempts, {live} live, {passed} passed (rate {rate:.3}), {wrong} signed wrongly");
    assert_eq!(wrong, 0, "a passing attempt gave no signature, a refused one, or not the stock pass");
    // 0.181 is the rate of the circuit; at 0.181 one standard deviation over about 590 live attempts is 0.016.
    assert!(rate > 0.181 - 0.064 && rate < 0.181 + 0.064, "pass rate {rate}");
    assert!(live >= RUNS as usize - 24, "{live} live attempts");
}

#[test]
fn without_t2_or_t4_some_passing_attempts_sign_wrongly() {
    for (keep, name) in [([true, false, true, true], "T2"), ([true, true, true, false], "T4")] {
        let (live, passed, wrong) = tally(outcomes(), keep);
        println!("without {name}: {live} live, {passed} passed, {wrong} signed wrongly");
        assert!(wrong > 0, "leaving out {name} shows nothing");
    }
}

// T1 reads the offset D + 1024 theta - q from D mod 1024 alone, for every D. The control reads it from D mod 512.
#[test]
fn the_offset_follows_from_d_mod_1024() {
    let mut missed = 0;
    for d in 0..Q {
        let theta = (Q - d + 512) / 1024;
        let want = d as i64 + 1024 * theta as i64 - Q as i64;
        assert_eq!(offset(d % 1024), want, "D = {d}");
        missed += (offset(d % 512) != want) as u32;
    }
    assert!(missed > Q / 3);
}

/// Whether each count lies within six standard deviations of an equal share of the total.
fn level(counts: &[usize]) -> bool {
    let share = counts.iter().sum::<usize>() / counts.len();
    counts.iter().all(|&n| n.abs_diff(share).pow(2) < 36 * share)
}

// The masks have their distributions: m is uniform on [-292, 283], the pair of m' on [-9, 8] and u on [0, 15] is
// uniform, and each trit of m' is independent of each trit of m at the same place. The control counts m twice.
#[test]
fn the_masks_are_uniform_and_apart() {
    let (mut m, mut pair, mut trits, mut twice) = ([0; 576], [0; 288], [[0; 9]; 4], [0; 9]);
    for r in runs().iter().filter(|r| !r.void[0]) {
        let short: Vec<u32> = (0..N1).map(|c| sub(sub(r.xi[c] / 8, Y0), r.m[c])).collect();
        let w = apply(&key().a, &short);
        for j in 0..N2 {
            // x = 16 (A (y0 - m) + m' + gamma2) + u leaves 16 (m' + 9) + u.
            let v = sub(r.x[j], mul(16, add(w[j], 261888 - 9))) as usize;
            pair[v] += 1;
            if j < N1 {
                let mask = add(r.m[j], 292) as usize;
                m[mask] += 1;
                let (of_m, other) = ([mask / 3 % 3, mask % 3], [v / 48 % 3, v / 16 % 3]);
                for i in 0..4 {
                    trits[i][3 * of_m[i / 2] + other[i % 2]] += 1;
                }
                twice[3 * of_m[0] + of_m[0]] += 1;
            }
        }
    }
    assert!(level(&m) && level(&pair), "m {m:?}, m' and u {pair:?}");
    assert!(trits.iter().all(|t| level(t)) && !level(&twice), "{trits:?}");
}

/// Sets coefficient 0 of benign inputs that pass all clauses to a probe, and returns the clauses.
fn probe(d_low: u32, psi2: u32, psi: u32) -> [bool; 4] {
    let mid = Q / 2;
    let mut d = vec![0u32; N2];
    let mut p2 = vec![mid; N2];
    let mut p = vec![mid; N1];
    d[0] = d_low;
    p2[0] = psi2;
    p[0] = psi;
    let w1 = vec![0u32; N2];
    let ct0 = vec![0i32; N2];
    clauses(&d, &w1, &p, &p2, &ct0)
}

#[test]
fn t1_t2_and_t4_keep_what_they_guard_and_their_controls_fail() {
    let (q, beta) = (Q as i64, 196i64);
    let mut kept = [0usize; 3];
    let mut broken = [[0usize; 2]; 3];
    let band: Vec<u32> = (0..5000).chain(Q - 5000..Q).collect();
    for d_low in [0u32, 1, 2, 200, 511, 512, 513, 514, 515, 700, 1022, 1023] {
        let o = offset(d_low);
        for &p in &band {
            let c = probe(d_low, p, Q / 2);
            if c[1] && c[2] {
                // x's lift X = psi' + 16 c s2 must lie in [o, o + q) for every |c s2| <= beta.
                let off = (p as i64 + 16 * beta >= o + q) || (p as i64 - 16 * beta < o);
                kept[0] += c[0] as usize;
                broken[0][0] += (c[0] && off) as usize;
                broken[0][1] += off as usize;
            }
            let c = probe(d_low, p, Q / 2);
            if c[0] && c[2] {
                // The low part r = v - m' must have |r| <= gamma2 - beta - 1 for every m' on [-9, 8].
                let v = p as i64 / 16 - 261888;
                let off = v + 9 > 261691 || v - 8 < -261691;
                kept[2] += c[1] as usize;
                broken[2][0] += (c[1] && off) as usize;
                broken[2][1] += off as usize;
            }
            let c = probe(513, Q / 2, p);
            if c[0] && c[1] && c[2] {
                // xi = psi - 8 c s1 must lie in [0, q) for every |c s1| <= beta.
                let off = (p as i64 + 8 * beta >= q) || (p as i64 - 8 * beta < 0);
                kept[1] += c[3] as usize;
                broken[1][0] += (c[3] && off) as usize;
                broken[1][1] += off as usize;
            }
        }
    }
    for (i, name) in ["T1", "T4", "T2"].iter().enumerate() {
        println!(
            "{name}: {} probes pass, {} broken with it, {} without",
            kept[i], broken[i][0], broken[i][1]
        );
        assert!(kept[i] > 0 && broken[i][0] == 0 && broken[i][1] > 0);
    }
}

fn planted(plant: Plant, label: &'static [u8], n: u64) -> (usize, usize, usize) {
    let all = in_parallel(n, |i| {
        let r = clear(plant, label, i).0;
        if r.void[0] { None } else { Some(evaluate(&values(&r), &message(i))) }
    });
    let out: Vec<Outcome> = all.into_iter().flatten().collect();
    tally(&out, ALL)
}

#[test]
fn without_the_range_test_passing_attempts_sign_wrongly() {
    let (live, passed, wrong) = planted(Plant::NoRange, b"no range", 80);
    println!("without the range test: {live} live, {passed} passed, {wrong} signed wrongly");
    assert!(wrong > 0);
}

#[test]
fn without_wrap_passing_attempts_sign_wrongly() {
    let (live, passed, wrong) = planted(Plant::NoWrap, b"no wrap", 40);
    println!("without wrap: {live} live, {passed} passed, {wrong} signed wrongly");
    assert!(passed > 0 && wrong == passed);
}

/// Helpers' points of a sharing of degree d with the given lanes, and other values from the stream.
struct Dealer {
    rows: Vec<Vec<u32>>,
    k: usize,
    extra: usize,
    stream: crate::hash::Stream,
}

impl Dealer {
    fn new(geo: &Geometry, label: &[u8]) -> Dealer {
        let extra = geo.d + 1 - geo.k;
        let mut nodes: Vec<u32> = (0..geo.k).map(lane).collect();
        nodes.extend((0..extra).map(point));
        let places: Vec<u32> = (0..geo.m).map(point).collect();
        Dealer { rows: weights(&nodes, &places), k: geo.k, extra, stream: stream(label, 0) }
    }

    fn share(&mut self, lanes: &[u32]) -> Vec<u32> {
        let mut values = lanes[..self.k].to_vec();
        values.extend(crate::hash::uniforms(&mut self.stream, self.extra));
        self.rows.iter().map(|row| dot(row, &values)).collect()
    }
}

/// Whether points of the m helpers lie on a polynomial of degree at most degree, by rows computed once.
struct Fit {
    rows: Vec<Vec<u32>>,
    degree: usize,
}

impl Fit {
    fn new(m: usize, degree: usize) -> Fit {
        let nodes: Vec<u32> = (0..degree + 1).map(point).collect();
        let rest: Vec<u32> = (degree + 1..m).map(point).collect();
        Fit { rows: weights(&nodes, &rest), degree }
    }

    fn fits(&self, points: &[u32]) -> bool {
        (0..self.rows.len())
            .all(|r| dot(&self.rows[r], &points[..self.degree + 1]) == points[self.degree + 1 + r])
    }
}

/// What a packed run counts.
#[derive(Default, Debug)]
struct Counts {
    rounds: usize,
    kept: usize,
    opened: usize,
    pairs: usize,
    high: usize,
}

/// Runs one program at each of m helpers on k lanes, whose fresh values are those of the clear attempts first to
/// first + k - 1. Shows open by interpolation of all points; kept ones come back as new sharings of degree d.
fn run_packed(m: usize, h: usize, k: usize, first: u64) -> (Geometry, Vec<Ready>, Counts) {
    run_changed((m, h, k), first, &|_, _| {}, &|_, _, _| {})
}

/// A change to the lanes of fresh value i.
type DrawnChange<'a> = &'a dyn Fn(usize, &mut [u32]);
/// A change to the lanes that show i of a round opens, with rounds counted from 1.
type OpenedChange<'a> = &'a dyn Fn(usize, usize, &mut [u32]);

/// The same run, with changes to the lanes of fresh values and of openings.
fn run_changed(
    (m, h, k): (usize, usize, usize),
    first: u64,
    drawn: DrawnChange,
    shown: OpenedChange,
) -> (Geometry, Vec<Ready>, Counts) {
    let geo = Geometry::new(m, h, k).unwrap();
    let a = &key().a;
    let mut programs: Vec<Attempts> =
        (0..m).map(|j| Attempts::new(View::of(geo.to_points[j].clone()), a)).collect();
    let n = programs[0].fresh();
    let mut dealer = Dealer::new(&geo, b"packed dealer");
    let mut lanes: Vec<crate::hash::Stream> = (0..k as u64).map(|s| stream(b"plain", first + s)).collect();
    let mut fresh: Vec<Vec<u32>> = vec![Vec::with_capacity(n); m];
    for i in 0..n {
        let mut values: Vec<u32> = lanes.iter_mut().map(crate::hash::uniform).collect();
        drawn(i, &mut values);
        let points = dealer.share(&values);
        for j in 0..m {
            fresh[j].push(points[j]);
        }
    }
    let mut fresh: Vec<Fresh> = fresh.into_iter().map(Fresh::of).collect();
    let high = Fit::new(m, 2 * geo.d);
    let mut counts = Counts::default();
    loop {
        let shows: Vec<Vec<crate::shows::Show>> = (0..m).map(|j| programs[j].ask(&mut fresh[j])).collect();
        if shows[0].is_empty() {
            assert!(shows.iter().all(|s| s.is_empty()));
            break;
        }
        counts.rounds += 1;
        let mut outs: Vec<Vec<Out>> = vec![Vec::with_capacity(shows[0].len()); m];
        for i in 0..shows[0].len() {
            let kind = shows[0][i].kind;
            let points: Vec<u32> = (0..m).map(|j| shows[j][i].value()).collect();
            assert!(
                (0..m)
                    .all(|j| shows[j][i].kind == kind && shows[j][i].pairs.len() == shows[0][i].pairs.len())
            );
            counts.pairs += shows[0][i].pairs.len();
            counts.high += !high.fits(&points) as usize;
            let mut opened = geo.lanes(&points);
            if kind == Kind::Open {
                shown(counts.rounds, i, &mut opened);
                counts.opened += 1;
                for j in 0..m {
                    outs[j].push(Out::Opened(opened.clone(), geo.at(j, &opened)));
                }
            } else {
                counts.kept += 1;
                let again = dealer.share(&opened);
                for j in 0..m {
                    outs[j].push(Out::Kept(again[j]));
                }
            }
        }
        for j in 0..m {
            programs[j].take(&outs[j]);
        }
    }
    assert_eq!(fresh[0].taken(), n);
    assert_eq!(programs[0].shows(), [counts.kept, counts.opened]);
    (geo, programs.iter_mut().map(|p| p.ready()).collect(), counts)
}

/// The lanes of one output across helpers, after a test that its points fit the degree.
fn lanes_of(
    geo: &Geometry,
    fit: &Fit,
    readies: &[Ready],
    pick: fn(&Ready) -> &Vec<u32>,
    n: usize,
) -> Vec<Vec<u32>> {
    let mut out = vec![Vec::with_capacity(n); geo.k];
    for c in 0..n {
        let points: Vec<u32> = readies.iter().map(|r| pick(r)[c]).collect();
        assert!(fit.fits(&points), "an output leaves its degree");
        let lanes = geo.lanes(&points);
        for s in 0..geo.k {
            out[s].push(lanes[s]);
        }
    }
    out
}

#[test]
fn packed_lanes_give_the_clear_attempts() {
    // Cells (m, h, k), each run three or four times on the next clear attempts.
    let mut jobs = Vec::new();
    let mut next = 0;
    for (m, h, k, programs) in [(5, 1, 1, 4), (7, 1, 2, 3), (11, 2, 3, 3)] {
        for _ in 0..programs {
            jobs.push((m, h, k, next));
            next += k as u64;
        }
    }
    let done = in_parallel(jobs.len() as u64, |i| {
        let (m, h, k, first) = jobs[i as usize];
        run_packed(m, h, k, first)
    });
    let mut passed = 0;
    for ((m, h, k, first), (geo, readies, counts)) in jobs.into_iter().zip(done) {
        {
            println!("packed m {m} h {h} k {k}: {counts:?}, fresh {}", readies.len());
            assert_eq!(counts.high, 0, "a show above degree 2d");
            // The counts of section 7 of the specification: rounds and shows, and the kept ones with lanes.
            let want = if k == 1 { (8, 120_484) } else { (13, 136_408) };
            assert_eq!((counts.rounds, counts.kept + counts.opened), want);
            assert!(k == 1 || counts.kept == 36_456);
            let (fit, fit2) = (Fit::new(m, geo.d), Fit::new(m, 2 * geo.d));
            let xi = lanes_of(&geo, &fit, &readies, |r| &r.xi, N1);
            let x = lanes_of(&geo, &fit, &readies, |r| &r.x, N2);
            let e = lanes_of(&geo, &fit, &readies, |r| &r.e, N2);
            let mm = lanes_of(&geo, &fit2, &readies, |r| &r.m, N1);
            for s in 0..k {
                let clear = &runs()[first as usize + s];
                // A void lane takes another lane's candidates, so only its flag need agree.
                assert!(readies.iter().all(|r| r.void[s] == clear.void[0]));
                if clear.void[0] {
                    continue;
                }
                assert!(readies.iter().all(|r| r.d[s] == clear.d[0]));
                assert!(xi[s] == clear.xi && x[s] == clear.x && e[s] == clear.e && mm[s] == clear.m);
                let v = Values { xi: &xi[s], x: &x[s], e: &e[s], m: &mm[s], d: &readies[0].d[s] };
                let (packed, plain) =
                    (evaluate(&v, &message(first + s as u64)), &outcomes_by_run()[first as usize + s]);
                assert_eq!((packed.passed, &packed.signature), (plain.0, &plain.1));
                passed += packed.passed as usize;
            }
        }
    }
    println!("packed: {passed} lanes passed, each signing as its clear attempt");
    assert!(passed > 0);
}

/// For each clear run, whether it passed and its signature.
fn outcomes_by_run() -> &'static Vec<(bool, Option<Vec<u8>>)> {
    static BY_RUN: OnceLock<Vec<(bool, Option<Vec<u8>>)>> = OnceLock::new();
    BY_RUN.get_or_init(|| {
        runs()
            .iter()
            .enumerate()
            .take(40)
            .map(|(n, r)| {
                let o = evaluate(&values(r), &message(n as u64));
                (o.passed, o.signature)
            })
            .collect()
    })
}

#[test]
fn clear_rounds_and_counts() {
    let (r, rounds) = clear(Plant::None, b"plain", 0);
    let program = Attempts::new(View::clear(), &key().a);
    let [kept, opened] = program.shows();
    assert_eq!((rounds, program.fresh(), kept + opened), (8, 98_416, 120_484));
    assert_eq!(r.xi, runs()[0].xi);
}

/// Well-formed results for a program on two lanes: each show's value stands in for both lanes.
fn honest(shows: &[crate::shows::Show]) -> Vec<Out> {
    let mut out = Vec::with_capacity(shows.len());
    for s in shows {
        let v = s.value();
        out.push(if s.kind == Kind::Open { Out::Opened(vec![v, v], v) } else { Out::Kept(v) });
    }
    out
}

/// Runs a program at one helper of two lanes, answers its first round with outs and the rest with honest results,
/// and returns its void flags.
fn answer_first_round(outs: fn(&[crate::shows::Show]) -> Vec<Out>) -> Vec<bool> {
    let geo = Geometry::new(5, 1, 2).unwrap();
    let mut program = Attempts::new(View::of(geo.to_points[0].clone()), &key().a);
    let mut s = stream(b"malformed", 0);
    let values = crate::hash::uniforms(&mut s, program.fresh());
    let mut fresh = Fresh::of(values);
    let shows = program.ask(&mut fresh);
    program.take(&outs(&shows));
    let mut rounds = 1;
    loop {
        let shows = program.ask(&mut fresh);
        if shows.is_empty() {
            break;
        }
        rounds += 1;
        program.take(&honest(&shows));
    }
    assert_eq!(rounds, 13);
    program.ready().void.clone()
}

#[test]
fn malformed_results_void_every_lane_without_a_panic() {
    // The twin: well-formed results leave both lanes live.
    assert_eq!(answer_first_round(honest), vec![false, false]);
    let short: fn(&[crate::shows::Show]) -> Vec<Out> = |shows| honest(&shows[1..]);
    let kinds: fn(&[crate::shows::Show]) -> Vec<Out> =
        |shows| shows.iter().map(|s| Out::Kept(s.value())).collect();
    let lanes: fn(&[crate::shows::Show]) -> Vec<Out> = |shows| {
        let mut out = honest(shows);
        for o in out.iter_mut() {
            if let Out::Opened(l, _) = o {
                l.truncate(1);
            }
        }
        out
    };
    let large: fn(&[crate::shows::Show]) -> Vec<Out> = |shows| {
        let mut out = honest(shows);
        for o in out.iter_mut() {
            if let Out::Opened(l, _) = o {
                *l = vec![Q, Q];
            }
        }
        out
    };
    assert_eq!(answer_first_round(short), vec![true, true]);
    assert_eq!(answer_first_round(kinds), vec![true, true]);
    assert!(answer_first_round(lanes)[1]);
    assert_eq!(answer_first_round(large), vec![true, true]);
    let mut none = Attempts::new(View::of(Vec::new()), &key().a);
    assert!(none.ask(&mut Fresh::of(Vec::new())).is_empty());
    assert_eq!(none.ready().void.len(), 0);
}

/// Where the fresh values of an attempt lie: 23 bits for each candidate, the bits of m, u, m' and the character tests,
/// the trits, a factor t for each candidate, and a factor t for each character test.
const CANDIDATES: usize = XI_CANDIDATES + R_CANDIDATES;
const FIRST_MASK_BIT: usize = 23 * CANDIDATES;
const FIRST_TRIT: usize = FIRST_MASK_BIT + 6 * N1 + 8 * N2;
const FIRST_RANGE_FACTOR: usize = FIRST_TRIT + 2 * N1 + 2 * N2;
const FIRST_TEST_FACTOR: usize = FIRST_RANGE_FACTOR + CANDIDATES;
/// A generator of the field's units, so neither a square nor a cube.
const GENERATOR: u32 = 10;

/// The void flags of a packed run at five helpers on two lanes, on which all helpers agree. The top bit of each
/// candidate is first set to 0 (its a to -1), so that no candidate fails the range test unless a change makes it fail.
fn void_flags(drawn: DrawnChange, shown: OpenedChange) -> Vec<bool> {
    assert_eq!(FIRST_TEST_FACTOR + 3 * N2, Attempts::new(View::clear(), &key().a).fresh());
    let low = |i: usize, lanes: &mut [u32]| {
        if i < FIRST_MASK_BIT && i % 23 == 22 {
            lanes.fill(Q - 1);
        }
        drawn(i, lanes);
    };
    let (_, readies, _) = run_changed((5, 1, 2), 0, &low, shown);
    assert!(readies.iter().all(|r| r.void == readies[0].void), "helpers differ on the void lanes");
    readies[0].void.clone()
}

/// The void flags when fresh value at is 1 in lane 0, the twin, and 0 in lane 1.
fn zero_in_lane_1(at: usize) -> Vec<bool> {
    let drawn = |i: usize, lanes: &mut [u32]| {
        if i == at {
            lanes.copy_from_slice(&[1, 0]);
        }
    };
    void_flags(&drawn, &|_, _, _| {})
}

/// The void flags when show at of the round opens twin times its value in lane 0, and GENERATOR times it in lane 1.
fn generator_in_lane_1(round: usize, at: usize, twin: u32) -> Vec<bool> {
    let shown = |r: usize, i: usize, lanes: &mut [u32]| {
        if r == round && i == at {
            lanes[0] = mul(twin, lanes[0]);
            lanes[1] = mul(GENERATOR, lanes[1]);
        }
    };
    void_flags(&|_, _| {}, &shown)
}

/// The void flags when the first failing[s] candidates from place from on have all bits 1 in lane s, which makes
/// 2^23 - 1 and fails the range test with a nonzero product.
fn failing_candidates(from: usize, failing: [usize; 2]) -> Vec<bool> {
    let drawn = |i: usize, lanes: &mut [u32]| {
        for s in 0..2 {
            if i >= 23 * from && i < 23 * (from + failing[s]) {
                lanes[s] = 1;
            }
        }
    };
    void_flags(&drawn, &|_, _, _| {})
}

// The twin of the tests below that void lane 1: with no change both lanes are live, so the change voids it.
#[test]
fn with_no_change_both_lanes_are_live() {
    assert_eq!(void_flags(&|_, _| {}, &|_, _, _| {}), vec![false, false]);
}

// A bit whose square is zero, or opens to no square, has no root to divide by. The bit is one of m's, whose value no
// later rule reads.
#[test]
fn a_zero_square_or_no_square_voids_its_lane() {
    assert!(is_non_residue(GENERATOR));
    assert_eq!(zero_in_lane_1(FIRST_MASK_BIT), vec![false, true]);
    assert_eq!(generator_in_lane_1(1, FIRST_MASK_BIT, 4), vec![false, true]);
}

// A trit whose cube is zero, or opens to no cube, has no root to divide by.
#[test]
fn a_zero_cube_or_no_cube_voids_its_lane() {
    assert!(cube_root(GENERATOR).is_none());
    assert_eq!(zero_in_lane_1(FIRST_TRIT), vec![false, true]);
    assert_eq!(generator_in_lane_1(2, 0, 8), vec![false, true]);
}

// A zero factor makes the range product zero, which says nothing of its candidate. The spares would hide the loss.
#[test]
fn a_zero_range_product_voids_its_lane() {
    assert_eq!(zero_in_lane_1(FIRST_RANGE_FACTOR), vec![false, true]);
}

// The spares cover 12 failing candidates of xi and 14 of R. One more leaves a coefficient with no value below q.
#[test]
fn too_few_passing_candidates_void_their_lane() {
    assert_eq!(failing_candidates(0, [12, 13]), vec![false, true], "xi");
    assert_eq!(failing_candidates(XI_CANDIDATES, [14, 15]), vec![false, true], "R");
}

// The range test reads the count of ones among bits 13 to 22 and of zeros among bits 0 to 12, which gives 154 cases.
// A clear run gets one candidate of R for each, and R takes in order those below q: all but the 13 with ten ones and a
// low bit set. A second run shows that each bit counts: q - 1 with one low bit set, q first, fails, and 2^23 - 1 with
// one high bit cleared passes. The control leaves the test out, and R takes all candidates.
#[test]
fn the_range_test_passes_exactly_the_candidates_below_q() {
    // Ones and zeros lie in a row from a place that moves with the case.
    let row = |n: u32, from: u32, width: u32| (0..n).map(|i| 1 << ((from + i) % width)).sum::<u32>();
    let counts: Vec<u32> =
        (0..154).map(|c| (row(c / 14, c, 10) << 13) + 8191 - row(c % 14, c / 3, 13)).collect();
    let bits: Vec<u32> =
        (0..23).map(|i| if i < 13 { Q - 1 + (1 << i) } else { (1 << 23) - 1 - (1 << i) }).collect();
    for (cases, plant) in [(&counts, Plant::None), (&bits, Plant::None), (&counts, Plant::NoRange)] {
        let mut program = Attempts::planted(View::clear(), &key().a, plant);
        let mut values = crate::hash::uniforms(&mut stream(b"range", 0), program.fresh());
        for j in 0..CANDIDATES {
            values[23 * j + 22] = Q - 1;
        }
        for (c, case) in cases.iter().enumerate() {
            for i in 0..23 {
                values[23 * (XI_CANDIDATES + c) + i] = if case >> i & 1 == 1 { 1 } else { Q - 1 };
            }
        }
        let mut fresh = Fresh::of(values);
        while !program.done() {
            let shows = program.ask(&mut fresh);
            let out = |s: &crate::shows::Show| match (s.kind, s.value()) {
                (Kind::Keep, v) => Out::Kept(v),
                (Kind::Open, v) => Out::Opened(vec![v], v),
            };
            program.take(&shows.iter().map(out).collect::<Vec<Out>>());
        }
        let r = program.ready();
        let want: Vec<u32> =
            cases.iter().filter(|&&c| c < Q || plant == Plant::NoRange).map(|c| c % Q).collect();
        assert_eq!(cases.len() - want.len(), if plant == Plant::None { 13 } else { 0 });
        assert_eq!((0..want.len()).map(|j| sub(r.x[j], r.d[0][j])).collect::<Vec<u32>>(), want);
        assert!(plant == Plant::NoRange || !r.void[0]);
    }
}

// A zero factor makes a character test open zero, which gives no bit: for both tests of wrap and for the borrow.
#[test]
fn a_zero_character_test_voids_its_lane() {
    let flags = in_parallel(3, |g| zero_in_lane_1(FIRST_TEST_FACTOR + g as usize));
    assert_eq!(flags, vec![vec![false, true]; 3]);
}
