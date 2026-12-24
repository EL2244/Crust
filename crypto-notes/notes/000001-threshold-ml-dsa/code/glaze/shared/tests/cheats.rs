//! The relation and its folding against honest and cheating provers. Masks are shared here by random polynomials.
//! Each false score fails under all rules and passes once its rule is left out.
#![cfg(feature = "lab")]
use glaze::draw::Draw;
use num_bigint::{BigInt, Sign};
use pingo::field::Fe;
use pingo::params::{self, DIM, Derived, ENDS, ENTRIES, FOLD, KAPPA, SIZES, TAILS, at, centre};
use pingo::relation::lab::{self, Dropped};
use pingo::relation::{self, Statement, Witness, rule};
use pingo::{hash, seeds, squares, wire};
use std::sync::OnceLock;

const M: i128 = 1 << 32;

/// The matrix of one rotation.
fn rotation() -> &'static [i32] {
    static ONE: OnceLock<Vec<i32>> = OnceLock::new();
    ONE.get_or_init(|| pingo::latent::twist(&[5; 64], 0, 0, 0).matrix())
}

/// One attempt of an honest signer.
#[derive(Clone)]
struct Case {
    d: Derived,
    c: [i64; 256],
    kappa: [i64; KAPPA],
    a: [i64; DIM],
    u: u64,
    shift: u64,
    shell: usize,
    radius: i64,
    sums: [u16; 13],
    /// The padded score in units of the grid, from the direction before its rounding.
    exact: f64,
}

fn kc(case: &Case) -> Vec<i64> {
    let mut full = [0i64; 256];
    full[..KAPPA].copy_from_slice(&case.kappa);
    (1..KAPPA).for_each(|t| full[256 - t] = -case.kappa[t]);
    let mut k = glaze::ring::mul_sparse(&case.c, &full).to_vec();
    k.push((case.d.b * case.d.b - k.iter().map(|v| v * v).sum::<i64>()).isqrt());
    k
}

/// <k, O v> for the rounded rotation.
fn product<T: Copy + Into<i128>>(k: &[i64], v: &[T]) -> i128 {
    let row = |i: usize| (0..DIM).map(|j| rotation()[i * DIM + j] as i128 * v[j].into()).sum::<i128>();
    (0..DIM).map(|i| k[i] as i128 * row(i)).sum()
}

fn case(row: (usize, usize, usize), r: &mut Draw) -> Case {
    let d = params::derive(&params::row(row.0, row.1, row.2).unwrap());
    let c = loop {
        let mut mu = [0; 64];
        r.fill(&mut mu);
        let c = glaze::fips::challenge(glaze::params::Format::MlDsa65, &mu, &[[0; 256]; 6]).1;
        if glaze::steer::admissible(glaze::params::Format::MlDsa65, &c) {
            break c;
        }
    };
    let mut kappa = [0i64; KAPPA].map(|_| r.below(2 * d.b as u64 / 300) as i64 - d.b / 300);
    kappa[0] = d.b * (10 + r.below(4) as i64) / 100;
    let hat = glaze::latent::fix(r).direction.clone();
    let a = core::array::from_fn(|i| (((hat[i] >> 35) + (r.u64() >> 32) as i128) >> 32) as i64);
    let (u, shift) = (r.u64() >> 32, r.u64() >> (32 + r.below(32)));
    let u = if r.below(2) == 0 {
        u
    } else {
        (r.u64() >> (32 + r.below(32))).wrapping_sub(shift) & (M as u64 - 1)
    };
    let shell = (0..16).rev().find(|&l| (u + shift) % (M as u64) < TAILS[l]).unwrap();
    let low = if shell == 0 { 13 << 12 } else { ENDS[shell - 1] };
    let radius =
        [low, ENDS[shell] - 1, low + r.below((ENDS[shell] - low) as u64) as i64][r.below(8).min(2) as usize];
    let half = params::choose(d.row.t - 1, d.row.f) as u64 / 2;
    let sums = [0u16; 13].map(|_| (half - half.isqrt() + r.below(2 * half.isqrt())) as u16);
    let mut out = Case { d, c, kappa, a, u, shift, shell, radius, sums, exact: 0.0 };
    let fine: Vec<i64> = hat.iter().map(|v| (v >> 40) as i64).collect();
    out.exact =
        -(radius as f64 * product(&kc(&out), &fine) as f64 / 2f64.powi(27) + d.half as f64) / 2f64.powi(63);
    out
}

impl Case {
    fn statement(&self, score: i64) -> Statement<'_> {
        let sent = (score - seeds::mask_of(&self.sums) as i64).rem_euclid(1 << 13) as u16;
        Statement { name: b"a proof", c: &self.c, rotation: rotation(), shift: self.shift, sent }
    }

    fn entries(&self, score: i64) -> (Vec<i128>, bool) {
        let Case { a, u, shell, radius, kappa, sums, .. } = self;
        let w = Witness { a, u: *u, shell: *shell, radius: *radius, kappa, score, sums };
        relation::entries(&self.d, self.statement(score), w)
    }

    /// The score that meets (R8) and (R9) for these entries.
    fn forced(&self, product: i128) -> i64 {
        ((-self.d.half - self.radius as i128 * product + (1 << 62)) >> 63) as i64
    }
}

/// Points at 1 to t of a random polynomial of degree f with this value at 0.
fn share(r: &mut Draw, value: Fe, t: usize, f: usize) -> Vec<Fe> {
    let c: Vec<Fe> = (0..f).map(|_| Fe::of_stream(&r.key())).collect();
    (1..=t as u64).map(|j| c.iter().fold(Fe::ZERO, |s, &x| (s + x) * Fe::small(j)) + value).collect()
}

fn shares(r: &mut Draw, values: &[Fe], t: usize, f: usize) -> Vec<Vec<Fe>> {
    let each: Vec<Vec<Fe>> = values.iter().map(|&v| share(r, v, t, f)).collect();
    (0..t).map(|j| each.iter().map(|s| s[j]).collect()).collect()
}

fn lift<T: Copy + Into<i128>>(v: &[T]) -> Vec<Fe> {
    v.iter().map(|&x| Fe::signed(x.into())).collect()
}

/// Masks of about the true width.
fn masks(r: &mut Draw, d: &Derived) -> Vec<i128> {
    SIZES.iter().map(|&m| ((r.u64() as i128) << 64 | r.u64() as i128) >> (128 - d.bits(m) + 4)).collect()
}

#[test]
fn honest_proofs_meet_sizes_and_pass_on_shares() {
    let mut r = Draw::new("pingo/test", &[b"honest"]);
    let (mut units, mut shells) = (0f64, [0; 16]);
    for i in 0..400 {
        let row = [(5, 7, 3), (7, 10, 4), (17, 25, 17)][i % 3];
        let case = case(row, &mut r);
        let score = case.exact.floor() as i64 + r.below(2) as i64;
        let (x, good) = case.entries(score);
        assert!(good, "{i}");
        shells[case.shell] += 1;
        let mut sum = 0.0;
        for p in (0..ENTRIES).filter(|p| !(at::HALVES..at::CARRY).contains(p)) {
            let far = (x[p] - centre(p)).abs() as f64 / 2f64.powi(SIZES[p] as i32);
            assert!(far < if p < DIM { 16.0 } else { 4.0 }, "entry {p} of {i}: {far}");
            sum += far * far;
        }
        units = units.max(sum);
        // Three steps off, no entries meet the equations.
        assert!(!case.entries(score + 3).1 && !case.entries(score - 3).1);
        if i >= 12 {
            continue;
        }
        let (d, st, mask) = (&case.d, case.statement(score), masks(&mut r, &case.d));
        let (t, f) = (d.row.t, d.row.f);
        let mut v: Vec<i128> = (0..ENTRIES).map(|p| x[p] - centre(p) + mask[p]).collect();
        assert!(wire::masked_fit(&v, &SIZES, d.extra));
        let fold: Vec<Fe> = (0..FOLD).map(|_| Fe::of_stream(&r.key())).collect();
        let mut sent = relation::prove(d, st, &x, &case.kappa, &case.sums, &v, &fold);
        let (pm, pf) = (shares(&mut r, &lift(&mask), t, f), shares(&mut r, &fold, t, f));
        let (pk, ps) = (shares(&mut r, &lift(&case.kappa), t, f), shares(&mut r, &lift(&case.sums), t, f));
        let value = |st: &Statement, v: &[i128], sent: &[Fe; FOLD]| {
            let at = |j: usize| {
                relation::point(d, *st, v, sent, &pm[j], &pf[j], &pk[j], ps[j][..].try_into().unwrap())
            };
            seeds::lagrange(t).iter().enumerate().fold(Fe::ZERO, |s, (j, &l)| s + l * at(j))
        };
        assert_eq!(value(&st, &v, &sent), Fe::ZERO);
        // A change of any part of what was sent shows.
        assert_ne!(value(&Statement { name: b"another", ..case.statement(score) }, &v, &sent), Fe::ZERO);
        assert_ne!(value(&Statement { shift: case.shift ^ 1, ..case.statement(score) }, &v, &sent), Fe::ZERO);
        assert_ne!(value(&case.statement(score + 1), &v, &sent), Fe::ZERO);
        for p in [i, at::U, at::WRAP + 4 * i, ENTRIES - 1 - i] {
            v[p] += 1;
            assert_ne!(value(&st, &v, &sent), Fe::ZERO);
            v[p] -= 1;
        }
        for p in [i, FOLD - 1 - i] {
            sent[p] = sent[p] + Fe::ONE;
            assert_ne!(value(&st, &v, &sent), Fe::ZERO);
            sent[p] = sent[p] - Fe::ONE;
        }
    }
    eprintln!("largest sum of squared distances over sizes {units:.1}; shells {shells:?}");
    assert!(units < 292.0 && shells.iter().all(|&n| n > 0));
}

fn big(x: Fe) -> BigInt {
    BigInt::from_bytes_le(Sign::Plus, &x.encode())
}

fn small(x: &BigInt) -> Fe {
    let p: BigInt = (BigInt::from(1) << 255) - 19;
    let mut b = ((x % &p + &p) % &p).to_bytes_le().1;
    b.resize(32, 0);
    Fe::decode(&b.try_into().unwrap()).unwrap()
}

/// Whether each masked field value is an integer that fits its length.
fn fits(d: &Derived, masked: &[Fe]) -> bool {
    (0..ENTRIES)
        .all(|p| big(masked[p] + Fe::signed(1 << (d.bits(SIZES[p]) - 1))).bits() <= d.bits(SIZES[p]) as u64)
}

/// Whether entries pass for a claimed score with some rules left out. aim may change them once it has the weights
/// that the leaf alone would give.
fn passes(
    case: &Case,
    score: i64,
    x: &[Fe],
    off: Dropped,
    lengths: bool,
    aim: &dyn Fn(&mut [Fe], &[Fe]),
) -> bool {
    let mut r = Draw::new("pingo/test", &[b"masks"]);
    let (d, st, mask) = (&case.d, case.statement(score), lift(&masks(&mut r, &case.d)));
    let hide = |x: &[Fe]| (0..ENTRIES).map(|p| x[p] - Fe::signed(centre(p)) + mask[p]).collect::<Vec<Fe>>();
    let mut x = x.to_vec();
    let early = lab::weights(&st, &hide(&x), Dropped { late: true, ..off }).1;
    aim(&mut x, &early);
    let (v, kappa, sums) = (hide(&x), lift(&case.kappa), lift(&case.sums));
    let fold: Vec<Fe> = (0..FOLD).map(|_| Fe::of_stream(&r.key())).collect();
    let sent = lab::prove(d, &st, &x, &kappa, &sums, &v, &fold, off);
    (!lengths || fits(d, &v)) && lab::point(d, &st, &v, &sent, &mask, &fold, &kappa, &sums, off) == Fe::ZERO
}

/// Entries x for a claimed score fail under all rules, and under all but any one of those named, and pass with the
/// named equations left out. The claim lies at least this many steps from the honest score.
fn play(what: &str, case: &Case, honest: f64, score: i64, x: &[i128], named: &[usize], steps: f64) {
    let off = |skip: usize| Dropped {
        equations: named.iter().filter(|&&e| e != skip).fold(0, |s, e| s | 1 << e),
        late: false,
    };
    let run = |off| passes(case, score, &lift(x), off, true, &|_, _| {});
    eprintln!("{what}: {:.2} nats in place of {:.2}", score as f64 / 369.33, honest / 369.33);
    assert!((score as f64 - honest).abs() >= steps, "{what}: the claim is near the honest score");
    assert!(!run(Dropped::default()), "{what} passes all rules");
    assert!(named.iter().all(|&e| !run(off(e))), "{what} passes a rule that should stop it");
    assert!(run(off(usize::MAX)), "{what} fails with its rule left out");
}

/// Gap and roots of (R8) and (R9) for a score, from the product and radius that stand in x.
fn regap(case: &Case, score: i64, x: &mut [i128]) {
    x[at::GAP] = ((score as i128) << 63) + case.d.half + x[at::RADIUS] * x[at::PRODUCT];
    let (below, above) = (case.d.tolerance - x[at::GAP], case.d.tolerance + x[at::GAP]);
    x[at::SQUARES + 16..].copy_from_slice(&squares::rest(below as u128, above as u128));
}

#[test]
fn each_false_score_passes_only_without_its_rule() {
    let mut r = Draw::new("pingo/test", &[b"cheats"]);
    // A case with a low shell, and a score and a pad term away from zero, so that each cheat gains something.
    let c = loop {
        let c = case((7, 10, 4), &mut r);
        let k = kc(&c);
        let mut last = vec![0; DIM];
        last[256] = k[256];
        let far = |x: i128| (x * c.radius as i128).abs() >> 63 > 8;
        if c.shell == 0 && c.radius < ENDS[0] - 99 && far(product(&k, &c.a)) && far(product(&last, &c.a)) {
            break c;
        }
    };
    let honest = c.exact.round() as i64;
    assert!(passes(&c, honest, &lift(&c.entries(honest).0), Dropped::default(), true, &|_, _| {}));
    let (three, nine) = (1108, -3324);
    play("three nats", &c, c.exact, three, &c.entries(three).0, &[rule::BOUND], 900.0);
    play("minus nine nats", &c, c.exact, nine, &c.entries(nine).0, &[rule::BOUND], 900.0);

    let mut x = c.entries(three).0;
    x[at::GAP] = 0;
    let tolerance = c.d.tolerance as u128;
    x[at::SQUARES + 16..].copy_from_slice(&squares::rest(tolerance, tolerance));
    play("a gap of zero", &c, c.exact, three, &x, &[rule::GAP], 900.0);

    let mut x = c.entries(three).0;
    x[at::PRODUCT] = -(((three as i128) << 63) + c.d.half) / c.radius as i128;
    regap(&c, three, &mut x);
    play("a product to fit", &c, c.exact, three, &x, &[rule::PRODUCT], 900.0);

    let again = |what: &str, cheat: &Case, named: usize, steps: f64| {
        let score = cheat.forced(product(&kc(cheat), &cheat.a));
        play(what, cheat, c.exact, score, &cheat.entries(score).0, &[named], steps);
    };
    again(
        "a direction thirty times too long",
        &Case { a: c.a.map(|v| 30 * v), ..c.clone() },
        rule::NORM,
        200.0,
    );
    again("the top shell", &Case { shell: 15, radius: 24 << 12, ..c.clone() }, rule::RANK, 4.0);
    again("a radius of 200", &Case { radius: 200 << 12, ..c.clone() }, rule::RADIUS, 90.0);

    // Pads other than the root: of the other sign, and twenty times too long.
    let k = kc(&c);
    let room = (c.d.b * c.d.b - k[..256].iter().map(|v| v * v).sum::<i64>()) as i128;
    for (what, times, named) in
        [("the pad's other sign", -1, rule::PAD_SHORT), ("a long pad", 20, rule::PAD_LONG)]
    {
        let mut other = k.clone();
        other[256] *= times;
        let score = c.forced(product(&other, &c.a));
        let mut x = c.entries(score).0;
        (x[at::PAD], x[at::PRODUCT]) = (other[256] as i128, product(&other, &c.a));
        regap(&c, score, &mut x);
        if times > 0 {
            // (R6) then asks for three squares of a longer number, which a search from the top finds.
            let n = 4 * (2 * x[at::PAD] - room + x[at::PAD] * x[at::PAD]) + 1;
            let found = (0..).map(|j| n.isqrt() - j).find_map(|y| {
                let m = n - y * y;
                (0..=m.isqrt())
                    .find(|u| (m - u * u).isqrt().pow(2) == m - u * u)
                    .map(|u| [y, u, (m - u * u).isqrt()])
            });
            x[at::SQUARES + 13..at::SQUARES + 16].copy_from_slice(&found.unwrap());
        }
        play(what, &c, c.exact, score, &x, &[named], 16.0);
    }

    // Shell "bits" 91, -120 and 30 keep the rank's bound and lift the end of the shell to 213.
    let wide = Case { radius: 91 * ENDS[0] - 120 * ENDS[1] + 30 * ENDS[15], ..c.clone() };
    let score = wide.forced(product(&k, &c.a));
    let mut x = wide.entries(score).0;
    (x[at::SHELL], x[at::SHELL + 14]) = (-120, 30);
    let rank = (c.u + c.shift) as i128 % M;
    let n = 4 * rank * (M + 29 - rank) + 1;
    x[at::SQUARES + 3..at::SQUARES + 7].copy_from_slice(&squares::four(n as u64));
    let named = [rule::SHELL, rule::SHELL + 1, rule::SHELL + 15];
    play("shell bits that are no bits", &wide, c.exact, score, &x, &named, 90.0);

    // The sent score is 1,108 steps too high, and the lowest bit of the mask takes them back.
    let mut x = c.entries(honest).0;
    let high = honest + 1108;
    x[at::CARRY] = c.entries(high).0[at::CARRY];
    x[at::HALVES] += 554;
    play("a mask bit that is no bit", &c, c.exact, high, &x, &[rule::BIT], 900.0);
}

#[test]
fn lengths_and_the_first_call_are_needed() {
    let c = case((7, 10, 4), &mut Draw::new("pingo/test", &[b"rules"]));
    let three = 1108;
    let x = lift(&c.entries(three).0);
    let want = Fe::signed(c.d.tolerance) * Fe::signed(c.d.tolerance) - x[at::GAP] * x[at::GAP];
    // With no length, the rest z of (R9) takes any value.
    let mut long = x.clone();
    long[at::SQUARES + 18] = want;
    assert!(!passes(&c, three, &long, Dropped::default(), true, &|_, _| {}));
    assert!(passes(&c, three, &long, Dropped::default(), false, &|_, _| {}));
    // With the weights known early, a change of the product by s moves the batch by a known multiple of s. Euclid's
    // steps find a short s for which (R9) asks a short positive number, and all entries keep their lengths.
    let aim = |x: &mut [Fe], b: &[Fe]| {
        let ratio = (b[rule::GAP] * x[at::RADIUS] - b[rule::PRODUCT]) * b[rule::BOUND].inverse();
        let (mut r0, mut r1): (BigInt, BigInt) = ((BigInt::from(1) << 255) - 19, big(ratio));
        let (mut s0, mut s1) = (BigInt::from(0), BigInt::from(1));
        let (mut goal, mut s) = (big(want), BigInt::from(0));
        while r1.bits() > 180 {
            let times = &goal / &r1;
            (goal, s) = (goal - &times * &r1, s + &times * &s1);
            let q = &r0 / &r1;
            (r0, r1) = (r1.clone(), r0 - &q * r1);
            (s0, s1) = (s1.clone(), s0 - q * s1);
        }
        let y1 = goal.sqrt();
        let y2 = (&goal - &y1 * &y1).sqrt();
        let z = &goal - &y1 * &y1 - &y2 * &y2;
        x[at::PRODUCT] = x[at::PRODUCT] + small(&s);
        x[at::SQUARES + 16..].copy_from_slice(&[small(&y1), small(&y2), small(&z)]);
    };
    assert!(!passes(&c, three, &x, Dropped::default(), true, &aim));
    assert!(passes(&c, three, &x, Dropped { late: true, equations: 0 }, true, &aim));
}

/// Scores travel modulo 2^13 and the relation holds modulo P. A carry that moves the score by a multiple of 2^13 misses
/// (R8) or (R9), and each value that wraps modulo P is too long.
#[test]
fn wraps_through_carry_halves_and_gap() {
    let mut r = Draw::new("pingo/test", &[b"wraps"]);
    for row in [(5, 7, 3), (17, 25, 17)] {
        let c = case(row, &mut r);
        let honest = c.exact.round() as i64;
        let x = c.entries(honest).0;
        let run = |score, x: &[Fe], equations, lengths| {
            passes(&c, score, x, Dropped { equations, late: false }, lengths, &|_, _| {})
        };
        assert!(run(honest, &lift(&x), 0, true));
        for j in [-1i128, 1, 2, 1 << 30] {
            let mut moved = x.clone();
            moved[at::CARRY] -= j;
            assert!(!run(honest, &lift(&moved), 0, true) && run(honest, &lift(&moved), 1 << rule::GAP, true));
            moved[at::GAP] += j << 76;
            assert!(
                !run(honest, &lift(&moved), 0, true) && run(honest, &lift(&moved), 1 << rule::BOUND, true)
            );
        }
        let only_without_lengths = |score, x: &[Fe]| !run(score, x, 0, true) && run(score, x, 0, false);
        for shift in [1019, 1108, -3324] {
            // The carry takes the shift back as a multiple of 2^-13.
            let high = honest + shift;
            let mut wrapped = lift(&x);
            wrapped[at::CARRY] = Fe::signed(c.entries(high).0[at::CARRY])
                + Fe::signed(shift.into()) * Fe::small(8192).inverse();
            assert!(only_without_lengths(high, &wrapped));
            // The true gap of the false score, with the roots of Theta^2 - eta^2 + P.
            let mut wrapped = lift(&c.entries(high).0);
            let goal =
                big(Fe::signed(c.d.tolerance) * Fe::signed(c.d.tolerance)
                    - wrapped[at::GAP] * wrapped[at::GAP]);
            let y1 = goal.sqrt();
            let y2 = (&goal - &y1 * &y1).sqrt();
            let z = &goal - &y1 * &y1 - &y2 * &y2;
            wrapped[at::SQUARES + 16..].copy_from_slice(&[small(&y1), small(&y2), small(&z)]);
            assert!(only_without_lengths(high, &wrapped));
        }
        // A half that moves by 1/2 turns the top bit of the mask over, which moves the score by 11 nats.
        let (high, mut wrapped) = (honest + 4096, lift(&x));
        let down = c.sums[12] as i128 & 1;
        wrapped[at::HALVES + 12] =
            wrapped[at::HALVES + 12] + Fe::signed(2 * down - 1) * Fe::small(2).inverse();
        wrapped[at::CARRY] = Fe::signed(c.entries(high).0[at::CARRY] + 1 - down);
        assert!(only_without_lengths(high, &wrapped));
    }
}

/// With each entry at the largest size that lengths and masks allow, (R8) and (R9) stay below P.
#[test]
fn no_entries_within_their_lengths_reach_the_prime() {
    for row in params::ROWS {
        let d = params::derive(&row);
        let sets = params::choose(row.t - 1, row.f);
        let most = |p: usize| -> BigInt {
            let step = BigInt::from(1) << (SIZES[p] as u32 + params::STEP_BITS);
            (BigInt::from(1) << (d.bits(SIZES[p]) - 1)) + step * 17 * sets + centre(p)
        };
        let last = at::SQUARES + 16;
        let bound = most(at::GAP).pow(2) + most(last).pow(2) + most(last + 1).pow(2) + most(last + 2);
        let score: BigInt = (most(at::CARRY) << 13) + (1 << 14);
        let gap: BigInt = most(at::GAP) + (score << 63) + d.half + most(at::RADIUS) * most(at::PRODUCT);
        assert!((bound + BigInt::from(d.tolerance).pow(2)).bits() <= 251 && gap.bits() <= 251);
    }
}

/// The first call reads each of the 311 masked entries: a change of one entry with its mask leaves the values as
/// they are, and moves the weights of prover and checker.
#[test]
fn the_first_call_reads_all_entries() {
    let mut r = Draw::new("pingo/test", &[b"first"]);
    let c = case((5, 7, 3), &mut r);
    let score = c.exact.round() as i64;
    let (st, x, mask) = (c.statement(score), c.entries(score).0, masks(&mut r, &c.d));
    let v: Vec<i128> = (0..ENTRIES).map(|p| x[p] - centre(p) + mask[p]).collect();
    let fold: Vec<Fe> = (0..FOLD).map(|_| Fe::of_stream(&r.key())).collect();
    let prove = |v: &[i128]| relation::prove(&c.d, st, &x, &c.kappa, &c.sums, v, &fold);
    let (sent, kappa, sums) = (prove(&v), lift(&c.kappa), lift(&c.sums));
    let point = |v: &[i128], mask: &[i128], sent: &[Fe; FOLD]| {
        relation::point(&c.d, st, v, sent, &lift(mask), &fold, &kappa, sums[..].try_into().unwrap())
    };
    assert_eq!(point(&v, &mask, &sent), Fe::ZERO);
    for p in 0..ENTRIES {
        let (mut v, mut mask) = (v.clone(), mask.clone());
        (v[p], mask[p]) = (v[p] + 1, mask[p] + 1);
        assert!(point(&v, &mask, &sent) != Fe::ZERO && point(&v, &mask, &prove(&v)) == Fe::ZERO, "{p}");
    }
}

/// The check value is affine in the last value if gamma does not read it, and a prover could then solve for zero.
#[test]
fn the_last_value_cannot_be_solved_after_gamma() {
    let mut r = Draw::new("pingo/test", &[b"gamma"]);
    let c = case((5, 7, 3), &mut r);
    let score = c.exact.round() as i64;
    let (x, mask) = (c.entries(score).0, masks(&mut r, &c.d));
    let v: Vec<i128> = (0..ENTRIES).map(|p| x[p] - centre(p) + mask[p]).collect();
    let fold: Vec<Fe> = (0..FOLD).map(|_| Fe::of_stream(&r.key())).collect();
    let (kappa, sums) = (lift(&c.kappa), lift(&c.sums));
    for lie in [0, 1000] {
        let st = c.statement(score + lie);
        let mut sent = relation::prove(&c.d, st, &x, &c.kappa, &c.sums, &v, &fold);
        let point = |sent: &[Fe; FOLD]| {
            relation::point(&c.d, st, &v, sent, &lift(&mask), &fold, &kappa, sums[..].try_into().unwrap())
        };
        assert_eq!(point(&sent) == Fe::ZERO, lie == 0);
        let mut at = |value: Fe| {
            sent[FOLD - 1] = value;
            point(&sent)
        };
        let (a, b) = (at(Fe::ZERO), at(Fe::ONE));
        assert_ne!(at(-(a * (b - a).inverse())), Fe::ZERO);
    }
}

/// The coins by the words of the specification. A point is affine in each field mask, and its slope shows the coins.
#[test]
fn the_coins_follow_the_chain_of_calls() {
    let mut r = Draw::new("pingo/test", &[b"chain"]);
    let c = case((5, 7, 3), &mut r);
    let st = c.statement(77);
    let v = masks(&mut r, &c.d);
    let mut random = |count: usize| -> Vec<Fe> { (0..count).map(|_| Fe::of_stream(&r.key())).collect() };
    let (mask, fold, kappa, sums) = (random(ENTRIES), random(FOLD), random(KAPPA), random(13));
    let sent: [Fe; FOLD] = random(FOLD).try_into().unwrap();
    let point =
        |fold: &[Fe]| relation::point(&c.d, st, &v, &sent, &mask, fold, &kappa, sums[..].try_into().unwrap());
    let slope = |p: usize| {
        let mut moved = fold.clone();
        moved[p] = moved[p] + Fe::ONE;
        point(&moved) - point(&fold)
    };
    let bytes: Vec<u8> = v.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut h = hash::digest("pingo/fold", &[&[0], st.name, &st.sent.to_le_bytes(), &bytes]);
    let mut coins = Vec::new();
    for l in 0..9 {
        let (low, high) = (sent[2 * l].encode(), sent[2 * l + 1].encode());
        let mut s = hash::xof("pingo/fold", &[&[l as u8 + 1], &h, &low, &high]);
        s.squeeze(&mut h);
        coins.push(hash::field(&mut s));
    }
    let gamma = hash::field(&mut hash::xof("pingo/fold", &[&[10], &h, &sent[18].encode()]));
    let (mut later, half) = (-Fe::ONE, Fe::small(2).inverse());
    for l in (0..9).rev() {
        let t = coins[l];
        assert_eq!(slope(2 * l + 1), later * t * (t - Fe::ONE) * half, "{l}");
        later = -(later * t * (t - Fe::small(2)));
    }
    // The last mask stands at position 436 of X.
    let factor = |l: usize| if (436 >> (8 - l)) & 1 == 1 { coins[l] } else { Fe::ONE - coins[l] };
    assert_eq!(slope(18), (0..9).fold(gamma, |w, l| w * factor(l)));
}

/// The prover's own test refuses a shell past the last, a sent score that does not fit the mask, and a radius for which
/// the scan finds no squares, each beside a twin.
#[test]
fn the_prover_refuses_on_each_part_of_its_test() {
    let c = case((5, 7, 3), &mut Draw::new("pingo/test", &[b"parts"]));
    let good = |c: &Case| c.entries(c.forced(product(&kc(c), &c.a))).1;
    let zero = Case { u: 0, shift: 0, radius: 0, ..c.clone() };
    assert!(good(&Case { shell: 15, ..zero.clone() }) && !good(&Case { shell: 16, ..zero.clone() }));
    let (score, Case { a, u, shell, radius, kappa, sums, .. }) = (c.exact.round() as i64, &c);
    let w = Witness { a, u: *u, shell: *shell, radius: *radius, kappa, score, sums };
    assert!(relation::entries(&c.d, c.statement(score), w).1);
    assert!(!relation::entries(&c.d, c.statement(score + 1), w).1);
    // Short directions: 8200^2 - 8183^2 - 127^2 is 2^18 + 238, past the range of (R1).
    let short = |third: i64| {
        let mut a = [0; DIM];
        (a[0], a[1], a[2]) = (8183, 127, third);
        good(&Case { a, ..c.clone() })
    };
    assert!((0..16).all(|x| !short(x)) && (16..32).all(short));
    let long = |second: i64| {
        let mut a = [0; DIM];
        (a[0], a[1]) = (8200, second);
        good(&Case { a, ..c.clone() })
    };
    assert!(long(0) && (1..16).all(|x| !long(x)));
    let (shell, radius) = (1, 2642);
    let n = (4 * radius * (ENDS[shell] - radius) + 1) as u64;
    assert_ne!(squares::three(n, squares::RADIUS).iter().map(|y| y * y).sum::<i128>(), n as i128);
    assert!(
        !good(&Case { shell, radius, ..zero.clone() }) && good(&Case { shell, radius: radius + 1, ..zero })
    );
}

/// The same test refuses a rank past its shell, a radius below zero or past the end of its shell, and a kappa c longer
/// than B, each one step from a twin. The two ranges of the pad need a B above those of the rows.
#[test]
fn the_prover_tests_rank_radius_room_and_pad() {
    let c = case((5, 7, 3), &mut Draw::new("pingo/test", &[b"parts"]));
    let zero = Case { u: 0, shift: 0, radius: 0, ..c };
    let good = |c: &Case| c.entries(c.forced(product(&kc(c), &c.a))).1;
    for shell in 1..16 {
        let rank = |u| good(&Case { shell, u, ..zero.clone() });
        assert!(rank(TAILS[shell] - 1) && !rank(TAILS[shell]), "{shell}");
        let radius = |radius| good(&Case { shell, radius, ..zero.clone() });
        assert!(radius(ENDS[shell]) && !radius(ENDS[shell] + 1) && !radius(-1), "{shell}");
    }
    let long: i64 = kc(&zero)[..256].iter().map(|v| v * v).sum();
    let under = |b: i64| Case { d: Derived { b, ..zero.d }, ..zero.clone() }.entries(zero.forced(0)).1;
    let least = (long - 1).isqrt() + 1;
    assert!(under(least) && !under(least - 1));
    let past = |b: i64| {
        let (room, pad) = (b * b - long, (b * b - long).isqrt());
        (room - pad * pad >= 1 << 22, 2 * pad - room + pad * pad >= 1 << 22)
    };
    for (ends, holds) in [((false, false), true), ((true, false), false), ((false, true), false)] {
        let b = (5 << 19..1 << 22).step_by(997).find(|&b| past(b) == ends).unwrap();
        assert_eq!(under(b), holds, "{ends:?}");
    }
}

/// One value that is no bit, at each of the 16 shell bits and 13 mask bits in turn: only its own equation stops it.
#[test]
fn each_bit_has_its_equation() {
    let c = case((7, 10, 4), &mut Draw::new("pingo/test", &[b"each"]));
    let alone = |c: &Case, score: i64, x: &[i128], equation: usize| {
        let run =
            |equations| passes(c, score, &lift(x), Dropped { equations, late: false }, true, &|_, _| {});
        !run(0) && !run(!(1 << equation)) && run(1 << equation)
    };
    // At rank 0 and radius 0 the ranges hold for any shell bits. e_0 is 1 less the sum of the others.
    let zero = Case { u: 0, shift: 0, radius: 0, shell: 0, ..c.clone() };
    let score = zero.forced(0);
    for j in 0..16 {
        let (mut x, good) = zero.entries(score);
        x[at::SHELL + j % 15] = 1;
        x[at::SHELL + (j + 14) % 15] = if j == 0 { 1 } else { -1 };
        assert!(good && alone(&zero, score, &x, rule::SHELL + j), "e_{j}");
    }
    // The sent score rises by 2^(l + 1), and beta_l falls by 2.
    let (honest, mask) = (c.exact.round() as i64, seeds::mask_of(&c.sums) as i64);
    for l in 0..13 {
        let (high, mut x) = (honest + (2 << l), c.entries(honest).0);
        x[at::HALVES + l] += 1;
        x[at::CARRY] = (((high - mask).rem_euclid(8192) + mask - high) >> 13) as i128;
        assert!(alone(&c, high, &x, rule::BIT + l), "beta_{l}");
    }
}
