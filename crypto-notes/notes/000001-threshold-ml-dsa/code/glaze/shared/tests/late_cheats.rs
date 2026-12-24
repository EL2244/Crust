//! The relation under late binding, alone: honest proofs pass, and a signer that picks its score after the challenge
//! moves it by a few steps at most. Each larger move fails under all rules, and passes with its rule left out and
//! under the plain relation.
#![cfg(feature = "lab")]
use glaze::draw::Draw;
use pingo::field::Fe;
use pingo::latent::{self, Twist};
use pingo::params::{self, DIM, Derived, FOLD, KAPPA, SHELLS, TAILS, at};
use pingo::relation::late::lab::{self, Dropped};
use pingo::relation::late::{self, ENTRIES, LEAF, RADII, SIZES, centre};
use pingo::relation::{self, Statement, Witness};
use pingo::{score, seeds, squares, wire};

/// One attempt of an honest signer, with its true score.
struct Case {
    d: Derived,
    c: [i64; 256],
    kappa: [i64; KAPPA],
    fixed: latent::Fixed,
    radii: [i64; SHELLS],
    shell: usize,
    shift: u64,
    matrix: Vec<i32>,
    sums: [u16; 13],
    score: i64,
}

fn whole(kappa: &[i64; KAPPA]) -> [i64; 256] {
    core::array::from_fn(|t| {
        if t < 128 {
            kappa[t]
        } else if t == 128 {
            0
        } else {
            -kappa[256 - t]
        }
    })
}

/// A case whose rank lies in a given shell, at its least, its greatest or a middle value.
fn case(row: (usize, usize, usize), shell: usize, twist: &Twist, r: &mut Draw) -> Case {
    let d = params::derive(&params::row(row.0, row.1, row.2).unwrap());
    let format = glaze::params::Format::MlDsa65;
    let c = loop {
        let mut mu = [0; 64];
        r.fill(&mut mu);
        let c = glaze::fips::challenge(format, &mu, &[[0; 256]; 6]).1;
        if glaze::steer::admissible(format, &c) {
            break c;
        }
    };
    let mut kappa = [0i64; KAPPA].map(|_| r.below(2 * d.b as u64 / 300) as i64 - d.b / 300);
    kappa[0] = d.b * (10 + r.below(4) as i64) / 100;
    let (mut fixed, mut radii) = (latent::fix(r), [0; SHELLS]);
    latent::late::radii(r, &mut radii);
    let least = if shell < 15 { TAILS[shell + 1] } else { 0 };
    let rank = [least, TAILS[shell] - 1, least + r.below(TAILS[shell] - least)][r.below(4).min(2) as usize];
    fixed.u = rank.wrapping_sub(twist.shift) & 0xffff_ffff;
    let l = latent::late::draw(&fixed, &radii, twist);
    let score = score::rounded(r, &d, &whole(&kappa), &c, &l).unwrap();
    let half = params::choose(d.row.t - 1, d.row.f) as u64 / 2;
    let sums = [0u16; 13].map(|_| (half - half.isqrt() + r.below(2 * half.isqrt())) as u16);
    let (radii, shift, matrix) = (*latent::late::rounded(&radii), twist.shift, twist.matrix());
    Case { d, c, kappa, fixed, radii, shell: l.shell, shift, matrix, sums, score }
}

fn lift<T: Copy + Into<i128>>(v: &[T]) -> Vec<Fe> {
    v.iter().map(|&x| Fe::signed(x.into())).collect()
}

impl Case {
    fn statement(&self, score: i64) -> Statement<'_> {
        let sent = (score - seeds::mask_of(&self.sums) as i64).rem_euclid(1 << 13) as u16;
        Statement { name: b"a proof", c: &self.c, rotation: &self.matrix, shift: self.shift, sent }
    }

    fn witness(&self, shell: usize, radius: i64, score: i64) -> Witness<'_> {
        let (a, u) = (&self.fixed.a, self.fixed.u);
        Witness { a, u, shell, radius, kappa: &self.kappa, score, sums: &self.sums }
    }

    fn entries(&self, shell: usize, radius: i64, score: i64) -> (Vec<i128>, bool) {
        let w = self.witness(shell, radius, score);
        let (x, good) = late::entries(&self.d, self.statement(score), w, &self.radii);
        (x.to_vec(), good)
    }

    /// The score that meets (R8) and (R9) at this radius.
    fn forced(&self, radius: i64) -> i64 {
        let product = self.entries(self.shell, radius, 0).0[at::PRODUCT + SHELLS];
        ((-self.d.half - radius as i128 * product + (1 << 62)) >> 63) as i64
    }

    /// Whether entries pass for a claimed score, for one checker that holds the masks.
    fn passes(&self, score: i64, x: &[i128], off: Dropped) -> bool {
        let mut r = Draw::new("pingo/test", &[b"masks"]);
        let wide = |m: u8| ((r.u64() as i128) << 64 | r.u64() as i128) >> (128 - self.d.bits(m) + 4);
        let mask: Vec<i128> = SIZES.iter().copied().map(wide).collect();
        let v: Vec<i128> = (0..ENTRIES).map(|p| x[p] - centre(p) + mask[p]).collect();
        let fold: Vec<Fe> = (0..FOLD).map(|_| Fe::of_stream(&r.key())).collect();
        let (st, kappa, sums) = (self.statement(score), lift(&self.kappa), lift(&self.sums));
        let sent = lab::prove(&self.d, st, x, &kappa, &sums, &v, &fold, off);
        if !off.lower && !off.pick {
            let w = self.witness(0, 0, score);
            assert_eq!(sent, *late::prove(&self.d, st, w, x, &v, &fold));
            let sums = sums[..].try_into().unwrap();
            let point = late::point(&self.d, st, &v, &sent, &lift(&mask), &fold, &kappa, sums);
            assert_eq!(point, lab::point(&self.d, st, &v, &sent, &lift(&mask), &fold, &kappa, sums, off));
        }
        wire::masked_fit(&v, &SIZES, self.d.extra)
            && lab::point(&self.d, st, &v, &sent, &lift(&mask), &fold, &kappa, &sums, off) == Fe::ZERO
    }
}

#[test]
fn honest_proofs_meet_sizes_and_pass() {
    let (mut r, twist) = (Draw::new("pingo/test", &[b"late honest"]), latent::twist(&[5; 64], 0, 0, 0));
    let mut units = 0f64;
    for i in 0..160 {
        let case = case([(5, 7, 3), (7, 10, 4), (17, 25, 17)][i % 3], i % SHELLS, &twist, &mut r);
        let (x, good) = case.entries(case.shell, case.radii[case.shell], case.score);
        assert!(good && case.shell == i % SHELLS, "{i}");
        let mut sum = 0.0;
        let halves = at::HALVES + SHELLS..at::CARRY + SHELLS;
        for p in (0..ENTRIES).filter(|p| !halves.contains(p)) {
            let far = (x[p] - centre(p)).abs() as f64 / 2f64.powi(SIZES[p] as i32);
            let most = if p < DIM {
                16.0
            } else if (RADII..LEAF).contains(&p) {
                2.0
            } else {
                4.0
            };
            assert!(far < most, "entry {p} of {i}: {far}");
            sum += far * far;
        }
        units = units.max(sum);
        assert!(i >= 32 || case.passes(case.score, &x, Dropped::default()));
        // The prover's own test refuses the own radius less one step, and another shell with its radius.
        let other = (case.shell + 1) % SHELLS;
        let radius = case.radii[case.shell] - 1;
        assert!(!case.entries(case.shell, radius, case.forced(radius)).1);
        assert!(!case.entries(other, case.radii[other], case.forced(case.radii[other])).1);
    }
    assert!(units < 297.0, "{units}");
}

/// A masked entry and its mask move together, so the entry stays. The proof fails only if the first call reads it.
#[test]
fn the_first_call_reads_each_masked_entry() {
    let (mut r, twist) = (Draw::new("pingo/test", &[b"late first"]), latent::twist(&[7; 64], 0, 0, 0));
    let c = case((5, 7, 3), 4, &twist, &mut r);
    let (st, w) = (c.statement(c.score), c.witness(c.shell, c.radii[c.shell], c.score));
    let x = c.entries(c.shell, w.radius, c.score).0;
    let mut v: Vec<i128> = (0..ENTRIES).map(|p| x[p] - centre(p)).collect();
    let (mut mask, fold) = (vec![Fe::ZERO; ENTRIES], [Fe::ONE; FOLD]);
    let sent = late::prove(&c.d, st, w, &x, &v, &fold);
    let (kappa, sums) = (lift(&c.kappa), lift(&c.sums)[..].try_into().unwrap());
    assert_eq!(late::point(&c.d, st, &v, &sent, &mask, &fold, &kappa, &sums), Fe::ZERO);
    for p in 0..ENTRIES {
        (v[p], mask[p]) = (v[p] + 1, Fe::ONE);
        assert_ne!(late::point(&c.d, st, &v, &sent, &mask, &fold, &kappa, &sums), Fe::ZERO, "{p}");
        (v[p], mask[p]) = (v[p] - 1, Fe::ZERO);
    }
}

/// A listed radius that differs from the proved one misses the last equation, and no other.
#[test]
fn the_rule_on_radii_has_a_weight_of_its_own() {
    let (mut r, twist) = (Draw::new("pingo/test", &[b"late weight"]), latent::twist(&[8; 64], 0, 0, 0));
    let c = case((5, 7, 3), 4, &twist, &mut r);
    let mut x = c.entries(c.shell, c.radii[c.shell], c.score).0;
    let missed = |x: &[i128]| -> Vec<usize> {
        let misses = |&e: &usize| {
            let b: Vec<Fe> = (0..late::EQUATIONS).map(|i| Fe::small((i == e) as u64)).collect();
            let (kappa, sums) = (lift(&c.kappa), lift(&c.sums));
            let claim = late::claim(&c.d, c.statement(c.score), &b, &lift(x), &kappa, &sums, Fe::ZERO);
            claim.x.iter().zip(&claim.y).fold(Fe::ZERO, |s, (&x, &y)| s + x * y) != claim.z
        };
        (0..late::EQUATIONS).filter(misses).collect()
    };
    assert_eq!(missed(&x), []);
    x[RADII + c.shell] += 1;
    assert_eq!(missed(&x), [late::EQUATIONS - 1]);
}

/// The centres of the radii, from Table 3 of the specification.
#[test]
fn radii_are_centred_between_the_ends_of_their_shells() {
    let ends = [
        63_636, 65_579, 66_504, 67_542, 68_525, 69_432, 70_491, 71_416, 72_454, 73_427, 74_743, 76_474,
        78_477, 81_068, 84_377, 98_377,
    ];
    for l in 0..SHELLS {
        assert_eq!(centre(RADII + l), (if l == 0 { 1 << 15 } else { ends[l - 1] - 1 } + ends[l]) / 2);
    }
}

#[test]
fn a_late_score_moves_by_a_few_steps_at_most() {
    let (mut r, twist) = (Draw::new("pingo/test", &[b"late moves"]), latent::twist(&[6; 64], 0, 0, 0));
    let c = loop {
        let c = case((7, 10, 4), 12, &twist, &mut r);
        if c.score < -60 {
            break c;
        }
    };
    let (all, radius) = (Dropped::default(), c.radii[c.shell]);
    let most = ((2 * c.d.tolerance + (1 << 30)) >> 63) as i64;
    let moves: Vec<i64> =
        (-6..=6).filter(|m| c.passes(c.score + m, &c.entries(c.shell, radius, c.score + m).0, all)).collect();
    assert!(most == 3 && moves.contains(&0) && moves.iter().all(|m| m.abs() <= most), "{moves:?}");
    let plain =
        |shell, radius, score| relation::entries(&c.d, c.statement(score), c.witness(shell, radius, score));

    // The radius of shell 0, with the roots of the plain (R3).
    let score = c.forced(c.radii[0]);
    let (mut x, good) = c.entries(0, c.radii[0], score);
    let roots = at::SQUARES + 3..at::SQUARES + 7;
    x[roots.start + SHELLS..roots.end + SHELLS].copy_from_slice(&plain(0, c.radii[0], score).0[roots]);
    assert!((score - c.score).abs() > most && !good && plain(0, c.radii[0], score).1);
    assert!(!c.passes(score, &x, all) && !c.passes(score, &x, Dropped { pick: true, ..all }));
    assert!(c.passes(score, &x, Dropped { lower: true, ..all }));

    // A radius of zero.
    let score = c.forced(0);
    let (mut x, good) = c.entries(c.shell, 0, score);
    let n = (0..3).map(|j| x[at::SQUARES + SHELLS + 7 + j].pow(2)).sum::<i128>();
    assert!((score - c.score).abs() > 40 && !good && plain(c.shell, 0, score).1 && n == 1);
    assert!(!c.passes(score, &x, all) && c.passes(score, &x, Dropped { pick: true, ..all }));
    let one_sided = squares::four(1);
    assert_eq!(one_sided.iter().map(|y| y * y).sum::<i128>(), 1);

    // The same with a zero among the radii passes the relation, so the leaf must hold them (tests/late.rs).
    x[RADII + c.shell] = 0;
    assert!(c.passes(score, &x, all));
}
