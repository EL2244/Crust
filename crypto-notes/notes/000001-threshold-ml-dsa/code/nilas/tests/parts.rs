//! The shared parts against plain arithmetic.
use harness::seed::fixed;
use mldsa::{Poly, Q};
use nilas::challenge::{ball, steer};
use nilas::hash::{g, h};
use nilas::ledger::{Ledger, WORST, charge, cosine};
use nilas::params::ROWS;
use nilas::suite::{HASH, TAU};
use nilas::vector::{
    K, L, ShortK, ShortL, dec, enc, get_response, negated, put_response, rotate, rotate_bits, rotate_short,
};
use nilas::{blame, draw};
use std::f64::consts::PI;

fn challenge(i: u64) -> Poly {
    ball(&h(&fixed::<HASH>("challenge", i)))
}

/// |c(zeta_j)|^2 in floating point.
fn exact(c: &Poly, j: usize) -> f64 {
    let (mut re, mut im) = (0.0, 0.0);
    for k in 0..256 {
        let x = if c[k] == Q - 1 { -1.0 } else { c[k] as f64 };
        let angle = PI * (k * (2 * j + 1)) as f64 / 256.0;
        re += x * angle.cos();
        im += x * angle.sin();
    }
    re * re + im * im
}

#[test]
fn rounding_is_to_the_nearest_value() {
    for bits in [9, 10, 11, 12, 13, 16] {
        for x in 0..Q {
            let nearest = (((x as u64) << (bits + 1)) + Q as u64) / (2 * Q as u64);
            assert_eq!(enc(x, bits) as u64, nearest % (1 << bits));
        }
        for x in 0..1 << bits {
            assert!(dec(x, bits) < Q);
            assert_eq!(enc(dec(x, bits), bits), x);
        }
    }
}

#[test]
fn rotations_multiply_by_a_power_of_x() {
    let p: Poly = std::array::from_fn(|j| (j * j * 7919 + 1) as u32 % Q);
    let s = p.map(|x| x as i32 % 1000 - 500);
    for g in 0..512u16 {
        let mut x = [0; 256];
        x[g as usize % 256] = if g < 256 { 1 } else { Q - 1 };
        assert_eq!(rotate(&p, g), mldsa::ring::multiply(&p, &x));
        assert_eq!(rotate_short(&s, g), mldsa::ring::challenge_times(&x, &s));
        let low = |v: [i32; 256]| v.map(|x| x as u32 & 4095);
        assert_eq!(rotate_bits(&low(s), g, 12), low(rotate_short(&s, g)));
        assert_eq!(rotate_short(&s, negated(g)), rotate_short(&s, g).map(|x| -x));
    }
}

#[test]
fn responses_survive_packing() {
    let step = 65280 / (256 * L as i32);
    let mut z: ShortL = std::array::from_fn(|i| std::array::from_fn(|j| (i * 256 + j) as i32 * step - 32768));
    z[L - 1][255] = 32767;
    let mut bytes = Vec::new();
    put_response(&mut bytes, &z, 16);
    assert_eq!(bytes.len(), 32 * L * 16);
    assert_eq!(get_response(&bytes, 16), z);
}

#[test]
fn the_ball_is_that_of_the_standard() {
    for i in 0..200 {
        let seed: [u8; HASH] = fixed("challenge", i);
        assert_eq!(ball(&h(&seed)), mldsa::sample::sample_in_ball(&seed, TAU));
    }
    // Bytes that run out leave a lighter challenge.
    assert!(ball(&[255; 256]).iter().all(|&x| x == 0));
}

#[test]
fn the_cosines_are_rounded_and_the_charge_is_an_upper_bound() {
    for k in 0..1024 {
        assert!((cosine(k) as f64 - 65536.0 * (PI * k as f64 / 256.0).cos()).abs() <= 0.5);
    }
    let mut aligned = [0; 256];
    aligned[..TAU].fill(1);
    let all: Vec<Poly> = (0..300).map(challenge).chain([aligned]).collect();
    for c in &all {
        let cost = charge(c);
        for j in 0..128 {
            let (bound, value) = (cost[j] as f64 / 2f64.powi(32), exact(c, j));
            assert!(value <= bound && bound <= value + 0.11 * TAU as f64 / 49.0 && cost[j] <= WORST << 32);
        }
    }
    // The aligned challenge comes near the worst case, so the bound is not slack.
    assert!(charge(&aligned)[0] >> 32 >= if K == 6 { 2300 } else { 3400 });
}

#[test]
fn the_ledger_stops_at_the_budget() {
    let budget = 2 * WORST as u32 + 196;
    let (mut ledger, mut sums, mut i) = (Ledger::empty(), [0.0; 128], 0);
    while ledger.spend(&challenge(i), 0, budget) {
        for j in 0..128 {
            sums[j] += exact(&challenge(i), j);
        }
        i += 1;
    }
    let most = sums.iter().fold(0.0f64, |a, &b| a.max(b));
    assert!(most <= budget as f64 && i > 60 && i <= budget as u64 / TAU as u64);
    // A refusal changes nothing, and the refused challenge would have passed the budget.
    assert!((budget as f64 - most - ledger.headroom(budget) as f64).abs() < 6.0);
    assert!((0..128).any(|j| sums[j] + exact(&challenge(i), j) > budget as f64 - 6.0));
    // Open sessions hold back the worst case.
    assert!(Ledger::empty().spend(&challenge(0), 1, budget));
    assert!(!Ledger::empty().spend(&challenge(0), 2, budget));
}

#[test]
fn draws_have_the_stated_deviation() {
    for row in ROWS {
        for weights in [row.s1, row.s2, row.y1, row.y2] {
            let n = 24;
            let bytes = g(b"test", &[row.t_max as u8], draw::length(&weights, n));
            let mut v = vec![[0; 256]; n];
            draw::vector(&bytes, 0, &weights, &mut v, n);
            let variance = v.iter().flatten().map(|&x| (x as f64).powi(2)).sum::<f64>() / (256 * n) as f64;
            let stated = 12.8f64.powi(2) * weights.iter().map(|&w| (w as f64).powi(2)).sum::<f64>();
            assert!((variance / stated - 1.0).abs() < 0.08, "{variance} {stated}");
        }
    }
}

#[test]
fn the_thresholds_follow_the_gaussian() {
    let r = |k: usize| (-25.0 * (k * k) as f64 / 8192.0).exp();
    let z = 1.0 + 2.0 * (1..=143).map(r).sum::<f64>();
    for k in 1..=143 {
        let next = if k < 143 { draw::THRESHOLDS[k] } else { 0 };
        let mass = (draw::THRESHOLDS[k - 1] - next) as f64 / 2f64.powi(128);
        assert!((mass * z / r(k) - 1.0).abs() < 1e-9);
    }
    // The ends of the table: all ones draws 0, and zero draws the largest size, with the sign of the lowest bit.
    let mut bytes = [255u8; 1024];
    bytes[16..48].fill(0);
    bytes[32] = 1;
    assert_eq!(draw::batch(&bytes, 0)[..3], [0, 143, -143]);
}

#[test]
fn rows_keep_the_posterior_widths() {
    // Given all responses, a share keeps the variance 1/(1/var(s) + B/(var(y) - 4)) at each root (see the proof).
    let variance = |w: [i32; 6]| 12.8f64.powi(2) * w.iter().map(|&w| (w as f64).powi(2)).sum::<f64>();
    let least = if K == 6 { (26.0, 7.5) } else { (6.5, 4.2) };
    for row in ROWS {
        let width = |s, y| (1.0 / variance(s) + row.budget as f64 / (variance(y) - 4.0)).powf(-0.5);
        assert!(width(row.s1, row.y1) >= least.0 && width(row.s2, row.y2) >= least.1);
        assert!(
            row.cap == row.budget / TAU as u32 && row.z_sup < 1 << (row.z_bits - 1) && row.budget < 1 << 20
        );
    }
}

#[test]
fn each_bound_of_the_response_test_bites() {
    for row in ROWS {
        let c = challenge(0);
        let (z, e) = ([[0; 256]; L], [[0; 256]; K]);
        assert!(blame::plausible(&row, &c, &z, &e));
        let with_z = |f: &dyn Fn(&mut ShortL)| {
            let mut z = z;
            f(&mut z);
            blame::plausible(&row, &c, &z, &e)
        };
        let with_e = |f: &dyn Fn(&mut ShortK)| {
            let mut e = e;
            f(&mut e);
            blame::plausible(&row, &c, &z, &e)
        };
        let sup = row.z_sup as i32;
        assert!(with_z(&|z| z[L - 1][9] = -sup) && !with_z(&|z| z[L - 1][9] = -sup - 1));
        let flat = row.z_poly as i32 / 16;
        assert!(with_z(&|z| z[2].fill(flat)) && !with_z(&|z| z[2].fill(flat + 1)));
        let sup = row.e_sup as i32;
        assert!(with_e(&|e| e[K - 1][255] = sup) && !with_e(&|e| e[K - 1][255] = sup + 1));
        // Signs from a hash spread the energy over all roots, so the norm decides.
        let signs = g(b"test", b"signs", 256 * K);
        let spread = |e: &mut ShortK, size: i32| {
            for i in 0..256 * K {
                e[i / 256][i % 256] = if signs[i] < 128 { size } else { -size };
            }
        };
        let size = (row.e_norm as f64 / ((256 * K) as f64).sqrt()) as i32;
        assert!(with_e(&|e| spread(e, size)) && !with_e(&|e| spread(e, size + 1)));
        // Half that energy on one frequency is refused, though its norm passes.
        assert!(!with_e(&|e| (0..K).for_each(|i| (0..256).for_each(|k| e[i][k] = size * cosine(k) / 65536))));
    }
}

#[test]
fn ties_and_edges() {
    // With no radius all offsets score zero, and the first is taken.
    assert_eq!(steer(&[[0; 256]; K], &[[1; 256]; K], 0), 0);
    // An open session holds back the worst case, and the zero challenge costs a small part of one unit beside it.
    let fits = |budget| Ledger::empty().spend(&[0; 256], 1, budget as u32);
    assert!(fits(WORST + 1) && !fits(WORST) && WORST == if K == 6 { 2402 } else { 3602 });
}
