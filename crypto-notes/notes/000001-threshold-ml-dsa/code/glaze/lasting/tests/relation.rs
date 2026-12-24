//! The merged block on both layouts: true scores, and cheating provers, each beside a control.
#[path = "cases/replayed.rs"]
mod replayed;
#[path = "cases/world.rs"]
mod world;
use glaze::draw::Draw;
use glaze::params::{P, UNITS_PER_LN2};
use glaze::tables::{HIGH, LOW};
use glaze_joined::form::{NARROW, Params};
use glaze_lasting::range;
use glaze_lasting::relation::lab::{self, Cheat};
use glaze_lasting::relation::tossed::{self, FIRST, SECOND};
use glaze_lasting::relation::{
    self, CONSTRAINTS, FRONT, Fail, NORM, Numbers, Opened, PLAIN, Statement, TOSSED, at,
};
use glaze_proof::Fp;
use glaze_proof::params::{LOG_P, log2_binom};
use std::time::Instant;
use world::{CUT, World, f, places, world};

const NONE: [bool; 2] = [false; 2];
const BOTH: [bool; 2] = [true; 2];
/// The first constraints on the norm and on kappa at the roots.
const NORMED: usize = 215;
const HATS: usize = 430;

fn missed(w: &World, v: &[Fp]) -> Vec<usize> {
    let plain = lab::missed(&PLAIN, &w.statement(), v);
    assert_eq!(plain, lab::missed(&TOSSED, &w.statement(), v));
    plain
}

/// The cheat whose block holds what this witness has at held entries.
fn holding(v: &[Fp]) -> impl Fn(&mut [Fp]) + '_ {
    move |m: &mut [Fp]| {
        m[..128].copy_from_slice(&v[..128]);
        m[at::HELD..at::END].copy_from_slice(&v[at::HELD..]);
    }
}

#[test]
fn the_layouts_are_those_of_the_proof() {
    let counts = |p: &Params| (p.layer() - 1, p.degree(), p.mask_columns(), p.columns(), p.test_length() - 1);
    assert_eq!((counts(&PLAIN), counts(&TOSSED)), ((29, 82, 4, 105, 55), (30, 85, 4, 102, 44)));
    for p in [PLAIN, TOSSED] {
        let su = relation::setup(&p);
        assert_eq!(
            (su.shape.nu, su.shape.nc * 3, su.shape.test_len()),
            (p.columns(), p.columns(), p.tests * p.test_length())
        );
        let mut seen: Vec<usize> = (0..p.rows * p.width).map(|e| relation::place(&p, e)).collect();
        seen.sort_unstable();
        assert!(seen.iter().enumerate().all(|(i, &x)| i == x));
        assert!((0..131).all(|i| relation::place(&p, 131 + i) == relation::place(&p, i) + 6 * p.width));
        assert!((at::A..at::END).all(|e| relation::place(&p, e) == e && e >= 13 * p.width));
    }
    let errors = |p: &Params| {
        let (n, d0, q) = (1u64 << p.log_leaves, p.test_length() as u64 - 1, p.positions as u64);
        [
            log2_binom(n, d0 + 2) - p.tests as f64 * LOG_P,
            -(p.combinations as f64) * LOG_P,
            log2_binom(p.degree() as u64, 5) - log2_binom(P - (1 << 20), 5) - p.work[0] as f64,
            log2_binom(d0, q) - log2_binom(n, q) - p.work[1] as f64,
        ]
    };
    // The test of shortness has 2^-196.4 (calc/variants/glaze_joined_rows.py).
    let total = |e: &[f64]| e.iter().chain(&[-196.4]).map(|x| (x + 192.0).exp2()).sum::<f64>().log2() - 192.0;
    assert!(total(&errors(&PLAIN)) < -192.6);
    assert!(total(&errors(&Params { positions: 20, ..PLAIN })) > -192.0);
    assert!(total(&errors(&Params { tests: 16, ..PLAIN })) > -192.0);
    let e = errors(&TOSSED);
    assert!(e[0] < -120.8 && e[3] < -84.8 && total(&e[1..3]) < -194.9 && e[0] > -121.0 && e[3] > -85.0);
    assert_eq!((FRONT, FIRST, SECOND, CONSTRAINTS), (23547, 8772, 7689, 1844));
    assert_eq!(
        [relation::most(&PLAIN), relation::most(&TOSSED)],
        [FRONT + 200 * 48, FIRST + SECOND + 104 * 48]
    );
    // The cut bears sixths at the largest b and N1.
    let sides = 1_120_700 * CUT + CUT / 2 + 8450 * relation::MOST_B * NORM;
    assert!(6 * sides < P as i64 && 7 * sides > P as i64);
}

/// On uniform entries each constraint has, on both layouts, the value of its twin in the joined form or of its formula.
#[test]
fn each_constraint_has_its_value() {
    use glaze_joined::relation::{self as old, at as was};
    let (w, mut d) = (world(2), Draw::new("glaze-lasting/test", &[b"entries"]));
    let v: Vec<Fp> = (0..at::END).map(|_| Fp::new(d.below(P))).collect();
    let (n, own) = (w.numbers, w.attempt as usize % 4);
    let mut lambda = [[Fp::ZERO; 4]; 4];
    lambda[own] = w.lambda;
    let (m0, m1, b, constant, slack, n1) = (n.m0, n.m1, n.b, n.constant, n.slack, n.n1);
    let st = old::Statement {
        context: w.context,
        binding: w.binding,
        attempt: w.attempt,
        numbers: old::Numbers { m0, m1, b, constant, slack, n1, layout: NARROW },
        c: w.c,
        rotation: w.rotation.clone(),
        shifts: w.shifts,
        lambda,
        upsilon: [[Fp::ZERO; 128]; 4],
        tie: [Fp::ZERO; 4],
        score: w.score,
        link: w.link,
    };
    let mut there = vec![Fp::ZERO; 833];
    let runs = [
        (was::KAPPA, at::KAPPA, 128),
        (was::PAD, at::PAD, 3),
        (was::PHI, at::PHI, 128),
        (was::LAST, at::LAST, 4),
        (was::E + own, at::E, 1),
        (was::MU, at::MU, 74),
        (was::A, at::A, 257),
        (603, at::BITS, 215),
    ];
    runs.iter().for_each(|&(to, from, n)| there[to..to + n].copy_from_slice(&v[from..from + n]));
    let psi = Fp::root_of_unity(512);
    let coefficient = |t: usize| {
        let ((first, n), bound) = (lab::bits_of(t), if t == 0 { 29_524 } else { 364 });
        (0..n).fold(f(-bound), |s, i| s + v[first + i] * Fp::new(range::weight(2 * bound as u64, i)))
    };
    let kappa: Vec<Fp> = (0..128).map(coefficient).collect();
    for k in 0..CONSTRAINTS {
        let due = match k {
            0..360 => old::tossed::lab::misses(&st, &there, k).0,
            360..HATS => old::tossed::lab::misses(&st, &there, k + 4).0,
            HATS..558 => {
                let zeta = psi.pow(2 * (k - HATS) as u64 + 1);
                let term = |t: usize| kappa[t] * (zeta.pow(t as u64) - zeta.pow(256 - t as u64));
                v[k - HATS] - (1..128).fold(kappa[0], |s, t| s + term(t))
            }
            _ => v[at::HELD + k - 558] * (v[at::HELD + k - 558] - Fp::ONE),
        };
        let here = [PLAIN, TOSSED].map(|p| lab::miss(&p, &w.statement(), &v, k, 1));
        assert!(here == [due; 2] && due != Fp::ZERO, "{k}");
    }
}

#[test]
fn honest_proofs_pass_with_their_true_scores() {
    let (mut bytes, mut most, n, mut time) = ([0; 2], 0f64, 12, [0f64; 7]);
    let mut clock =
        |slot: usize, since: Instant| time[slot] += since.elapsed().as_secs_f64() * 1e3 / n as f64;
    for i in 0..n {
        let w = world(i);
        assert!(relation::in_range(&w.kappa) && missed(&w, &w.witness()).is_empty());
        let (st, block, gamma) = (w.statement(), w.block(), w.gamma(0));
        let start = Instant::now();
        let (digest, cap) = relation::commit(&block);
        clock(0, start);
        let start = Instant::now();
        let proof = relation::prove(&st, &block, &cap, &w.pre, w.radius, &[7; 32]).expect("a proof");
        clock(1, start);
        let start = Instant::now();
        let seen = relation::verify(&st, &proof);
        clock(2, start);
        let leaf = relation::leaves(&PLAIN, &block, w.attempt, std::slice::from_ref(&w.pre))[0];
        assert_eq!(seen, Some(Opened { block: digest, leaf }));
        assert!(proof.len() <= relation::most(&PLAIN) && (proof.len() - FRONT).is_multiple_of(48));
        let start = Instant::now();
        let (root, cap) = tossed::root(&block);
        clock(3, start);
        let start = Instant::now();
        let digest = tossed::digest(&block, &root, &gamma);
        clock(4, start);
        let start = Instant::now();
        let fixed = tossed::fix(&st, &block, &cap, &gamma, &w.pre, w.radius, &[7; 32]).expect("a first part");
        let (string, parts) = (fixed.string, fixed.open(&places(i as u8)));
        clock(5, start);
        let start = Instant::now();
        let seen = tossed::verify(&st, &root, &gamma, &places(i as u8), &parts);
        clock(6, start);
        assert_eq!(seen, Some((Opened { block: digest, leaf }, string)));
        assert!(parts.len() <= relation::most(&TOSSED) && (parts.len() - FIRST - SECOND).is_multiple_of(48));
        bytes = [bytes[0] + proof.len(), bytes[1] + parts.len()];
        most = most.max(w.gap.abs() as f64 / w.numbers.slack as f64);
    }
    let mean = bytes.map(|x| x / n as usize);
    println!("mean lengths {mean:?}, share of the slack {most:.3}");
    println!("ms: commit, prove, verify; root, digest, fix and open, verify: {time:.1?}");
    assert!((32_000..32_800).contains(&mean[0]) && (20_800..21_400).contains(&mean[1]) && most < 0.5);
}

/// A proof with no work at one step passes under its own layout alone.
#[test]
fn the_verifier_asks_for_the_work() {
    for step in 0..2 {
        let (w, mut lazy) = (world(3), PLAIN);
        lazy.work[step] = 0;
        let (listed, proof) = lab::prove(&lazy, &w.statement(), &w.block(), &w.witness(), &Cheat::default());
        assert_eq!(lab::verify(&lazy, &w.statement(), &proof, &Cheat::default()), Some(listed));
        assert_eq!(relation::verify(&w.statement(), &proof), None);
    }
}

#[test]
fn a_proof_serves_its_own_statement_alone() {
    let w = world(20);
    let ((listed, proof), (root, bound, fixed)) = (w.honest(), w.honest_tossed());
    let (string, parts, gamma) = (fixed.string, fixed.open(&places(0)), w.gamma(0));
    let two = |st: &Statement, x: &[u8]| tossed::verify(st, &root, &gamma, &places(0), x);
    type Change = fn(&mut World);
    let changes: [Change; 15] = [
        |w| w.context[3] ^= 1,
        |w| w.binding[63] ^= 1,
        |w| w.attempt += 1,
        |w| w.numbers.m0 += 1,
        |w| w.numbers.m1 += 1,
        |w| w.numbers.b += 1,
        |w| w.numbers.constant += 1,
        |w| w.numbers.slack += 1,
        |w| w.numbers.n1 += 1,
        |w| w.c[0] = 1 - w.c[0].abs(),
        |w| w.rotation[66_048] += 1,
        |w| w.shifts[1] ^= 1,
        |w| w.lambda[3] += Fp::ONE,
        |w| w.score += Fp::ONE,
        |w| w.link[2] += Fp::ONE,
    ];
    for (i, change) in changes.iter().enumerate() {
        let mut other = world(20);
        change(&mut other);
        assert_eq!(relation::verify(&other.statement(), &proof), None, "{i}");
        assert_eq!(two(&other.statement(), &parts), None, "{i}");
    }
    let st = w.statement();
    for at in (0..proof.len()).step_by(211).chain([FRONT - 1, proof.len() - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= if at == FRONT - 1 { 128 } else { 1 << (at % 8) };
        assert_ne!(relation::verify(&st, &bad), Some(listed), "{at}");
    }
    let edges = [FIRST - 1, FIRST, FIRST + SECOND - 1, parts.len() - 1];
    for at in (0..parts.len()).step_by(211).chain(edges) {
        let mut bad = parts.clone();
        bad[at] ^= if edges.contains(&at) { 128 } else { 1 << (at % 8) };
        assert_ne!(two(&st, &bad), Some((bound, string)), "{at}");
    }
    // The unused bits of both streams, a byte more or less, and other fillings.
    let mut bad = (proof.clone(), parts.clone());
    (bad.0[proof.len() - 1], bad.1[FIRST - 1]) = (bad.0[proof.len() - 1] ^ 128, bad.1[FIRST - 1] ^ 128);
    assert!(relation::verify(&st, &bad.0).is_none() && two(&st, &bad.1).is_none());
    for x in [[&proof[..], &[0]].concat(), proof[..proof.len() - 1].to_vec(), vec![], vec![0xff; proof.len()]]
    {
        assert_eq!(relation::verify(&st, &x), None);
    }
    for x in
        [[&parts[..], &[0]].concat(), parts[..FIRST - 1].to_vec(), parts[..FIRST].to_vec(), proof.clone()]
    {
        assert_eq!(two(&st, &x), None);
    }
    assert!(relation::verify(&st, &parts).is_none() && relation::verify(&st, &proof) == Some(listed));
    let cut = Statement { rotation: w.rotation[1..].to_vec(), ..w.statement() };
    assert!(relation::verify(&cut, &proof).is_none() && two(&cut, &parts).is_none());
    // Other coefficients, positions and roots.
    assert_eq!(two(&st, &parts), Some((bound, string)));
    assert_eq!(tossed::verify(&st, &root, &w.gamma(1), &places(0), &parts), None);
    assert_eq!(tossed::verify(&st, &root, &gamma, &places(1), &parts), None);
    assert_eq!(tossed::verify(&st, &[0; 64], &gamma, &places(0), &parts), None);
    // The string as the specification forms it.
    let (mut x, mut due) = (mldsa::keccak::Xof::labelled(b"glaze-lasting/first"), [0; 64]);
    x.absorb_string(&w.context);
    x.absorb(&[&bound.block[..48], &w.binding, &parts[..FIRST]].concat());
    x.finish().squeeze(&mut due[..48]);
    assert_eq!(string, due);
}

#[test]
fn positions_are_the_first_eleven_distinct_words() {
    let pack = |words: &[u32]| {
        let mut out = Vec::new();
        glaze_joined::wire::pack_bits(words, 13, &mut out);
        out
    };
    let mut words = [9u32; 64];
    (0..10).for_each(|i| words[3 + 5 * i] = 8191 - i as u32);
    assert_eq!(
        tossed::lab::among(&pack(&words)),
        Some([9, 8182, 8183, 8184, 8185, 8186, 8187, 8188, 8189, 8190, 8191])
    );
    words[48] = 9;
    assert_eq!(tossed::lab::among(&pack(&words)), None);
    (words[62], words[63]) = (1, 0);
    assert_eq!(tossed::lab::among(&pack(&words)).map(|p| p[..2].to_vec()), Some(vec![1, 9]));
    let at = |sid, b, view, secrets: &[u8], j| tossed::positions(&[sid; 64], b, &[view; 64], secrets, j);
    let all = [
        at(0, 0, 0, &[0], 0),
        at(1, 0, 0, &[0], 0),
        at(0, 1, 0, &[0], 0),
        at(0, 0, 1, &[0], 0),
        at(0, 0, 0, &[1], 0),
        at(0, 0, 0, &[0], 1),
    ];
    assert!((1..6).all(|i| all[i] != all[0]));
    let gamma = tossed::coefficients(&[1; 64], &[2; 70]);
    assert!(gamma.len() == 12 && gamma.iter().all(|row| row.len() == 93));
    assert!(
        gamma != tossed::coefficients(&[2; 64], &[2; 70])
            && gamma != tossed::coefficients(&[1; 64], &[3; 70])
    );
}

/// A statement one step past a bound has a true witness, which a verifier with no test of the form takes. Both sides
/// refuse it, and take the statement at the bound.
#[test]
fn each_bound_on_a_statement_holds_on_both_sides() {
    type Set = fn(&mut World, i64);
    let bounds: [(Set, i64, i64); 16] = [
        (|w, x| w.numbers.m0 = x, 1, 0),
        (|w, x| w.numbers.m0 = x, 127, 128),
        (|w, x| w.numbers.m1 = x, 0, -1),
        (|w, x| w.numbers.m1 = x, 2047, 2048),
        (|w, x| (w.numbers.b, w.c) = (x, [0; 256]), 1, 0),
        (|w, x| w.numbers.b = x, relation::MOST_B, relation::MOST_B + 1),
        (|w, x| w.numbers.constant = x, (1 << 40) - 1, 1 << 40),
        (|w, x| w.numbers.constant = x, 1 - (1 << 40), -(1 << 40)),
        (|w, x| w.numbers.slack = x, 1, 0),
        (|w, x| w.numbers.slack = x, (1 << 32) - 1, 1 << 32),
        (|w, x| w.numbers.n1 = x, 1, 0),
        (|w, x| w.numbers.n1 = x, 1_120_700, 1_120_701),
        (|w, x| w.shifts[0] = x as u8, 31, 32),
        (|w, x| w.shifts[1] = x as u8, 31, 32),
        (|w, x| w.c[7] = x, 1, 2),
        (|w, x| w.c[7] = x, -1, -2),
    ];
    let (base, mut d) = (world(24), Draw::new("glaze-lasting/test", &[b"bounds"]));
    let (truth, cap) = (base.witness(), relation::commit(&base.block()).1);
    let named = (0..31).find(|&s| truth[lab::bit(1) + s] == Fp::ONE).expect("a low shell") as i64;
    // A direction across k, whose n1 is zero.
    let across = loop {
        let a = fraction(&base, 1, 0.0, 0, &mut d);
        if base.inner(&a).abs() < CUT / 2 {
            break a;
        }
    };
    for (i, &(set, at_bound, past)) in bounds.iter().enumerate() {
        for x in [at_bound, past] {
            let (mut w, mut v) = (world(24), truth.clone());
            set(&mut w, x);
            if i == 10 {
                (0..257).for_each(|t| v[at::A + t] = f(across[t]));
                lab::put(&mut v, &w.numbers, 0, NORM * NORM - across.iter().map(|a| a * a).sum::<i64>());
            }
            let whole =
                |t: usize| if t < 128 { w.kappa[t] as i64 } else { -(w.kappa[(256 - t) % 128] as i64) };
            let term = |s: usize, t: usize| if t == 128 { 0 } else { w.c[s] * whole(t) };
            let signed = |u: usize, s: usize| term(s, (u + 256 - s) % 256) * if s > u { -1 } else { 1 };
            let kc = |u: usize| (0..256).map(|s| signed(u, s)).sum::<i64>();
            let room = w.numbers.b.pow(2) - (0..256).map(|u| kc(u).pow(2)).sum::<i64>();
            let pad = room.isqrt();
            (v[at::PAD], v[at::FIRST]) = (f(pad), f((named - w.shifts[0] as i64).rem_euclid(32)));
            lab::put(&mut v, &w.numbers, 4, room - pad * pad);
            lab::put(&mut v, &w.numbers, 5, 2 * pad - room + pad * pad);
            assert!(w.fit(&mut v) && missed(&w, &v).is_empty(), "{i} {x}");
            let (listed, proof) = lab::prove(&PLAIN, &w.statement(), &w.block(), &v, &Cheat::default());
            assert_eq!(
                lab::verify(&PLAIN, &w.statement(), &proof, &Cheat::default()),
                Some(listed),
                "{i} {x}"
            );
            assert_eq!(relation::verify(&w.statement(), &proof).is_some(), x == at_bound, "{i} {x}");
            let own = relation::prove(&w.statement(), &w.block(), &cap, &w.pre, w.radius, &[1; 32]);
            assert_eq!(own.err() == Some(Fail::Form), x == past, "{i} {x}");
            assert!(i % 6 != 0 || w.passes_tossed(&v, &Cheat::default()) == (x == at_bound), "{i} {x}");
        }
    }
}

/// A true z on a mask that is too long meets all constraints, and only the bound on its length refuses it.
#[test]
fn a_long_z_is_refused() {
    let (w, long) = (world(25), Cheat { long: true, ..Cheat::default() });
    let (listed, proof) = lab::prove(&PLAIN, &w.statement(), &w.block(), &w.witness(), &long);
    assert_eq!(lab::verify(&PLAIN, &w.statement(), &proof, &long), Some(listed));
    assert_eq!((w.passes(&w.witness(), &long), w.passes(&w.witness(), &Cheat::default())), (NONE, BOTH));
}

/// For the constraints from the norm to the link, with each 16th root, a witness that misses one and no other.
#[test]
fn each_constraint_refuses_alone() {
    for k in (0..145).filter(|k| !(10..136).contains(k) || k % 16 == 0) {
        let mut w = world(if k == 4 { 28 } else { 27 });
        let mut v = w.witness();
        let named = (0..63).find(|&s| v[lab::bit(1) + s] == Fp::ONE).expect("a shell");
        let inner = lab::products(&w.statement(), &mut v).centered();
        let flip = |v: &mut [Fp], group: usize| v[lab::bit(group)] = Fp::ONE - v[lab::bit(group)];
        match k {
            0 => flip(&mut v, 0),
            1 => {
                (v[lab::bit(1) + named], v[at::RADIUS], v[at::FIRST]) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
                lab::put(&mut v, &w.numbers, 2, 0);
                lab::put(&mut v, &w.numbers, 3, 0);
                w.cut(&mut v, inner);
            }
            2 => {
                (v[at::TOP], v[at::SECOND]) = (Fp::ONE, Fp::ZERO);
                v[at::FIRST] += f(31 - w.shifts[0] as i64);
            }
            3 => v[at::FIRST] += Fp::ONE,
            4 => v[at::SECOND] += Fp::ONE,
            5 | 6 => flip(&mut v, k - 3),
            7 => {
                lab::put(&mut v, &w.numbers, 4, 2 * w.k[256]);
                lab::put(&mut v, &w.numbers, 5, 0);
            }
            8 => flip(&mut v, 5),
            9..137 => {
                let step = v[at::KAPPA + k - 9].inverse();
                v[at::PHI + k - 9] += step;
                w.cut(&mut v, inner + 1);
            }
            137 => {
                v[at::LAST] += Fp::ONE;
                w.cut(&mut v, inner + w.k[256]);
            }
            138 => flip(&mut v, 7),
            139 => flip(&mut v, 6),
            140 => flip(&mut v, 8),
            _ => v[at::MU + k - 141] += Fp::ONE,
        }
        assert_eq!(missed(&w, &v), [NORMED + k]);
        assert_eq!(w.passes(&v, &Cheat::default()), NONE, "{k}");
    }
}

#[test]
fn a_prover_refuses_a_false_statement() {
    type Change = fn(&mut World);
    let changes: [Change; 15] = [
        |w| (w.link[1], w.link[2]) = (w.link[1] + Fp::ONE, w.link[2] - Fp::ONE),
        |w| (w.link[1], w.link[2]) = (w.link[1] + Fp::ONE, w.link[2] + Fp::ONE),
        |w| w.score += f(2 * w.numbers.slack),
        |w| w.score -= f(2 * w.numbers.slack),
        |w| w.link[0] += Fp::ONE,
        |w| w.link[3] += Fp::ONE,
        |w| w.radius += 8192,
        |w| w.radius = -w.radius,
        |w| w.pre.a[9] += 1000,
        |w| w.pre.j[0] += 32,
        |w| w.pre.j[1] += 32,
        |w| w.numbers.b /= 2,
        |w| w.kappa[5] = i32::MAX,
        |w| w.kappa[0] = i32::MIN,
        |w| w.pre.a[0] = i32::MIN,
    ];
    let caps = (relation::commit(&world(21).block()).1, tossed::root(&world(21).block()).1);
    let prove = |w: &World, cut: usize| {
        let (st, block) = (w.statement(), w.block());
        let one = relation::prove(&st, &block, &caps.0[cut..], &w.pre, w.radius, &[1; 32]);
        let two = tossed::fix(&st, &block, &caps.1[cut..], &w.gamma(0), &w.pre, w.radius, &[1; 32]);
        assert!(one.as_ref().map_or(true, |p| relation::verify(&st, p).is_some()));
        [one.err(), two.err()]
    };
    for (i, change) in changes.iter().enumerate() {
        let mut w = world(21);
        change(&mut w);
        assert_eq!(prove(&w, 0), [Some(Fail::Witness); 2], "{i}");
    }
    let mut w = world(21);
    assert_eq!(prove(&w, 1), [Some(Fail::Form); 2]);
    let foreign = Statement { context: [9; 70], ..w.statement() };
    let one = relation::prove(&foreign, &w.block(), &caps.0, &w.pre, w.radius, &[1; 32]).err();
    let two = tossed::fix(&foreign, &w.block(), &caps.1, &w.gamma(0), &w.pre, w.radius, &[1; 32]).err();
    assert_eq!([one, two], [Some(Fail::Form); 2]);
    // The slack holds to its last unit on both sides.
    let (score, gap, slack) = (w.score, w.gap, w.numbers.slack);
    for (edge, holds) in [(slack, true), (slack + 1, false), (-slack, true), (-slack - 1, false)] {
        w.score = score + f(edge - gap);
        assert_eq!(prove(&w, 0).map(|e| e.is_none()), [holds; 2]);
    }
}

#[test]
fn false_witnesses_are_refused() {
    let w = world(30);
    let truth = w.witness();
    assert_eq!(w.passes(&truth, &Cheat::default()), BOTH);
    assert_eq!(w.passes(&truth, &Cheat { shift: 1, ..Cheat::default() }), NONE);
    let entries =
        [at::PHI + 5, at::RADIUS, at::PAD, at::LAST, at::N1, at::TOP, at::FIRST, at::E, at::MU + 1, at::A];
    for entry in entries {
        let change = move |v: &mut [Fp]| v[entry] += Fp::ONE;
        assert_eq!(w.passes(&truth, &Cheat { witness: Some(&change), ..Cheat::default() }), NONE, "{entry}");
    }
    // Control: spare places enter no constraint.
    let change = |v: &mut [Fp]| v[at::END..].fill(f(5));
    assert_eq!(w.passes(&truth, &Cheat { mask: Some(&change), ..Cheat::default() }), BOTH);
}

/// A world whose challenge is zero, so that kappa enters its own constraints alone, and its witness.
fn idle(n: u64) -> (World, Vec<Fp>) {
    let (mut w, mut v) = (world(n), world(n).witness());
    w.c = [0; 256];
    v[at::PAD] = f(w.numbers.b);
    lab::put(&mut v, &w.numbers, 4, 0);
    lab::put(&mut v, &w.numbers, 5, 2 * w.numbers.b);
    assert!(w.fit(&mut v) && missed(&w, &v).is_empty());
    (w, v)
}

/// A coefficient at its bound passes. One step further its bits cannot give kappa at the roots, and a digit that does
/// give it is no bit.
#[test]
fn kappa_keeps_its_range() {
    for (t, bound, signs) in [(0, 29_524, &[1, -1][..]), (1, 364, &[1]), (127, 364, &[-1])] {
        for &sign in signs {
            let (mut w, mut v) = idle(60);
            w.kappa[t] = sign * bound;
            assert!(lab::held(&w.kappa, &mut v) && relation::in_range(&w.kappa) && missed(&w, &v).is_empty());
            assert_eq!(w.passes(&v, &Cheat::default()), BOTH);
            w.kappa[t] += sign;
            assert!(!lab::held(&w.kappa, &mut v) && !relation::in_range(&w.kappa));
            assert_eq!(missed(&w, &v), Vec::from_iter(HATS..HATS + 128));
            assert_eq!(w.passes(&v, &Cheat::default()), NONE);
            let (first, n) = lab::bits_of(t);
            v[first..first + n].fill(f((1 + sign as i64) / 2));
            v[first + n - 1] += f(sign as i64);
            assert!(range::weight(2 * bound as u64, n - 1) == 1 && missed(&w, &v).is_empty());
            assert_eq!(w.passes(&v, &Cheat { mask: Some(&holding(&v)), ..Cheat::default() }), NONE);
        }
    }
}

/// An honest prover refuses a kappa past its range, also where all else holds.
#[test]
fn a_prover_refuses_a_long_kappa() {
    for (x, due) in [(364, None), (365, Some(Fail::Witness))] {
        let mut w = idle(63).0;
        w.kappa[5] = x;
        let (st, block) = (w.statement(), w.block());
        let one = relation::prove(&st, &block, &relation::commit(&block).1, &w.pre, w.radius, &[1; 32]);
        let two = tossed::fix(&st, &block, &tossed::root(&block).1, &w.gamma(0), &w.pre, w.radius, &[1; 32]);
        assert_eq!([one.err(), two.err()], [due; 2]);
    }
}

/// A turned sign of kappa at one root keeps the norm, and its equation refuses it alone.
#[test]
fn a_turned_sign_at_a_root_is_refused() {
    for j in [0, 77, 127] {
        let w = world(61);
        let mut v = w.witness();
        v[at::KAPPA + j] = -v[at::KAPPA + j];
        assert_eq!(missed(&w, &v), [NORMED + 138, HATS + j]);
        let (w, mut v) = idle(61);
        v[at::KAPPA + j] = -v[at::KAPPA + j];
        assert_eq!(missed(&w, &v), [HATS + j]);
        assert_eq!(w.passes(&v, &Cheat { mask: Some(&holding(&v)), ..Cheat::default() }), NONE);
    }
}

/// A held digit that is no bit makes up for a changed bit of the same coefficient.
#[test]
fn the_bits_of_kappa_refuse_alone() {
    let w = world(62);
    let truth = w.witness();
    for (t, i) in [(0, 0), (0, 7), (0, 15), (1, 0), (1, 9), (40, 4), (90, 6), (127, 0), (127, 9)] {
        let (mut v, first, other) = (truth.clone(), lab::bits_of(t).0, if i < 3 { 5 } else { 0 });
        let weight = |i| Fp::new(range::weight(if t == 0 { 59_048 } else { 728 }, i));
        let step = Fp::ONE - v[first + other] - v[first + other];
        v[first + other] += step;
        v[first + i] -= step * weight(other) * weight(i).inverse();
        assert!(v[first + i].to_u64() > 1 && missed(&w, &v).is_empty());
        assert_eq!(w.passes(&v, &Cheat { mask: Some(&holding(&v)), ..Cheat::default() }), NONE, "{t} {i}");
    }
    assert_eq!(w.passes(&truth, &Cheat { mask: Some(&holding(&truth)), ..Cheat::default() }), BOTH);
}

/// For the ends of each group and each 20th bit a witness that meets all other constraints with a mask that is no bit at this place alone. In a range
/// it makes up for a changed bit, and among the shells it is -1 beside two ones.
#[test]
fn each_bit_needs_its_own_constraint() {
    let truth = world(27).witness();
    for group in 0..9 {
        let (first, count) = (lab::bit(group), relation::GROUPS[group]);
        for i in (0..count).filter(|&i| i % 20 == 0 || i == count - 1) {
            let (mut w, mut v) = (world(27), truth.clone());
            if group == 1 {
                let sum = |x: &dyn Fn(usize) -> i64, a: usize, b: usize| x(a) + x(b) - x(i);
                let (width, top) = (|s: usize| (HIGH[s] - LOW[s]) as i64, |s: usize| (s >= 31) as i64);
                let fits = |&(a, b): &(usize, usize)| {
                    a != i && b != i && (0..8192).contains(&sum(&width, a, b)) && sum(&top, a, b) != 0
                };
                let (a, b) =
                    (0..63).flat_map(|a| (0..a).map(move |b| (a, b))).find(fits).expect("two shells");
                let back = |s: usize, which: usize| (s as i64 - w.shifts[which] as i64).rem_euclid(32);
                let second = sum(&|s| if s < 31 { 0 } else { back(s - 31, 1) }, a, b);
                v[first..first + 63].fill(Fp::ZERO);
                (v[first + a], v[first + b], v[first + i]) = (Fp::ONE, Fp::ONE, f(-1));
                (v[at::TOP], v[at::FIRST]) = (f(sum(&top, a, b)), f(sum(&|s| back(s.min(31), 0), a, b)));
                v[at::SECOND] = f(second) * v[at::TOP].inverse();
                v[at::RADIUS] = f(sum(&|s| LOW[s] as i64, a, b));
                lab::put(&mut v, &w.numbers, 2, 0);
                lab::put(&mut v, &w.numbers, 3, sum(&width, a, b));
                w.fit(&mut v);
            } else {
                let reach = match group {
                    6 => 2 * w.numbers.n1 as u64,
                    8 => 2 * w.numbers.slack as u64,
                    _ => (1 << count) - 1,
                };
                let (other, weight) = (if i < 3 { 5 } else { 0 }, |i| Fp::new(range::weight(reach, i)));
                let step = Fp::ONE - v[first + other] - v[first + other];
                if weight(i) == Fp::ZERO {
                    v[first + i] = f(2);
                } else {
                    v[first + other] += step;
                    v[first + i] -= step * weight(other) * weight(i).inverse();
                }
            }
            let value = v[first + i];
            let change = |m: &mut [Fp]| m[first + i] = value;
            assert!(value.to_u64() > 1 && missed(&w, &v).is_empty(), "{group} {i}");
            assert_eq!(w.passes(&v, &Cheat { mask: Some(&change), ..Cheat::default() }), NONE, "{group} {i}");
        }
    }
}

#[test]
fn the_shell_is_the_one_that_the_shifts_name() {
    for n in [32, 34] {
        let mut w = world(n);
        let truth = w.witness();
        let named = (0..63).find(|&s| truth[lab::bit(1) + s] == Fp::ONE).expect("a shell");
        assert_eq!(named >= 31, n % 3 == 1);
        for other in [0, 30, 31, 62].into_iter().filter(|&s| s != named) {
            let mut v = truth.clone();
            let radius = (LOW[other] + HIGH[other]) as i64 / 2;
            (v[lab::bit(1) + named], v[lab::bit(1) + other]) = (Fp::ZERO, Fp::ONE);
            (v[at::RADIUS], v[at::TOP]) = (f(radius), f((other >= 31) as i64));
            assert!(lab::put(&mut v, &w.numbers, 2, radius - LOW[other] as i64));
            assert!(lab::put(&mut v, &w.numbers, 3, HIGH[other] as i64 - radius));
            assert!(w.fit(&mut v));
            // Only the two constraints on the indices can fail.
            let missed = missed(&w, &v);
            assert!(
                !missed.is_empty() && missed.iter().all(|&k| k == NORMED + 3 || k == NORMED + 4),
                "{missed:?}"
            );
            assert!(!w.passes_plain(&v, &Cheat::default()));
        }
        // Control: another radius of the named shell passes, up to its ends.
        let mut v = truth.clone();
        v[at::RADIUS] = f(HIGH[named] as i64);
        lab::put(&mut v, &w.numbers, 2, (HIGH[named] - LOW[named]) as i64);
        lab::put(&mut v, &w.numbers, 3, 0);
        assert!(w.fit(&mut v) && w.passes_plain(&v, &Cheat::default()));
    }
}

/// The pad has no bits. A half would need an odd sum of the two ranges, which no x meets, and a pad that is one too
/// long or too short misses a range.
#[test]
fn the_pad_is_the_integer_root() {
    let mut w = world(33);
    let (truth, pad) = (w.witness(), w.k[256]);
    let room = w.numbers.b * w.numbers.b - w.k[..256].iter().map(|x| x * x).sum::<i64>();
    let half = f(2).inverse();
    for twice in [2 * pad - 1, 2 * pad + 1] {
        let needed = f(room) - f(twice) * f(twice) * half * half;
        assert!(needed.to_u64() >= 1 << 17);
        let mut v = truth.clone();
        let x = ((4 * room - twice * twice) / 4).clamp(0, twice);
        v[at::PAD] = f(twice) * half;
        assert!(lab::put(&mut v, &w.numbers, 4, x) && lab::put(&mut v, &w.numbers, 5, twice - x));
        w.fit(&mut v);
        assert!(missed(&w, &v).contains(&(NORMED + 7)));
        assert!(!w.passes_plain(&v, &Cheat::default()));
    }
    for other in [pad - 1, pad + 1, -pad] {
        let mut v = truth.clone();
        v[at::PAD] = f(other);
        let x = room - other * other;
        assert!(!(lab::put(&mut v, &w.numbers, 4, x) & lab::put(&mut v, &w.numbers, 5, 2 * other - x)));
        assert!(w.fit(&mut v) && !w.passes_plain(&v, &Cheat::default()));
    }
}

fn root(a: Fp) -> Option<Fp> {
    if a.pow((P - 1) / 2) != Fp::ONE {
        return None;
    }
    let (s, q) = ((P - 1).trailing_zeros(), (P - 1) >> (P - 1).trailing_zeros());
    let (mut m, mut c, mut t, mut r) = (s, f(7).pow(q), a.pow(q), a.pow(q.div_ceil(2)));
    while t != Fp::ONE {
        let i = (1..m).find(|&i| t.pow(1 << i) == Fp::ONE).expect("an order");
        let b = c.pow(1 << (m - i - 1));
        (m, c, t, r) = (i, b * b, t * b * b, r * b);
    }
    Some(r)
}

/// A long direction whose norm wraps meets every equation modulo P, with a score that is off by a nat or so.
#[test]
fn a_long_direction_fails_the_test() {
    for n in [40, 43] {
        let mut w = world(n);
        let (mut v, honest) = (w.witness(), w.score);
        let rest = (2..257).fold(Fp::ZERO, |s, i| s + v[at::A + i] * v[at::A + i]);
        lab::put(&mut v, &w.numbers, 0, 40_000);
        let mut d = Draw::new("glaze-lasting/test", &[b"long"]);
        loop {
            let u = Fp::new(d.below(P));
            let Some(x) = root(f(NORM * NORM - 40_000) - rest - u * u) else { continue };
            (v[at::A], v[at::A + 1]) = (u, x);
            if w.fit(&mut v) && v[at::N1].centered() < -700_000 {
                break;
            }
        }
        assert!(missed(&w, &v).is_empty());
        assert!((w.score - honest).centered() as f64 > 0.4 * UNITS_PER_LN2 as f64);
        assert!(!w.passes_plain(&v, &Cheat::default()));
        assert!(w.passes_plain(&v, &Cheat { untested: true, ..Cheat::default() }));
    }
}

/// Numerators of a fraction of denominator d and length under the norm, leaning toward k, whose norm is an integer
/// and whose inner product is the given residue modulo d.
fn fraction(w: &World, d: i64, lean: f64, residue: i64, draw: &mut Draw) -> Vec<i64> {
    let along = w.along();
    let size = along.iter().map(|&x| (x as f64).powi(2)).sum::<f64>().sqrt();
    loop {
        let mut g: Vec<f64> = (0..257).map(|_| glaze::quick::pair(draw).0 as f64).collect();
        let part = (0..257).map(|i| g[i] * along[i] as f64 / size).sum::<f64>();
        (0..257).for_each(|i| g[i] -= part * along[i] as f64 / size);
        let length = g.iter().map(|x| x * x).sum::<f64>().sqrt();
        let unit = |i: usize| lean * along[i] as f64 / size + (1.0 - lean * lean).sqrt() * g[i] / length;
        let a: Vec<i64> = (0..257).map(|i| (unit(i) * (d * 4098) as f64).round() as i64).collect();
        let (norm, inner) =
            (a.iter().map(|x| x * x).sum::<i64>(), a.iter().zip(&along).map(|(x, y)| x * y).sum::<i64>());
        if norm % (d * d) == 0 && norm <= d * d * NORM * NORM && inner.rem_euclid(d) == residue {
            return a;
        }
    }
}

/// Under a lucky oracle a fraction passes the test. Sixths then prove their true score and never a wrapped one, and
/// ninths, past the denominators that the cut bears, prove a wrapped one.
#[test]
fn fractions_under_a_lucky_oracle() {
    let mut d = Draw::new("glaze-lasting/test", &[b"fractions"]);
    let mut play = |n: u64, den: i64, lean: f64, wrap: bool| {
        let mut w = world(n);
        let mut v = w.witness();
        let a = fraction(&w, den, lean, if wrap { P as i64 % den } else { 0 }, &mut d);
        (0..257).for_each(|i| v[at::A + i] = f(a[i]) * f(den).inverse());
        assert!(lab::put(
            &mut v,
            &w.numbers,
            0,
            NORM * NORM - a.iter().map(|x| x * x).sum::<i64>() / (den * den)
        ));
        let fits = w.fit(&mut v);
        let off = v[at::N1].centered() - w.inner(&a) / den / CUT;
        assert_eq!(off.abs() > 1, wrap);
        assert!(!w.passes_plain(&v, &Cheat::default()));
        (fits, w.passes_plain(&v, &Cheat { lucky: Some((&a, den)), ..Cheat::default() }))
    };
    for n in 50..52 {
        assert_eq!(play(n, 6, 0.3, false), (true, true));
        assert_eq!(play(n, 6, 0.9999, true), (false, false));
        assert_eq!(play(n, 5, 0.9999, true), (false, false));
        assert_eq!(play(n, 9, 0.9, true), (true, true));
    }
}

/// The numbers of every row lie in the ranges that both sides test.
#[test]
fn the_numbers_of_each_row_are_taken() {
    let (mut w, mut seen, cap) = (world(70), 0, vec![0; PLAIN.cap_bytes()]);
    w.radius = -1;
    for row in (0..=255).filter_map(glaze_joined::rows::row) {
        let n = glaze_joined::rows::follows(&row).numbers;
        w.numbers = Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, n1: n.n1 };
        let refusal = relation::prove(&w.statement(), &w.block(), &cap, &w.pre, w.radius, &[0; 32]).err();
        assert_eq!(refusal, Some(Fail::Witness));
        seen += 1;
    }
    assert!(seen >= 10);
}
