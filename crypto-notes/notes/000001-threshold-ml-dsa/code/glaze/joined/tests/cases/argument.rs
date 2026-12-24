//! The argument on fresh witnesses with true scores, and against cheating provers, each with a control. The file that
//! includes this one names the layout.
use super::L;
use glaze::draw::Draw;
use glaze::latent::{self, Toss};
use glaze::params::{P, UNITS_PER_LN2};
use glaze::rotation::Rotation;
use glaze::tables::{HIGH, LOW};
use glaze_joined::form::{NARROW, Params};
use glaze_joined::keyblock;
use glaze_joined::relation::lab::{self, Cheat};
use glaze_joined::relation::{self, Block, Fail, NORM, Numbers, Opened, Pre, Statement, at};
use glaze_joined::{range, short};
use glaze_proof::Fp;
use glaze_proof::params::{LOG_P, log2_binom};
use std::f64::consts::LN_2;

more!();

const CUT: i64 = 1 << 20;

/// A party's block with one called attempt.
struct World {
    context: [u8; 70],
    binding: [u8; 64],
    attempt: u64,
    numbers: Numbers,
    c: [i64; 256],
    rotation: Vec<i16>,
    shifts: [u8; 2],
    lambda: [[Fp; 4]; 4],
    upsilon: [[Fp; 128]; 4],
    tie: [Fp; 4],
    score: Fp,
    link: [Fp; 4],
    seed: [u8; 32],
    kappa: [i32; 128],
    nu: [Fp; 4],
    pre: Pre,
    radius: i64,
    /// The integer vector k, and the gap between the true and the proved score in units.
    k: Vec<i64>,
    gap: i64,
}

fn f(x: i64) -> Fp {
    Fp::from_i64(x)
}

fn normal(d: &mut Draw) -> f64 {
    glaze::normal::standard(d) as f64 / 2f64.powi(80)
}

/// The numbers of a row with this B, widening and slack in nats, and the scale.
fn numbers(big_b: f64, m1: i64, slack: f64) -> (Numbers, f64) {
    let unit = LN_2 / UNITS_PER_LN2 as f64;
    let m0 = (401.7 * big_b).ceil() as i64;
    let scale = 6.0 * 2f64.powi(21) / (m0 as f64 * LN_2);
    let b = (scale * big_b) as i64;
    let t = 2f64.powi(21) * unit * m1 as f64;
    let constant = 128.5 * t.ln_1p() - (b as f64 / scale).powi(2) / (2.0 * (1.0 + t));
    let n1 = (b * 25_998_000 + CUT - 1) / CUT;
    let (constant, slack) = ((constant / unit).round() as i64, (slack / unit) as i64);
    (Numbers { m0, m1, b, constant, slack, n1, layout: L }, scale)
}

const ROWS: [(usize, f64, i64, f64); 4] =
    [(60, 0.0745, 170, 0.0022), (49, 0.1469, 320, 0.0042), (60, 0.039, 0, 0.0014), (49, 0.0905, 300, 0.0027)];

fn world(n: u64) -> World {
    let (tau, big_b, m1, slack) = ROWS[n as usize % 4];
    let (numbers, scale) = numbers(big_b, m1, slack);
    let mut d = Draw::new("glaze-joined/test", &[&n.to_le_bytes()]);
    let mut c = [0i64; 256];
    while c.iter().filter(|&&x| x != 0).count() < tau {
        c[d.below(256) as usize] = 1 - 2 * d.below(2) as i64;
    }
    let mut kappa = [0i32; 128];
    kappa[0] = (numbers.b as f64 * 0.8 / (tau as f64).sqrt()) as i32;
    let mut whole = [kappa[0] as i64; 256];
    for t in 1..128 {
        kappa[t] = (normal(&mut d) * kappa[0] as f64 / 100.0).round() as i32;
        (whole[t], whole[256 - t]) = (kappa[t] as i64, -kappa[t] as i64);
    }
    whole[128] = 0;
    let (kc, pad) = glaze::score::pad(&whole, &c, numbers.b).expect("a pad");
    let turn = Rotation::expand(&d.key(), 0, 0);
    let rotation: Vec<i16> = turn.rounded().iter().map(|&x| (x + d.below(2) as i16) >> 1).collect();
    let mut fixed = latent::fix(&mut d);
    let shifts = [d.below(32) as u8, d.below(32) as u8];
    if n % 3 == 1 {
        fixed.j = (63 - shifts[0] as usize) % 32;
    }
    let l =
        latent::draw(&mut d, &fixed, &Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize }, &turn);
    let (rho, g) = (l.rho as f64 / 2f64.powi(64), |i: usize| l.g[i] as f64 / 2f64.powi(80));
    let room = (numbers.b * numbers.b - kc.iter().map(|x| x * x).sum::<i64>()) as f64;
    let inner = (0..256).map(|i| kc[i] as f64 * g(i)).sum::<f64>() + room.sqrt() * g(256);
    let unit = LN_2 / UNITS_PER_LN2 as f64;
    let theta =
        -inner / scale / unit - 2f64.powi(20) * m1 as f64 * rho * rho + normal(&mut d) / 16384.0 / unit;
    let theta = theta.round() as i64 + numbers.constant;
    let mut fp = || Fp::new(d.below(P));
    let (e, mu, nu) = ([fp(), fp(), fp(), fp()], [fp(), fp(), fp(), fp()], [fp(), fp(), fp(), fp()]);
    let lambda: [[Fp; 4]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| fp()));
    let upsilon: [[Fp; 128]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| fp()));
    let link = std::array::from_fn(|j| (0..4).fold(mu[j], |s, p| s + lambda[p][j] * e[p]));
    let attempt = 40 + n;
    let pre =
        Pre { a: std::array::from_fn(|i| fixed.a[i] as i32), j: [fixed.j as u8, fixed.j2 as u8], e, mu };
    let radius = ((l.rho + (1 << 53)) >> 54) as i64;
    let mut k = kc.to_vec();
    k.push(pad);
    let mut w = World {
        context: [n as u8; 70],
        binding: [n as u8 ^ 9; 64],
        attempt,
        numbers,
        c,
        rotation,
        shifts,
        lambda,
        upsilon,
        tie: keyblock::tie(&kappa, &nu, &upsilon),
        score: e[attempt as usize % 4] + f(theta),
        link,
        seed: d.key(),
        kappa,
        nu,
        pre,
        radius,
        k,
        gap: 0,
    };
    let n1 = (w.inner(&fixed.a) + CUT / 2).div_euclid(CUT);
    w.gap = theta - numbers.constant + numbers.m0 * radius * n1 + m1 * radius * radius;
    w
}

impl World {
    fn statement(&self) -> Statement {
        Statement {
            context: self.context,
            binding: self.binding,
            attempt: self.attempt,
            numbers: self.numbers,
            c: self.c,
            rotation: self.rotation.clone(),
            shifts: self.shifts,
            lambda: self.lambda,
            upsilon: self.upsilon,
            tie: self.tie,
            score: self.score,
            link: self.link,
        }
    }

    fn block(&self) -> Block {
        Block { layout: L, context: self.context, seed: self.seed, kappa: self.kappa, nu: self.nu }
    }

    /// The transpose of the rotation times k.
    fn along(&self) -> Vec<i64> {
        (0..257).map(|i| (0..257).map(|t| self.k[t] * self.rotation[t * 257 + i] as i64).sum()).collect()
    }

    fn inner(&self, a: &[i64]) -> i64 {
        self.along().iter().zip(a).map(|(x, y)| x * y).sum()
    }

    fn witness(&self) -> Vec<Fp> {
        let (w, holds) = lab::witness_of(&self.statement(), &self.block(), &self.pre, self.radius);
        assert!(holds);
        w
    }

    /// Sets the cut, n1 and the score for the residues of the direction in w, with no slack, and says whether n1
    /// lies in its range.
    fn fit(&mut self, w: &mut [Fp]) -> bool {
        let inner = lab::products(&self.statement(), w).centered();
        self.cut(w, inner)
    }

    /// The same for a given inner product.
    fn cut(&mut self, w: &mut [Fp], inner: i64) -> bool {
        let n1 = (inner + CUT / 2).div_euclid(CUT);
        w[at::N1] = f(n1);
        lab::put(w, &self.numbers, 7, inner - n1 * CUT + CUT / 2);
        lab::put(w, &self.numbers, 8, self.numbers.slack);
        let n = &self.numbers;
        self.score = self.pre.e[self.attempt as usize % 4] + f(n.constant)
            - w[at::RADIUS] * (f(n.m0) * f(n1) + f(n.m1) * w[at::RADIUS]);
        lab::put(w, &self.numbers, 6, n1 + self.numbers.n1)
    }

    /// Whether the verifier takes the cheater's proof for the digests that the cheater listed.
    fn passes(&self, w: &[Fp], cheat: &Cheat) -> bool {
        let (listed, proof) = lab::prove(&self.statement(), &self.block(), w, cheat);
        let seen = if cheat.lucky.is_some() || cheat.untested {
            lab::verify(&self.statement(), &proof, cheat)
        } else {
            relation::verify(&self.statement(), &proof)
        };
        seen == Some(listed)
    }

    fn honest(&self) -> (Opened, Vec<u8>) {
        let (block, cap) = relation::commit(&self.block());
        let leaf = relation::leaves(&self.block(), self.attempt, std::slice::from_ref(&self.pre))[0];
        let proof = relation::prove(&self.statement(), &self.block(), &cap, &self.pre, self.radius, &[7; 32]);
        (Opened { block, leaf }, proof.expect("a proof"))
    }
}

/// A proof with no work at one step passes under its own layout alone.
#[test]
fn the_verifier_asks_for_the_work() {
    for step in 0..2 {
        let mut w = world(3);
        w.numbers.layout.block.work[step] = 0;
        let block = Block { layout: w.numbers.layout, ..w.block() };
        let cap = relation::commit(&block).1;
        let proof =
            relation::prove(&w.statement(), &block, &cap, &w.pre, w.radius, &[7; 32]).expect("a proof");
        assert!(relation::verify(&w.statement(), &proof).is_some());
        w.numbers.layout = L;
        assert!(relation::verify(&w.statement(), &proof).is_none());
    }
}

#[test]
fn honest_proofs_pass_with_their_true_scores() {
    let (mut bytes, mut most, n) = (0, 0f64, 16);
    for i in 0..n {
        let w = world(i);
        assert!(lab::missed(&w.statement(), &w.witness()).is_empty());
        let (listed, proof) = w.honest();
        assert_eq!(relation::verify(&w.statement(), &proof), Some(listed));
        assert!(
            proof.len() <= L.most_proof() && (proof.len() - L.proof_front()).is_multiple_of(L.block.digest)
        );
        bytes += proof.len();
        most = most.max(w.gap.abs() as f64 / w.numbers.slack as f64);
    }
    println!("mean length {} B, largest share of the slack {most:.3}", bytes / n as usize);
    let mean = if L == NARROW { 25_000..26_000 } else { 34_000..35_000 };
    assert!(mean.contains(&(bytes / n as usize)) && most < 0.5);
}

#[test]
fn a_proof_serves_its_own_statement_alone() {
    let w = world(20);
    let (listed, proof) = w.honest();
    type Change = fn(&mut World);
    let changes: [Change; 12] = [
        |w| w.context[3] ^= 1,
        |w| w.binding[63] ^= 1,
        |w| w.attempt += 4,
        |w| w.numbers.slack += 1,
        |w| w.c[0] = 1 - w.c[0].abs(),
        |w| w.rotation[66_048] += 1,
        |w| w.shifts[1] ^= 1,
        |w| w.lambda[3][3] += Fp::ONE,
        |w| w.upsilon[2][5] += Fp::ONE,
        |w| w.tie[0] += Fp::ONE,
        |w| w.score += Fp::ONE,
        |w| w.link[2] += Fp::ONE,
    ];
    for (i, change) in changes.iter().enumerate() {
        let mut other = world(20);
        change(&mut other);
        assert_eq!(relation::verify(&other.statement(), &proof), None, "{i}");
    }
    // Each byte of a sample, the last one, and a byte more or less.
    for at in (0..proof.len()).step_by(97).chain([proof.len() - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= 1 << (at % 8);
        assert_ne!(relation::verify(&w.statement(), &bad), Some(listed), "{at}");
    }
    let mut longer = proof.clone();
    longer.push(0);
    assert_eq!(relation::verify(&w.statement(), &longer), None);
    assert_eq!(relation::verify(&w.statement(), &proof[..proof.len() - 1]), None);
    assert_eq!(relation::verify(&w.statement(), &[]), None);
    assert_eq!(relation::verify(&w.statement(), &vec![0xff; proof.len()]), None);
    assert_eq!(relation::verify(&w.statement(), &proof), Some(listed));
    let cut = Statement { rotation: w.rotation[1..].to_vec(), ..w.statement() };
    assert_eq!(relation::verify(&cut, &proof), None);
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
    let (base, mut d) = (world(24), Draw::new("glaze-joined/test", &[b"bounds"]));
    let (truth, cap) = (base.witness(), relation::commit(&base.block()).1);
    let named = (0..31).find(|&s| truth[lab::bit(&L, 1) + s] == Fp::ONE).expect("a low shell") as i64;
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
            assert!(w.fit(&mut v) && lab::missed(&w.statement(), &v).is_empty(), "{i} {x}");
            let (listed, proof) = lab::prove(&w.statement(), &w.block(), &v, &Cheat::default());
            assert_eq!(lab::verify(&w.statement(), &proof, &Cheat::default()), Some(listed), "{i} {x}");
            assert_eq!(relation::verify(&w.statement(), &proof).is_some(), x == at_bound, "{i} {x}");
            let own = relation::prove(&w.statement(), &w.block(), &cap, &w.pre, w.radius, &[1; 32]);
            assert_eq!(own.err() == Some(Fail::Form), x == past, "{i} {x}");
        }
    }
}

/// A true z on a mask that is too long meets all constraints, and only the bound on its length refuses it.
#[test]
fn a_long_z_is_refused() {
    let (w, long) = (world(25), Cheat { long: true, ..Cheat::default() });
    let (listed, proof) = lab::prove(&w.statement(), &w.block(), &w.witness(), &long);
    assert_eq!(lab::verify(&w.statement(), &proof, &long), Some(listed));
    assert_eq!(relation::verify(&w.statement(), &proof), None);
    assert!(w.passes(&w.witness(), &Cheat::default()));
}

/// For each constraint from the norm to the tie, a witness that misses it and no other.
#[test]
fn each_constraint_refuses_alone() {
    for k in 0..149 {
        let mut w = world(if k == 4 { 28 } else { 27 });
        let mut v = w.witness();
        let named = (0..63).find(|&s| v[lab::bit(&L, 1) + s] == Fp::ONE).expect("a shell");
        let inner = lab::products(&w.statement(), &mut v).centered();
        let flip = |v: &mut [Fp], group: usize| v[lab::bit(&L, group)] = Fp::ONE - v[lab::bit(&L, group)];
        match k {
            0 => flip(&mut v, 0),
            1 => {
                (v[lab::bit(&L, 1) + named], v[at::RADIUS], v[at::FIRST]) = (Fp::ZERO, Fp::ZERO, Fp::ZERO);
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
            141..145 => v[at::MU + k - 141] += Fp::ONE,
            _ => w.tie[k - 145] += Fp::ONE,
        }
        assert_eq!(lab::missed(&w.statement(), &v), [k]);
        assert!(!w.passes(&v, &Cheat::default()), "{k}");
    }
}

#[test]
fn a_prover_refuses_a_false_statement() {
    type Change = fn(&mut World);
    let changes: [Change; 9] = [
        |w| w.score += f(2 * w.numbers.slack),
        |w| w.score -= f(2 * w.numbers.slack),
        |w| w.link[0] += Fp::ONE,
        |w| w.tie[3] += Fp::ONE,
        |w| w.radius += 8192,
        |w| w.radius = -w.radius,
        |w| w.pre.a[9] += 1000,
        |w| w.pre.j[1] += 32,
        |w| w.numbers.b /= 2,
    ];
    let cap = relation::commit(&world(21).block()).1;
    let prove =
        |w: &World, cap: &[u8]| relation::prove(&w.statement(), &w.block(), cap, &w.pre, w.radius, &[1; 32]);
    for (i, change) in changes.iter().enumerate() {
        let mut w = world(21);
        change(&mut w);
        assert_eq!(prove(&w, &cap).err(), Some(Fail::Witness), "{i}");
    }
    let mut w = world(21);
    assert_eq!(prove(&w, &cap[1..]).err(), Some(Fail::Form));
    // The slack holds to its last unit on both sides.
    let (score, gap, slack) = (w.score, w.gap, w.numbers.slack);
    for (edge, holds) in [(slack, true), (slack + 1, false), (-slack, true), (-slack - 1, false)] {
        w.score = score + f(edge - gap);
        let proof = prove(&w, &cap);
        assert_eq!(proof.is_ok(), holds);
        assert!(proof.map_or(true, |p| relation::verify(&w.statement(), &p).is_some()));
    }
}

#[test]
fn false_witnesses_are_refused() {
    // Control: the cheater's program makes a proof that passes on a true witness.
    let w = world(30);
    let truth = w.witness();
    assert!(w.passes(&truth, &Cheat::default()));
    assert!(!w.passes(&truth, &Cheat { shift: 1, ..Cheat::default() }));
    let places =
        [at::PHI + 5, at::RADIUS, at::PAD, at::LAST, at::N1, at::TOP, at::FIRST, at::E, at::MU + 1, at::A];
    for place in places {
        let change = move |v: &mut [Fp]| v[place] += Fp::ONE;
        assert!(!w.passes(&truth, &Cheat { witness: Some(&change), ..Cheat::default() }), "{place}");
    }
    for group in 0..9 {
        let change = move |v: &mut [Fp]| v[lab::bit(&L, group)] = Fp::ONE - v[lab::bit(&L, group)];
        assert!(!w.passes(&truth, &Cheat { witness: Some(&change), ..Cheat::default() }), "{group}");
    }
    // A block that holds another kappa or another nu misses the tie.
    for place in [at::KAPPA + 7, at::NU + 2] {
        let change = move |v: &mut [Fp]| v[place] += Fp::ONE;
        assert!(!w.passes(&truth, &Cheat { mask: Some(&change), ..Cheat::default() }), "{place}");
    }
    // Control: spare places enter no constraint.
    let change = |v: &mut [Fp]| (v[135], v[832]) = (Fp::ONE, Fp::ONE);
    assert!(w.passes(&truth, &Cheat { mask: Some(&change), ..Cheat::default() }));
    for statement in 0..3 {
        let mut other = world(30);
        match statement {
            0 => other.score += f(2 * other.numbers.slack),
            1 => other.link[1] += Fp::ONE,
            _ => other.tie[1] += Fp::ONE,
        }
        assert!(!other.passes(&truth, &Cheat::default()));
    }
}

/// A committed mask of 2 makes the top bit of the slack 2, and all other constraints hold for a score past the slack.
#[test]
fn a_mask_that_is_no_bit_is_refused() {
    let mut w = world(31);
    let mut v = w.witness();
    let (top, slack) = (lab::bit(&L, 8), w.numbers.slack);
    lab::put(&mut v, &w.numbers, 8, slack / 2);
    v[top] = f(2);
    w.score += f(2 * slack + slack / 2 - slack - w.gap);
    assert!(lab::missed(&w.statement(), &v).is_empty());
    let two = move |m: &mut [Fp]| m[top] = f(2);
    assert!(!w.passes(&v, &Cheat { mask: Some(&two), ..Cheat::default() }));
}

/// For each bit a witness that meets all other constraints with a mask that is no bit at this place alone. In a range
/// it makes up for a changed bit, and among the shells it is -1 beside two ones.
#[test]
fn each_bit_needs_its_own_constraint() {
    let truth = world(27).witness();
    for group in 0..9 {
        let (first, count) = (lab::bit(&L, group), relation::GROUPS[group]);
        for i in 0..count {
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
            assert!(value.to_u64() > 1 && lab::missed(&w.statement(), &v).is_empty(), "{group} {i}");
            assert!(!w.passes(&v, &Cheat { mask: Some(&change), ..Cheat::default() }), "{group} {i}");
        }
    }
}

#[test]
fn the_shell_is_the_one_that_the_shifts_name() {
    for n in [32, 34] {
        let mut w = world(n);
        let truth = w.witness();
        let named = (0..63).find(|&s| truth[lab::bit(&L, 1) + s] == Fp::ONE).expect("a shell");
        assert_eq!(named >= 31, n % 3 == 1);
        for other in [0, 30, 31, 62].into_iter().filter(|&s| s != named) {
            let mut v = truth.clone();
            let radius = (LOW[other] + HIGH[other]) as i64 / 2;
            (v[lab::bit(&L, 1) + named], v[lab::bit(&L, 1) + other]) = (Fp::ZERO, Fp::ONE);
            (v[at::RADIUS], v[at::TOP]) = (f(radius), f((other >= 31) as i64));
            assert!(lab::put(&mut v, &w.numbers, 2, radius - LOW[other] as i64));
            assert!(lab::put(&mut v, &w.numbers, 3, HIGH[other] as i64 - radius));
            assert!(w.fit(&mut v));
            // Only the two constraints on the indices can fail.
            let missed = lab::missed(&w.statement(), &v);
            assert!(!missed.is_empty() && missed.iter().all(|&k| k == 3 || k == 4), "{missed:?}");
            assert!(!w.passes(&v, &Cheat::default()));
        }
        // Control: another radius of the named shell passes, up to its ends.
        let mut v = truth.clone();
        v[at::RADIUS] = f(HIGH[named] as i64);
        lab::put(&mut v, &w.numbers, 2, (HIGH[named] - LOW[named]) as i64);
        lab::put(&mut v, &w.numbers, 3, 0);
        assert!(w.fit(&mut v) && w.passes(&v, &Cheat::default()));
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
        assert!(lab::missed(&w.statement(), &v).contains(&7));
        assert!(!w.passes(&v, &Cheat::default()));
    }
    for other in [pad - 1, pad + 1, -pad] {
        let mut v = truth.clone();
        v[at::PAD] = f(other);
        let x = room - other * other;
        assert!(!(lab::put(&mut v, &w.numbers, 4, x) & lab::put(&mut v, &w.numbers, 5, 2 * other - x)));
        assert!(w.fit(&mut v) && !w.passes(&v, &Cheat::default()));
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
    for n in [40, 41, 43] {
        let mut w = world(n);
        let (mut v, honest) = (w.witness(), w.score);
        let rest = (2..257).fold(Fp::ZERO, |s, i| s + v[at::A + i] * v[at::A + i]);
        lab::put(&mut v, &w.numbers, 0, 40_000);
        let mut d = Draw::new("glaze-joined/test", &[b"long"]);
        loop {
            let u = Fp::new(d.below(P));
            let Some(x) = root(f(NORM * NORM - 40_000) - rest - u * u) else { continue };
            (v[at::A], v[at::A + 1]) = (u, x);
            if w.fit(&mut v) && v[at::N1].centered() < -700_000 {
                break;
            }
        }
        assert!(lab::missed(&w.statement(), &v).is_empty());
        assert!((w.score - honest).centered() as f64 > 0.4 * UNITS_PER_LN2 as f64);
        assert!(!w.passes(&v, &Cheat::default()));
        assert!(w.passes(&v, &Cheat { untested: true, ..Cheat::default() }));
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
    let mut d = Draw::new("glaze-joined/test", &[b"fractions"]);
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
        assert!(!w.passes(&v, &Cheat::default()));
        (fits, w.passes(&v, &Cheat { lucky: Some((&a, den)), ..Cheat::default() }))
    };
    for n in 50..54 {
        assert_eq!(play(n, 6, 0.3, false), (true, true));
        assert_eq!(play(n, 6, 0.9999, true), (false, false));
        assert_eq!(play(n, 5, 0.9999, true), (false, false));
        assert_eq!(play(n, 9, 0.9, true), (true, true));
    }
}

#[test]
fn the_key_block_shows_the_range() {
    let mut w = world(60);
    (w.kappa[0], w.kappa[1], w.kappa[127]) = (29_524, -364, 364);
    w.tie = keyblock::tie(&w.kappa, &w.nu, &w.upsilon);
    let digest = keyblock::commit(&w.block());
    let proof = keyblock::prove(&w.block(), &w.binding, &w.upsilon).expect("a proof");
    let holds = |d: &[u8; 64], t: &[Fp; 4], p: &[u8]| {
        keyblock::verify(&L, &w.context, d, &w.binding, &w.upsilon, t, p)
    };
    assert!(proof.len() == L.key_proof() && holds(&digest, &w.tie, &proof));
    for at in (0..proof.len()).step_by(211).chain([proof.len() - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= 1 << (at % 8);
        assert!(!holds(&digest, &w.tie, &bad), "{at}");
    }
    assert!(!holds(&digest, &w.tie, &proof[1..]) && !holds(&[0; 64], &w.tie, &proof));
    assert!(!keyblock::verify(&L, &w.context, &digest, &[0; 64], &w.upsilon, &w.tie, &proof));
    assert!(!keyblock::verify(&L, &[9; 70], &digest, &w.binding, &w.upsilon, &w.tie, &proof));
    // A proof on a block that was made after the list, under the listed digest, beside the same on the listed block.
    let late = Block { seed: [5; 32], ..w.block() };
    assert!(!holds(&digest, &w.tie, &keyblock::lab::named(&late, &digest, &w.binding, &w.upsilon)));
    assert!(holds(&digest, &w.tie, &keyblock::lab::named(&w.block(), &digest, &w.binding, &w.upsilon)));
    // A false tie, and a digit of 2 that gives the true tie of kappa_127 = 364 + 364.
    let mut tie = w.tie;
    tie[2] += Fp::ONE;
    let (d, p) = keyblock::lab::changed(&w.block(), &|_| {}, &w.binding, &w.upsilon, &tie);
    assert!(d == digest && !holds(&d, &tie, &p));
    let mut long = w.kappa;
    long[127] = 728;
    let tie = keyblock::tie(&long, &w.nu, &w.upsilon);
    let (d, p) = keyblock::lab::changed(&w.block(), &|v| v[1280] = f(2), &w.binding, &w.upsilon, &tie);
    assert!(!holds(&d, &tie, &p));
    // Control: a changed bit with its tie passes.
    long[127] = 0;
    let tie = keyblock::tie(&long, &w.nu, &w.upsilon);
    let (d, p) = keyblock::lab::changed(&w.block(), &|v| v[1280] = Fp::ZERO, &w.binding, &w.upsilon, &tie);
    assert!(holds(&d, &tie, &p));
    for (t, x) in [(0, 29_525), (0, -29_525), (5, 365), (5, -365)] {
        let mut w = world(60);
        w.kappa[t] = x;
        assert_eq!(keyblock::prove(&w.block(), &w.binding, &w.upsilon).err(), Some(Fail::Witness));
    }
}

/// Each tie, each bit of kappa_0 and bits of each ninth coefficient refuse alone. All bits are zero in this key, and a
/// digit of 1 with its tie passes where a digit of 2 with its tie fails.
#[test]
fn ties_and_bits_of_the_key_block_refuse_alone() {
    let mut w = world(61);
    w.kappa = [-364; 128];
    w.kappa[0] = -29_524;
    let play = |t: usize, i: usize, digit: i64, wrong: usize| {
        let (at, bound) = if t == 0 { (4 + i, 59_048) } else { (20 + 10 * (t - 1) + i, 728) };
        let mut kappa = w.kappa;
        kappa[t] += (digit * range::weight(bound, i) as i64) as i32;
        let mut tie = keyblock::tie(&kappa, &w.nu, &w.upsilon);
        if wrong < 4 {
            tie[wrong] += Fp::ONE;
        }
        let (d, p) = keyblock::lab::changed(&w.block(), &|v| v[at] = f(digit), &w.binding, &w.upsilon, &tie);
        keyblock::verify(&L, &w.context, &d, &w.binding, &w.upsilon, &tie, &p)
    };
    assert!(play(0, 15, 1, 4) && play(127, 9, 1, 4) && (0..4).all(|j| !play(1, 0, 1, j)));
    assert!((0..16).all(|i| !play(0, i, 2, 4)));
    assert!((1..128).step_by(9).all(|t| !play(t, t % 10, 2, 4)) && (0..10).all(|i| !play(127, i, 2, 4)));
}

/// The errors for one call of a hash, from the layouts. The test of shortness has 2^-196.4 and 2^-230.1 at the pinned
/// constants (calc/variants/glaze_joined_rows.py and glaze_wide_terms.py).
#[test]
fn the_errors_sum_to_under_the_level() {
    let narrow = L == NARROW;
    assert_eq!((L.test.sigma, L.test.z_bits, short::SIZES[0]), (60 * 32 * NORM, 26, 26_772_563));
    assert_eq!(L.test.rows, if narrow { 70 } else { 82 });
    let total = |p: &Params, more: f64| {
        let (n, d0, at) = (1u64 << p.log_leaves, p.test_length() as u64 - 1, p.points as u64);
        let points = log2_binom(p.degree() as u64, at) - log2_binom(P - (1 << 20), at);
        let positions = p.positions as u64;
        let errors = [
            log2_binom(n, d0 + 2) - p.tests as f64 * LOG_P,
            -(p.combinations as f64) * LOG_P,
            points - p.work[0] as f64,
            log2_binom(d0, positions) - log2_binom(n, positions) - p.work[1] as f64,
            more,
        ];
        errors.iter().map(|e| (e + 192.0).exp2()).sum::<f64>().log2() - 192.0
    };
    let (block, key) = (relation::setup(&L), keyblock::setup(&L));
    let columns = if narrow { (70, 35, 97, 33) } else { (74, 37, 101, 34) };
    assert_eq!((block.shape.nu, block.shape.nc, key.shape.nu, key.shape.nc), columns);
    assert_eq!(block.shape.test_len(), L.block.tests * L.block.test_length());
    let [test, sum, key_sum, level] =
        if narrow { [-196.4, -192.6, -194.0, -192.0] } else { [-230.1, -229.5, -233.9, -228.0] };
    assert!(total(&L.block, test) < sum && total(&L.key, -999.0) < key_sum);
    assert!(total(&Params { positions: L.block.positions - 1, ..L.block }, test) > level);
    assert!(total(&Params { tests: L.block.tests - 1, ..L.block }, test) > level);
    // The cut bears sixths at the largest b and N1: both sides add up to less than P, and for sevenths they do not.
    let sides = 1_120_700 * CUT + CUT / 2 + 8450 * relation::MOST_B * NORM;
    assert!(6 * sides < P as i64 && 7 * sides > P as i64);
}

/// The numbers of every row lie in the ranges that both sides test: a statement with them fails at its witness, and
/// one with a larger b at its form.
#[test]
fn the_numbers_of_each_row_are_taken() {
    let (mut w, mut seen) = (world(70), 0);
    let cap = vec![0; L.block.cap_bytes()];
    w.radius = -1;
    for row in (0..=255).filter_map(glaze_joined::rows::row) {
        w.numbers = Numbers { layout: L, ..glaze_joined::rows::follows(&row).numbers };
        let refusal =
            |w: &World| relation::prove(&w.statement(), &w.block(), &cap, &w.pre, w.radius, &[0; 32]).err();
        assert_eq!(refusal(&w), Some(Fail::Witness));
        w.numbers.b = relation::MOST_B + 1;
        assert_eq!(refusal(&w), Some(Fail::Form));
        seen += 1;
    }
    // A statement of another layout than the block's, with equal lengths.
    let mut w = world(70);
    w.radius = -1;
    w.numbers.layout.block.work[0] += 1;
    let refusal = relation::prove(&w.statement(), &w.block(), &cap, &w.pre, w.radius, &[0; 32]).err();
    assert_eq!(refusal, Some(Fail::Form));
    assert!(seen >= 10);
}
