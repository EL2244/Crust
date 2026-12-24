//! The last stage against Lean. The file vectors/last-stage.txt lists the steps of Lean's Split and Heads, and
//! the numbers that its claims on noise read. These tests run the lists one line at a time on uniform pairs,
//! with the plain key switch and with products formed from coefficients, and compare the words with those of
//! the evaluator.
use super::*;
use crate::bgv::{PRIMES, places, zeros};
use crate::circuit::{CONJUGATE_LEVEL, CONJUGATE_ROWS};
use crate::dealer::{ROW_BOUND, SEED_BOUND, conjugate_factor};
use crate::generator::MASK_OFFSET;
use crate::kernel::mulm;
use crate::keys::*;
use crate::noise::{self, KEY_BOUNDS, NoiseBound};
use crate::plaintext::{FULL, ODD, P4, PiPower, ROWS, Slots};
use crate::readout::{exponential_weights, one_hot_weights};
use crate::testing::Rng;
use crate::testing::digest;
use crate::weights::{Weights, nonce_weights, roots};
use num_bigint::BigUint;

const TEXT: &str = include_str!("../../vectors/last-stage.txt");

/// Lean's names of the keys in its order, and the places of these keys in the crate.
const KEYS: [(&str, usize); 25] = [
    ("rk", RELINEARIZE),
    ("ks1", TO_OPENING),
    ("gen", ROTATE_16_TOP),
    ("frob", FROBENIUS),
    ("rs8", INVERT_ZETA5),
    ("x5", ROTATE_SOURCE),
    ("z11", ZETA11_SOURCE),
    ("x511", INVERT_SOURCE),
    ("rk_mid", RELINEARIZE_LOW),
    ("k96", ROTATE_96),
    ("rs0", ROTATE),
    ("rs1", ROTATE + 1),
    ("rs2", ROTATE + 2),
    ("rs3", ROTATE + 3),
    ("rs4", ROTATE + 4),
    ("rs5", ROTATE + 5),
    ("rs6", ROTATE + 6),
    ("rs7", INVERT_X),
    ("gol1", SHIFT_ZETA11),
    ("gol2", SHIFT_ZETA11 + 1),
    ("gol3", SHIFT_ZETA11 + 2),
    ("gol4", SHIFT_ZETA11 + 3),
    ("gol5", SHIFT_ZETA11 + 4),
    ("z2", NEXT_COSET),
    ("z4", NEXT_COSET + 1),
];

/// One line of a list. Each forms a pair from earlier pairs, which it names by their lines.
#[derive(Clone, Copy, PartialEq)]
enum Line {
    Input(usize),
    /// The product with the dual element of weights, by their kind and attempt, over a gain.
    Dual(usize, [usize; 2], usize),
    /// One switch by the key at this place of KEYS.
    Turn(usize, usize),
    Add(usize, usize),
    Sub(usize, usize),
    /// The products with X^s and with zeta_5^s.
    Power(usize, usize),
    Root(usize, usize),
}

/// The lines, and the traces over zeta_5 that end them: a line and the element by which it is multiplied.
#[derive(Clone, Default)]
struct List {
    lines: Vec<Line>,
    folds: Vec<(usize, [i64; 4])>,
}

/// The places of the lists in the file.
const SPLIT: usize = 0;
const HEADS: usize = 1;
const HOT: usize = 2;
const PRODUCT: usize = 3;
const GAMMA: usize = 4;

fn lists() -> Vec<List> {
    let mut lists: Vec<List> = vec![];
    for words in TEXT.lines().map(|line| Vec::from_iter(line.split(' '))) {
        let field = |name: &str| words.iter().find_map(|w| w.strip_prefix(name)?.strip_prefix('=')).unwrap();
        let number = |name: &str, at: usize| field(name).split(',').nth(at).unwrap().parse::<i64>().unwrap();
        let (x, second) = (|| number("in", 0) as usize, |name: &str, at: usize| number(name, at) as usize);
        let weights = || match field("w").split_at(3) {
            ("all", _) => [0, 0],
            ("zer", _) => [1, 0],
            ("hea", k) => [2, k[1..].parse().unwrap()],
            (_, k) => [3, k.parse().unwrap()],
        };
        if words[0] == "list" {
            lists.push(List::default());
        } else if words[0] == "fold" {
            lists.last_mut().unwrap().folds.push((x(), from_fn(|a| number("m", a))));
        } else if let Ok(at) = words[0].parse::<usize>() {
            let lines = &mut lists.last_mut().unwrap().lines;
            assert_eq!(at, lines.len());
            lines.push(match words[1] {
                "input" => Line::Input(second("i", 0)),
                "dual" => Line::Dual(x(), weights(), second("gain", 0)),
                "turn" => Line::Turn(x(), KEYS.iter().position(|key| key.0 == field("key")).unwrap()),
                "add" => Line::Add(x(), second("in", 1)),
                "sub" => Line::Sub(x(), second("in", 1)),
                "power" => Line::Power(x(), second("s", 0)),
                "root" => Line::Root(x(), second("s", 0)),
                other => panic!("no line is named {other}"),
            });
        }
    }
    lists
}

/// The words after the name on each line that starts with it.
fn entries(name: &str) -> Vec<Vec<&'static str>> {
    let rest =
        |line: &'static str| Some(line.strip_prefix(name)?.strip_prefix(' ')?.split([' ', '/']).collect());
    TEXT.lines().filter_map(rest).collect()
}

fn big(word: &str) -> BigUint {
    match word.strip_prefix("0x") {
        Some(digits) => BigUint::parse_bytes(digits.as_bytes(), 16).unwrap(),
        None => word.parse().unwrap(),
    }
}

/// The number on the line of this name, from its limbs of 64 bits if it has several.
fn listed(name: &str) -> BigUint {
    entries(name)[0].iter().rev().fold(BigUint::from(0u8), |x, word| (x << 64u32) + big(word))
}

/// An integer as twice its size, plus 1 if it is negative.
fn zig(x: i64) -> BigUint {
    (2 * x.unsigned_abs() + (x < 0) as u64).into()
}

/// The numbers by which Lean writes the lists.
fn list_code(lists: &[List]) -> Vec<Vec<BigUint>> {
    let line = |line: &Line| match *line {
        Line::Input(i) => vec![0, i],
        Line::Dual(x, [kind, k], gain) => vec![1, x, kind, k, gain],
        Line::Turn(x, key) => vec![2, x, key],
        Line::Add(x, y) => vec![3, x, y],
        Line::Sub(x, y) => vec![4, x, y],
        Line::Power(x, s) => vec![5, x, s],
        Line::Root(x, s) => vec![6, x, s],
    };
    let mut code: Vec<Vec<BigUint>> = vec![];
    for (at, list) in lists.iter().enumerate() {
        let lines = [vec![8, at]].into_iter().chain(list.lines.iter().map(line));
        code.extend(lines.map(|l| l.into_iter().map(BigUint::from).collect()));
        code.extend(
            list.folds.iter().map(|(x, m)| [7u8.into(), (*x).into()].into_iter().chain(m.map(zig)).collect()),
        );
    }
    code
}

/// The 240 weights, in groups of four along zeta_5.
fn weight_code(w: &[i64]) -> Vec<BigUint> {
    (0..ROWS).map(|i| zig(w[i % 4 * 60 + i / 4])).collect()
}

/// The six digests as the Lean model states them (Graupel/Trace/Statement/Last.lean).
const STATED: [(&str, u128); 6] = [
    ("digest lists", 91_984_026_269_281_791_815_135_331_823_275_113_164),
    ("digest numbers", 47_597_599_375_135_226_890_140_718_886_617_729_676),
    ("digest nonce-weights", 73_675_544_908_954_529_170_798_116_575_273_674_526),
    ("digest head-weights", 146_081_115_360_827_612_733_077_998_332_248_364_114),
    ("digest one-hot-weights", 64_842_439_100_100_299_815_292_175_817_802_615_637),
    ("digest conjugate-factors", 112_336_933_956_137_107_896_005_314_147_841_402_486),
];

#[test]
fn the_file_has_the_digests_that_lean_states() {
    for (name, stated) in STATED {
        assert_eq!(listed(name), BigUint::from(stated), "{name}");
    }
    let mut lists = lists();
    assert_eq!(digest(&list_code(&lists)), listed("digest lists"));
    lists[SPLIT].lines.swap(3, 4);
    assert_ne!(digest(&list_code(&lists)), listed("digest lists"), "control: two lines change places");

    let names = ["mask-offset", "constant", "gamma-scale", "conjugate-claim", "bounds", "refused", "starts"];
    let mut code = Vec::from_iter(names.map(|name| Vec::from_iter(entries(name)[0].iter().map(|w| big(w)))));
    code.push(entries("filled")[0].iter().map(|w| zig(w.parse().unwrap())).collect());
    code.extend(entries("verdict").iter().map(|line| Vec::from_iter(line.iter().map(|w| big(w)))));
    assert_eq!(digest(&code), listed("digest numbers"));
    code[1][2] += 1u8;
    assert_ne!(digest(&code), listed("digest numbers"), "control: the top limb of the constant changes");
}

#[test]
fn weights_and_conjugate_factors_are_those_of_lean() {
    let (roots, slots, power) = (roots(), Slots::new(), PiPower::new(FULL));
    let of = |count: usize, w: &(dyn Fn(usize) -> Vec<i64> + Sync)| {
        digest(&(0..count).into_par_iter().map(|at| weight_code(&w(at))).collect::<Vec<_>>())
    };
    let nonce = |shift: usize| {
        of(ATTEMPTS * POLYS, &|at| nonce_weights(&roots, at / POLYS, (at + shift) % POLYS).to_vec())
    };
    assert_eq!(nonce(0), listed("digest nonce-weights"));
    assert_ne!(nonce(1), listed("digest nonce-weights"), "control: the polynomials in another order");
    assert_eq!(of(ATTEMPTS, &|k| exponential_weights(&roots, k).to_vec()), listed("digest head-weights"));
    assert_eq!(of(ATTEMPTS, &|k| one_hot_weights(&roots, k).to_vec()), listed("digest one-hot-weights"));
    let factors = of(CONJUGATE_ROWS * POLYS, &|at| conjugate_factor(&slots, &power, at / POLYS, at % POLYS));
    assert_eq!(factors, listed("digest conjugate-factors"));
}

#[test]
fn the_constants_of_the_rules_are_those_of_lean() {
    let fractions = Vec::from_iter(entries("bounds")[0].iter().map(|w| w.parse::<f64>().unwrap()));
    let due = Vec::from_iter(fractions.chunks(2).map(|x| x[0] / x[1]));
    let kb = &KEY_BOUNDS;
    let found = [kb.smax, kb.ex, kb.etot, kb.s2max, kb.one, SEED_BOUND as f64, kb.row, kb.derived];
    assert_eq!(due, found);
    // The dealer keeps the bounds on norms, which are roots of integers, and the certificate takes no less.
    assert!(kb.prf * noise::SEED_WIDTH >= due[5] && ROW_BOUND as f64 == due[6]);
    let derived = |key: usize| DERIVED.iter().any(|d| d.key == key);
    assert!(KEYS.iter().enumerate().all(|(at, key)| derived(key.1) == (at >= 8)));
    assert!(empty_keys().iter().enumerate().all(|(at, key)| key.error == due[6 + derived(at) as usize]));

    assert_eq!(BigUint::from(MASK_OFFSET), listed("mask-offset"));
    let scale = opening::scaled(1, P4);
    assert!((0..BOTTOM).all(|i| BigUint::from(scale[i]) == listed("gamma-scale") % PRIMES[i]));

    // The bound on a lowered conjugate row of zeros, less the allowances of the division, is the claim on the
    // row over the dropped prime. The crate takes the larger size of pi^4 at all embeddings.
    let (circuit, bound) = (Circuit::new(), Some(Arc::new(NoiseBound::zero())));
    let bare = Ciphertext { c: zeros(CONJUGATE_LEVEL), level: CONJUGATE_LEVEL, factor: 1, e: FULL, bound };
    let (bare, lowered) = (circuit.cx.rescale(bare, 1), circuit.lower_conjugate(zeros(CONJUGATE_LEVEL)));
    let [small, large] = noise::pi_power(FULL).map(|x| x.abs());
    let rule = entries("conjugate-claim")[0][0].parse::<f64>().unwrap() + small.max(large) * due[4] * due[6];
    for (e, allowance) in lowered.bound.unwrap().e.iter().zip(bare.bound.unwrap().e.iter()) {
        let ratio = (e - allowance) * PRIMES[CONJUGATE_LEVEL - 1] as f64 / rule;
        assert!((1.0..1.0003).contains(&ratio), "{ratio}");
    }
}

/// A pair under the opening key by coefficient: the residues of c0 and of c1.
type Residues = [Vec<u32>; 2];

struct Replay {
    engine: Evaluator,
    weights: [Vec<Weights>; 4],
}

/// A uniform pair at the bottom level, with a bound of its own.
fn pair(r: &mut Rng) -> Ciphertext {
    let mut bound = NoiseBound::opaque(r.below(1 << 20) as f64);
    bound.a.iter_mut().for_each(|a| a.re = r.below(1 << 30) as f64);
    Ciphertext { c: r.halves(BOTTOM, 0), level: BOTTOM, factor: 1, e: FULL, bound: Some(Arc::new(bound)) }
}

/// 385 times the element dual to the weights, by coefficient. It sums each weight times the product over the
/// three odd roots of 1/zeta - 1, for the root zeta of the weight's row. On the basis of an axis, 1/zeta lies
/// half the axis further, and -1 is the sum of the basis.
fn dual(w: &Weights) -> Vec<i64> {
    let mut rows = w.to_vec();
    for (r, stride) in ODD {
        let at = |row: usize, k: usize| row - row / stride % (r - 1) * stride + k % (r - 1) * stride;
        let entry = |row: usize| {
            rows[at(row, row / stride % (r - 1) + (r - 1) / 2)]
                + (0..r - 1).map(|k| rows[at(row, k)]).sum::<i64>()
        };
        rows = (0..ROWS).map(entry).collect();
    }
    (0..DEGREE).map(|j| if j % ROW == 0 { rows[j / ROW] } else { 0 }).collect()
}

/// The coefficient of X^i in X^e, where X^256 = -1.
fn in_power(e: usize, i: usize) -> i64 {
    if i == e % ROW { [1, -1][e / ROW % 2] } else { 0 }
}

impl Replay {
    /// An evaluator with uniform rows for the digits that the last stage meets.
    fn new(r: &mut Rng) -> Self {
        let (mut engine, roots) = (Evaluator::without_rows(), roots());
        let Circuit { cx, keys, .. } = &mut engine.circuit;
        for key in (ROTATE..NEXT_COSET + 2).chain([FROBENIUS, TO_OPENING]) {
            for g in 0..keys[key].digits(BOTTOM).len() {
                let row = r.halves(keys[key].level, keys[key].special);
                cx.put_row(&mut keys[key], g, row);
            }
        }
        let each = |w: &dyn Fn(usize) -> Weights| Vec::from_iter((0..ATTEMPTS).map(w));
        let (heads, hot) = (each(&|k| exponential_weights(&roots, k)), each(&|k| one_hot_weights(&roots, k)));
        Self { engine, weights: [vec![[1; ROWS]], vec![from_fn(|r| (r == 0) as i64)], heads, hot] }
    }

    /// The pair times the element with these coefficients, over n.
    fn times(&self, a: &Ciphertext, element: &[i64], n: usize) -> Ciphertext {
        let (cx, mut out) = (&self.engine.circuit.cx, a.clone());
        let slots = cx.slots(element, &places(BOTTOM, 0));
        for (half, source) in out.c.iter_mut().zip(&a.c) {
            for (i, (limb, y)) in half.iter_mut().zip(slots.chunks(DEGREE)).enumerate() {
                cx.kernels[i].mul(limb, &source[i], y);
                cx.kernels[i].smul(limb, invm(n as u64, PRIMES[i]));
            }
        }
        out
    }

    fn run(&self, list: &List, inputs: &[Ciphertext]) -> Vec<Ciphertext> {
        let (circuit, mut v) = (&self.engine.circuit, Vec::<Ciphertext>::new());
        let element = |at: &dyn Fn(usize) -> i64| Vec::from_iter((0..DEGREE).map(at));
        for line in &list.lines {
            v.push(match *line {
                Line::Input(i) => Ciphertext { bound: None, ..inputs[i].clone() },
                Line::Dual(x, [kind, k], gain) => {
                    self.times(&v[x], &dual(&self.weights[kind][k]), 385 * gain)
                }
                Line::Turn(x, key) => {
                    // Lean's switch takes all special primes of its key.
                    let shape = &circuit.keys[KEYS[key].1];
                    assert_eq!(circuit.cx.special_for(BOTTOM, shape, 0), shape.special);
                    circuit.cx.apply(&v[x], shape)
                }
                Line::Add(x, y) => circuit.cx.add(&v[x], &v[y], false),
                Line::Sub(x, y) => circuit.cx.add(&v[x], &v[y], true),
                // The unit of the main ring has -1 on each row, and that of the small ring has 1.
                Line::Power(x, s) => self.times(&v[x], &element(&|j| -in_power(s, j % ROW)), 1),
                Line::Root(x, s) => {
                    self.times(&v[x], &element(&|j| (j % ROW == 0 && (1 << (j / PART)) % 5 == s) as i64), 1)
                }
            });
        }
        v
    }

    /// The trace over zeta_5 of m times a pair. The trace of a power of zeta_5 is 4 for the power 0, else -1.
    fn fold(&self, a: &Ciphertext, m: [i64; 4]) -> Residues {
        let trace = |i: usize, j: usize| if ((1 << i) + (1 << j)) % 5 == 0 { 4 } else { -1 };
        let weights: [i64; 4] = from_fn(|j| (0..4).map(|i| m[i] * trace(i, j)).sum());
        a.c.each_ref().map(|half| {
            let limb = |(limb, kernel): (&[u32], &crate::kernel::Kernel)| {
                let mut x = limb.to_vec();
                kernel.intt(&mut x, invm(kernel.r(), kernel.p()));
                let sum = |k: usize| (0..4).map(|j| weights[j] * i64::from(x[j * PART + k])).sum::<i64>();
                Vec::from_iter((0..PART).map(|k| sum(k).rem_euclid(kernel.p() as i64) as u32))
            };
            half.iter().zip(&self.engine.circuit.cx.kernels).flat_map(limb).collect()
        })
    }

    fn folds(&self, list: &List, inputs: &[Ciphertext]) -> Vec<Residues> {
        let v = self.run(list, inputs);
        list.folds.par_iter().map(|&(x, m)| self.fold(&v[x], m)).collect()
    }

    /// The strands of the last pair of a list.
    fn strands(&self, lists: &[List], front: usize, input: &Ciphertext) -> Vec<Residues> {
        let scaled = self.run(&lists[front], std::slice::from_ref(input)).pop().unwrap();
        self.folds(&lists[SPLIT], &[scaled])
    }

    fn residues(&self, ct: &opening::Ciphertext) -> Residues {
        [&ct.c0, &ct.c1].map(|half| self.engine.ring.residues(half, PART).to_vec())
    }
}

/// The sum of k X^e times a pair over the listed terms, by schoolbook steps on each row.
fn shifted_sum(terms: &[(i64, usize, &Residues)]) -> Residues {
    from_fn(|s| {
        let value = |j: usize| {
            let (p, row, i) = (PRIMES[j / PART], j / ROW * ROW, j % ROW);
            let term = |&(k, e, x): &(i64, usize, &Residues)| {
                let from = (i + ROW - e % ROW) % ROW;
                mulm((k * in_power(e + from, i)).rem_euclid(p as i64) as u64, x[s][row + from].into(), p)
            };
            (terms.iter().map(term).sum::<u64>() % p) as u32
        };
        (0..BOTTOM * PART).into_par_iter().map(value).collect()
    })
}

/// The terms of Lean's dot: entry i of v meets strand j = i mod 16 at X^(512 + j - i).
fn dot<'a>(v: &[i64], strands: &'a [Residues]) -> Vec<(i64, usize, &'a Residues)> {
    let term = |(i, &k): (usize, &i64)| (k, 512 + i % 16 - i, &strands[i % 16]);
    v.iter().enumerate().map(term).filter(|term| term.0 != 0).collect()
}

#[test]
fn the_last_stage_runs_the_lists_of_lean() {
    let (mut r, lists) = (Rng(31), lists());
    let mut replay = Replay::new(&mut r);
    let mut pairs = |count: usize| Vec::from_iter((0..count).map(|_| pair(&mut r)));
    let (products, heads, others) = (pairs(ATTEMPTS), pairs(ATTEMPTS), pairs(4));
    let (holder, gamma) = (&others[0], &others[1]);
    replay.engine.gamma = replay.engine.extract(&gamma.c, &replay.engine.read.gamma);
    let mut block = replay.engine.finish(Outputs {
        products: products.clone(),
        exponentials: heads.clone(),
        one_hot: holder.clone(),
        nonces: [others[2].clone(), others[3].clone()],
    });
    let found =
        |strands: &[opening::Ciphertext]| Vec::from_iter(strands.iter().map(|ct| replay.residues(ct)));

    let (of_gamma, hot) = (replay.strands(&lists, GAMMA, gamma), replay.strands(&lists, HOT, holder));
    let packed = replay.folds(&lists[HEADS], &heads).remove(0);
    assert!(of_gamma == found(&replay.engine.gamma), "the strands of Gamma");
    assert!(hot == found(&block.shared.one_hot), "the strands of the one-hot vectors");
    assert!(packed == replay.residues(&block.shared.exponentials), "the heads");

    // Each bound, less 1/Q, lies just above that of Lean's read-out: its norm, or its coefficient 0 for a head.
    let (roots, q) = (roots(), PRIMES[..BOTTOM].iter().map(|&p| p as f64).product::<f64>());
    for (k, bounds) in block.bounds().iter().enumerate() {
        let read = |ct: &Ciphertext, w: &Weights| ct.bound.as_ref().unwrap().readout(&noise::dual(w, FULL));
        let nonce = |j: usize| &others[2 + if k < 6 { k / 3 } else { j / 7 }];
        let first = [
            read(&products[k], &[1; ROWS])[0],
            read(&heads[k], &replay.weights[2][k])[1],
            read(holder, &replay.weights[3][k])[0],
        ];
        let due =
            first.into_iter().chain((0..POLYS).map(|j| read(nonce(j), &nonce_weights(&roots, k, j))[0]));
        assert!(
            due.zip(bounds).all(|(due, found)| (1.0..1.0 + 1e-6).contains(&((found * q - 1.0) / due))),
            "bounds {k}"
        );
    }

    // Lean's ctL without its constant, and its ctB.
    let c: [i64; ROW] = from_fn(|i| [1, 0, 0, -1, 0][i % 5]);
    let e: [i64; ROW / 2] = from_fn(|i| i as i64 % 25 - 12);
    let refused: u32 = entries("refused")[0][7].parse().unwrap();
    for (k, product) in products.iter().enumerate() {
        let (u, attempt) = (replay.strands(&lists, PRODUCT, product), block.take(k).unwrap());
        assert!(u == found(&attempt.product), "the strands of product {k}");
        let label = |k: usize| {
            let terms =
                [vec![(1, 512 - 32 * k, &packed)], dot(&c.map(|x| -x), &u), dot(&e.map(|x| -x), &of_gamma)];
            shifted_sum(&terms.concat())
        };
        let statistic = replay.residues(&replay.engine.statistic(&attempt, &c, &e));
        assert!(statistic == label(k) && statistic != label(k + 1), "statistic {k}");
        let fails =
            |k: usize| Vec::from_iter((0..ROW).map(|i| (i / 32 == k && refused >> (i % 32) & 1 == 1) as i64));
        let bit = replay.residues(&replay.engine.reject_bit(&attempt, &from_fn(|i| refused >> i & 1 == 1)));
        assert!(bit == shifted_sum(&dot(&fails(k), &hot)) && bit != shifted_sum(&dot(&fails(k + 1), &hot)));
    }

    // Planted changes, one at a time: a key, a sign, a power, a root, a gain, weights and a fold.
    let key = |name: &str| KEYS.iter().position(|key| key.0 == name).unwrap();
    let plants = [
        (SPLIT, Line::Turn(2, key("gol4")), Line::Turn(2, key("gol5"))),
        (SPLIT, Line::Sub(16, 17), Line::Add(16, 17)),
        (SPLIT, Line::Power(23, 511), Line::Power(23, 255)),
        (SPLIT, Line::Root(54, 4), Line::Root(54, 1)),
        (GAMMA, Line::Dual(0, [1, 0], 80), Line::Dual(0, [1, 0], 40)),
        (GAMMA, Line::Dual(0, [1, 0], 80), Line::Dual(0, [0, 0], 80)),
    ];
    for (at, line, other) in plants {
        let mut lists = lists.clone();
        *lists[at].lines.iter_mut().find(|l| **l == line).expect("the line is listed") = other;
        assert!(replay.strands(&lists, GAMMA, gamma) != of_gamma, "control: a changed line shows");
    }
    let mut changed = lists.clone();
    changed[SPLIT].folds[5].1 = lists[SPLIT].folds[4].1;
    changed[HEADS].lines.swap(0, 2);
    assert!(replay.strands(&changed, GAMMA, gamma) != of_gamma, "control: a changed fold shows");
    assert!(replay.folds(&changed[HEADS], &heads)[0] != packed, "control: two heads change places");
}
