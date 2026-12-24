//! The proof of a score: the check on dealt tags, plays against each constraint, and whole proofs on samples.
#[allow(dead_code)]
#[path = "cases/world.rs"]
mod world;
use glaze::draw::Draw;
use glaze::tables::{HIGH, LOW};
use glaze_joined::wire::digest;
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::field::K;
use glaze_lasting_samples::inner::{Label, Part, Use, Vectors, inner};
use glaze_lasting_samples::params::{DITHER, ERROR, Form};
use glaze_lasting_samples::relation::values::{self, NORM, ROWS, TESTED, Witness, at, range, residue};
use glaze_lasting_samples::relation::weigh::{Maps, Weights, rule};
use glaze_lasting_samples::relation::{self, Fail, Numbers, Places, Proof, Statement, lab, signed};
use glaze_lasting_samples::samples;
use glaze_lasting_samples::short::SIZES;
use glaze_lasting_samples::store::Store;
use glaze_lasting_samples::wide::{Modulus, reduce};
use moulin_core::field::{Fp, P};
use moulin_mpc::ring::I192;
use num_bigint::BigInt;
use world::{World, world};

const SIGMA: i64 = signed::TEST.sigma;

fn fp(d: &mut Draw) -> Fp {
    Fp::reduce(d.below(P))
}

fn element(d: &mut Draw) -> K {
    K(std::array::from_fn(|_| fp(d)))
}

fn normal(d: &mut Draw, width: f64) -> i64 {
    (glaze::normal::standard(d) as f64 / 2f64.powi(80) * width).round() as i64
}

/// A play on dealt tags: the statement, the values, the columns that the test leaves out, and whether each row of G is
/// drawn until it is short on the vector.
struct Play {
    st: Statement,
    w: Vec<Fp>,
    untested: Vec<usize>,
    granted: bool,
}

impl Play {
    fn new(x: &World) -> Play {
        let mut w = x.witness().0.values.to_vec();
        w[at::SIGN] = Fp::ONE;
        Play { st: x.statement(), w, untested: Vec::new(), granted: false }
    }

    fn limbs(&self) -> usize {
        self.w.len() - at::LIMBS
    }

    /// The numbers of the constraints on the limbs of a range.
    fn on(&self, r: usize) -> Vec<usize> {
        let r = &values::ranges(&self.st.numbers)[r];
        (r.first - at::LIMBS..r.first - at::LIMBS + r.weights.len()).collect()
    }

    fn spell(&mut self, r: usize, value: i64) -> bool {
        values::spell(value, &values::ranges(&self.st.numbers)[r], &mut self.w) == 0
    }

    fn value(&self, r: usize) -> Fp {
        let r = &values::ranges(&self.st.numbers)[r];
        (0..r.weights.len())
            .fold(residue(r.least), |sum, i| sum + residue(r.weights[i]) * self.w[r.first + i])
    }

    /// G and z, with y of half the width.
    fn test(&mut self, d: &mut Draw) -> (Vec<i16>, Vec<i64>) {
        let x = Vec::from_iter(self.w[..at::BITS].iter().chain(&self.w[at::ROOTS..at::TOP]).copied());
        let (mut g, mut z) = (Vec::new(), Vec::new());
        for j in 0..ROWS {
            let (row, v) = loop {
                let mut row = Vec::from_iter((0..TESTED).map(|_| normal(d, 32.0) as i16));
                self.untested.iter().for_each(|&i| row[i] = 0);
                let v = row.iter().zip(&x).fold(Fp::ZERO, |sum, (g, x)| sum + residue(*g as i64) * *x);
                if !self.granted || v.centred().abs() <= SIGMA / 2 {
                    break (row, v);
                }
            };
            self.w[at::Y + j] = residue(normal(d, SIGMA as f64 / 2.0));
            z.push((self.w[at::Y + j] + self.w[at::SIGN] * v).centred());
            g.extend(row);
        }
        (g, z)
    }

    /// Whether z is short, and whether the check passes with these constraints dropped.
    fn passes(&mut self, dropped: &[usize]) -> (bool, bool) {
        let mut d = Draw::new("glaze-samples/test", &[&self.st.binding]);
        let ((g, z), n, split) = (self.test(&mut d), self.w.len(), lab::parts(&self.st));
        let mut many = |count| Vec::from_iter((0..count).map(|_| element(&mut d)));
        let (mut chi, tags, m) = (many(self.limbs() + rule::END), many(n), many(7));
        dropped.iter().for_each(|&i| chi[i] = K::ZERO);
        let (weights, w) =
            (Weights::new(&self.st, chi, &g, &z), Vec::from_iter(self.w.iter().map(|&x| K::of(x))));
        let images = Maps::new(&self.st, &split, &w, 1);
        let u =
            weights.prove(&self.st, &split, &w, &images, &tags, &[[m[0], m[1], m[2]], [m[3], m[4], m[5]]]);
        let keys = Vec::from_iter(tags.iter().zip(&w).map(|(&t, &x)| t + m[6] * x));
        let masks = std::array::from_fn(|s| m[s] + m[6] * m[3 + s]);
        let short = z.iter().all(|x| x.abs() < 1 << 24) && signed::bounded(&z);
        (short, weights.solve(&self.st, &split, &keys, m[6], &masks, &u[1..]) == u[0])
    }

    /// The play is refused, and passes once these rules are dropped.
    fn needs(&mut self, limbs: &[usize], rules: &[usize]) {
        let dropped = Vec::from_iter(limbs.iter().copied().chain(rules.iter().map(|r| r + self.limbs())));
        assert_eq!(
            (self.passes(&[]), self.passes(&dropped)),
            ((true, false), (true, true)),
            "{limbs:?} {rules:?}"
        );
    }

    /// The squared length of kappa c and the two cuts on the values, modulo P.
    fn cuts(&self) -> (Fp, Fp, Fp) {
        let (split, c) = (lab::parts(&self.st), &self.st.c);
        let whole = |t: usize| match t {
            128 => Fp::ZERO,
            0..128 => self.w[at::KAPPA + t],
            _ => -self.w[at::KAPPA + 256 - t],
        };
        let turn = |t: usize| {
            let term = |j: usize| residue(if j <= t { c[j] } else { -c[j] }) * whole((t + 256 - j) % 256);
            (0..256).fold(Fp::ZERO, |sum, j| sum + term(j))
        };
        let mut k = Vec::from_iter((0..256).map(turn));
        let length = Fp::dot(&k, &k);
        k.push(self.value(range::X1) + self.value(range::OTHER) + self.w[at::BETA]);
        let row = |m: &[i16], t: usize| {
            (0..257).fold(Fp::ZERO, |s, i| s + residue(m[257 * t + i] as i64) * self.w[i])
        };
        let cut = |m: &[i16]| (0..257).fold(Fp::ZERO, |sum, t| sum + k[t] * row(m, t));
        (length, cut(&split[0]), cut(&split[1]))
    }

    /// The pad, where room is b^2 less the squared length of kappa c.
    fn pad(&mut self, root: i64, room: i64) {
        let x = room - root * root;
        self.w[at::BETA] = residue(x & 1);
        self.spell(range::X1, x >> 1);
        self.spell(range::OTHER, root - (x >> 1) - (x & 1));
    }

    /// Spells both cuts from the centred sums, with n_1 moved, and fits the score to them.
    fn recut(&mut self, moved: i64) {
        let (_, first, second) = self.cuts();
        let (first, second) = (first.centred(), second.centred());
        let (na, n1) = ((first + (1 << 15)) >> 16, ((16 * first + second + (1 << 19)) >> 20) + moved);
        self.spell(range::NA, na);
        self.spell(range::EA, first - (na << 16));
        self.spell(range::NB, n1 - na);
        self.spell(range::N0, 16 * first + second - (n1 << 20));
        self.rescore(0);
    }

    /// The score that the values prove at this slack.
    fn rescore(&mut self, slack: i64) {
        let (n, r) = (self.st.numbers, self.w[at::RADIUS]);
        let n1 = self.value(range::NA) + self.value(range::NB);
        let o = self.w[at::E] + residue(n.constant + slack) - r * (residue(n.m0) * n1 + residue(n.m1) * r);
        self.st.score = glaze_proof::Fp::new(o.value());
        self.spell(range::SLACK, slack);
    }
}

#[test]
fn limbs_reach_each_value_of_a_range_and_no_other() {
    for top in (8..300).chain([1 << 29, 1_340_000_001, (1 << 31) - 2, 1 << 31, (1 << 33) - 2]) {
        let (weights, free) = values::with_free_bit(top);
        let r = values::Range { first: 0, weights, least: 0, free };
        let near = (-2..40).chain(top / 2 - 40..top / 2 + 40).chain(top - 40..top + 3);
        for v in near {
            let mut w = vec![Fp::ZERO; r.weights.len()];
            assert_eq!(values::spell(v, &r, &mut w) == 0, 0 <= v && v <= top, "{top} {v}");
            let sum: i64 = w.iter().zip(&r.weights).map(|(x, k)| x.centred() * k).sum();
            assert!(sum == v || sum + free == v);
        }
        assert_eq!(3 * r.weights.iter().sum::<i64>() + free, top);
    }
    let all = values::ranges(&world(0).numbers);
    let tops =
        Vec::from_iter(all.iter().map(|r| (r.least, r.least + 3 * r.weights.iter().sum::<i64>() + r.free)));
    let (h, s) = ((-(1 << 15), (1 << 15) - 1), world(0).numbers.slack);
    let plain = [(0, 63), (0, 31), (0, 16_383), (0, 255), (0, 65_535), (0, 65_535), (-1_200_000, 1_200_000)];
    assert_eq!(tops, [&plain[..], &[h, h, (-(1 << 19), (1 << 19) - 1), (-s, s)]].concat());
}

#[test]
fn the_numbers_of_each_row_are_taken_at_the_printed_bytes() {
    use glaze_joined::rows;
    for row in rows::ROWS.into_iter().chain(rows::GROUPED) {
        let (n, tau) = (rows::follows(&row).numbers, row.core.format.tau() as i64);
        let numbers = Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, tau };
        let due = if 2 * n.slack < 1 << 31 { (556, 4_318) } else { (557, 4_325) };
        assert!(relation::takes(&numbers) && n.n1 + (1 << 15) <= 1_200_000);
        assert_eq!((values::count(&numbers), relation::listed_bytes(&numbers)), due);
    }
    let n = world(0).numbers;
    let past = [
        Numbers { m0: 0, ..n },
        Numbers { m0: 128, ..n },
        Numbers { m1: -1, ..n },
        Numbers { m1: 2_048, ..n },
        Numbers { b: 0, ..n },
        Numbers { b: 45_201, ..n },
        Numbers { tau: 39, ..n },
        Numbers { constant: 1 << 40, ..n },
        Numbers { constant: -(1 << 40), ..n },
        Numbers { slack: (1 << 28) - 1, ..n },
        Numbers { slack: 1 << 32, ..n },
    ];
    assert!(
        past.iter().all(|x| !relation::takes(x))
            && relation::takes(&Numbers { b: 45_200, slack: 1 << 28, ..n })
    );
}

#[test]
fn honest_witnesses_pass_in_low_and_top_shells_and_at_both_ends_of_the_slack() {
    for n in 0..12 {
        let x = world(n);
        let (w, fits) = x.witness();
        assert!(x.gap.abs() < x.numbers.slack / 2);
        let length: i64 = w.x.iter().map(|&v| v as i64 * v as i64).sum();
        assert!(fits && length <= 7_651 * 7_651 && (w.values[at::TOP] == Fp::ONE) == (n % 3 == 1));
        let mut p = Play::new(&x);
        p.w[at::SIGN] = residue(1 - 2 * (n as i64 & 1));
        assert_eq!(p.passes(&[]), (true, true));
        for end in [-1, 1] {
            p.rescore(end * x.numbers.slack);
            assert_eq!(p.passes(&[]), (true, true));
        }
        let split = lab::parts(&p.st);
        assert!(
            (0..257 * 257).all(|i| 16 * split[0][i] + split[1][i] == x.rotation[i] && split[1][i].abs() < 16)
        );
        assert!(split[1].iter().map(|&v| v as i64).sum::<i64>().abs() < 9_000);
    }
}

#[test]
fn each_limb_and_bit_needs_its_own_constraint() {
    let x = world(0);
    let ranges = values::ranges(&x.numbers);
    // A limb moves out of its range, and the lowest limb or the next one takes the change back.
    for r in &ranges {
        for i in 0..r.weights.len() {
            let (mut p, other) = (Play::new(&x), if i == 0 { 1 } else { 0 });
            let moved = residue(5) - p.w[r.first + i];
            p.w[r.first + i] = residue(5);
            p.w[r.first + other] =
                p.w[r.first + other] - moved * residue(r.weights[i]) * residue(r.weights[other]).inv();
            let both = [r.first + i - at::LIMBS, r.first + other - at::LIMBS];
            assert_eq!((p.passes(&both[1..]).1, p.passes(&both).1), (false, true), "{} {i}", r.first);
        }
    }
    // A bit of 2 in j', which a low shell does not read.
    for i in 5..10 {
        let mut p = Play::new(&x);
        p.w[at::BITS + i] = residue(2);
        (1..3).for_each(|j| p.w[at::JOINS + j] = p.w[at::BITS + 3 + 2 * j] * p.w[at::BITS + 4 + 2 * j]);
        p.needs(&[], &[rule::BITS + i]);
    }
    for i in 0..5 {
        let mut p = Play::new(&x);
        p.w[at::BITS + i] = residue(2);
        p.w[at::JOINS] = p.w[at::BITS] * p.w[at::BITS + 1];
        let read = Vec::from_iter([rule::TOP, rule::LOW, rule::HIGH, rule::BITS + i].map(|r| r + p.limbs()));
        assert_eq!((p.passes(&read[..3]).1, p.passes(&read).1), (false, true));
    }
}

#[test]
fn each_equation_refuses_alone() {
    for n in [0, 1] {
        let x = world(n);
        let s = (0..63).find(|&s| LOW[s] as i64 <= x.radius && x.radius <= HIGH[s] as i64).expect("a shell");
        let play = |change: &dyn Fn(&mut Play), limbs: Option<usize>, rules: &[usize]| {
            let mut p = Play::new(&x);
            change(&mut p);
            let limbs = limbs.map_or(Vec::new(), |r| p.on(r));
            p.needs(&limbs, rules);
        };
        let (room, root) = (x.numbers.b.pow(2) - x.k[..256].iter().map(|v| v * v).sum::<i64>(), x.k[256]);
        play(&|p| p.w[at::SIGN] = Fp::ZERO, None, &[rule::SIGN]);
        for j in 0..4 {
            play(&|p| p.w[at::MU + j] = p.w[at::MU + j] + Fp::ONE, None, &[rule::LINK + j]);
        }
        play(&|p| p.w[at::E] = p.w[at::E] + Fp::ONE, None, &[24, 25, 26, 27, rule::SCORE]);
        play(&|p| p.st.score += glaze_proof::Fp::ONE, None, &[rule::SCORE]);
        play(&|p| p.rescore(x.numbers.slack + 1), Some(range::SLACK), &[]);
        play(&|p| p.rescore(-x.numbers.slack - 1), Some(range::SLACK), &[]);
        play(&|p| p.rescore(1 << 40), Some(range::SLACK), &[]);
        play(&|p| p.recut(-1), Some(range::N0), &[]);
        let wide = |p: &mut Play| {
            let (na, ea, nb) = (p.value(range::NA), p.value(range::EA), p.value(range::NB));
            p.spell(range::NA, na.centred() - (1 << 16));
            p.spell(range::NB, nb.centred() + (1 << 16));
            p.spell(range::EA, ea.centred() + (1 << 32));
        };
        let mut p = Play::new(&x);
        wide(&mut p);
        let (nb, ea) = (p.on(range::NB), p.on(range::EA));
        assert_eq!([p.passes(&nb).1, p.passes(&ea).1, p.passes(&[nb, ea].concat()).1], [false, false, true]);
        for (r, cut) in [(range::NA, rule::FIRST), (range::NB, rule::SECOND)] {
            let moved = |p: &mut Play| {
                p.spell(r, p.value(r).centred() + 1);
                p.rescore(0);
            };
            play(&moved, None, &[cut]);
        }
        play(&|p| assert!(p.spell(range::EA, 7)), None, &[rule::FIRST, rule::SECOND]);
        let other = |p: &mut Play, root| {
            p.pad(root, room);
            p.recut(0);
        };
        play(&|p| other(p, root - 1), Some(range::OTHER), &[]);
        play(&|p| other(p, root + 1), Some(range::X1), &[]);
        let parts = |p: &mut Play, beta: i64, other: i64| {
            p.w[at::BETA] = p.w[at::BETA] + residue(beta);
            p.spell(range::X1, p.value(range::X1).centred() - 1);
            p.spell(range::OTHER, p.value(range::OTHER).centred() + other);
        };
        play(&|p| parts(p, 2, -1), None, &[rule::BETA]);
        play(&|p| parts(p, 0, 1), None, &[rule::PAD]);
        play(&|p| p.st.numbers.b -= 1, None, &[rule::PAD, rule::KAPPA]);
        play(&|p| p.w[at::ROOTS + 1] = p.w[at::ROOTS + 1] + Fp::ONE, None, &[rule::NORM]);
        play(&|p| p.w[at::ROOTS + 4] = p.w[at::ROOTS + 4] + residue(9), None, &[rule::KAPPA]);
        let radius = |p: &mut Play, r: i64| {
            p.w[at::RADIUS] = residue(r);
            p.w[at::ROOTS + 5] = Fp::ZERO;
            p.rescore(0);
        };
        let named = |p: &Play| (x.radius - p.value(range::LOW).centred(), HIGH[s].max(HIGH[s + 1]) as i64);
        let past = |p: &mut Play| {
            let (low, far) = named(p);
            radius(p, far + 50);
            p.spell(range::LOW, far + 50 - low);
        };
        play(&past, None, &[rule::HIGH]);
        let under = |p: &mut Play| {
            let g = p.w[at::ROOTS + 5];
            let (low, high) = (named(p).0, x.radius + (g * g + p.value(range::HIGH)).centred());
            radius(p, low - 1);
            let root = (high - low + 1).isqrt();
            p.w[at::ROOTS + 5] = residue(root);
            p.spell(range::HIGH, high - low + 1 - root * root);
        };
        play(&under, None, &[rule::LOW]);
        play(&|p| p.w[at::TOP] = Fp::ONE - p.w[at::TOP], None, &[rule::TOP, rule::LOW, rule::HIGH]);
        if n == 0 {
            play(&|p| p.w[at::JOINS + 1] = p.w[at::JOINS + 1] + Fp::ONE, None, &[rule::JOINS + 1]);
            play(&|p| p.w[at::JOINS + 2] = p.w[at::JOINS + 2] + Fp::ONE, None, &[rule::JOINS + 2]);
        }
        let joined = [rule::JOINS, rule::TOP, rule::LOW, rule::HIGH];
        play(&|p| p.w[at::JOINS] = p.w[at::JOINS] + Fp::ONE, None, &joined);
        let mut p = Play::new(&x);
        p.w[at::JOINS] = p.w[at::JOINS] + Fp::ONE;
        assert!(!p.passes(&joined[1..].iter().map(|r| r + p.limbs()).collect::<Vec<_>>()).1);
        let mut p = Play::new(&x);
        p.w[at::TOP] = Fp::ONE - p.w[at::TOP];
        assert!(!p.passes(&[rule::LOW + p.limbs(), rule::HIGH + p.limbs()]).1);
    }
}

#[test]
fn the_tables_give_the_ends_of_each_shell() {
    let x = world(0);
    for j in 0..64 {
        let mut p = Play::new(&x);
        let (first, second) =
            if j < 32 { (j, 3 * j % 32) } else { ((63 - x.shifts[0] as usize) % 32, j - 32) };
        let s = (first + x.shifts[0] as usize) % 32;
        let named = if s < 31 { s } else { 31 + (second + x.shifts[1] as usize) % 32 };
        (0..10).for_each(|i| p.w[at::BITS + i] = residue(([first, second][i / 5] >> (i % 5) & 1) as i64));
        (0..3).for_each(|i| p.w[at::JOINS + i] = p.w[at::BITS + [0, 5, 7][i]] * p.w[at::BITS + [1, 6, 8][i]]);
        (p.w[at::TOP], p.w[at::RADIUS], p.w[at::ROOTS + 5]) =
            (residue((s == 31) as i64), residue(HIGH[named] as i64), Fp::ZERO);
        assert!(p.spell(range::LOW, (HIGH[named] - LOW[named]) as i64) && p.spell(range::HIGH, 0));
        p.rescore(0);
        assert_eq!(p.passes(&[]), (true, true), "{j}");
    }
}

/// A direction of length 4,200, with true cuts.
fn long(x: &World) -> (Play, i64) {
    let mut p = Play::new(x);
    (0..257).for_each(|i| p.w[i] = residue(x.pre.a[i] as i64 * 4_200 / 4_096));
    p.recut(0);
    let gap = NORM * NORM - p.w[..257].iter().map(|v| v.centred().pow(2)).sum::<i64>();
    (p.w[at::ROOTS], p.w[at::ROOTS + 1]) = (Fp::ZERO, Fp::ZERO);
    (p, gap)
}

#[test]
fn the_test_reads_direction_kappa_and_roots() {
    let x = world(2);
    let (mut p, gap) = long(&x);
    assert!(gap < 0 && p.spell(range::GAP, 0));
    p.needs(&[], &[rule::NORM]);
    p.spell(range::GAP, gap);
    p.needs(&p.on(range::GAP), &[]);
    // A negative gap is a square modulo P for some rest. Its root is long, and only the test sees it.
    let (rest, root) = (0..64).find_map(|e| Some((e, residue(gap - e).root()?))).expect("a root");
    p.w[at::ROOTS] = root;
    p.spell(range::GAP, rest);
    assert_eq!(p.passes(&[]), (false, true));
    p.untested = vec![385];
    assert_eq!(p.passes(&[]), (true, true));
    // The same for a radius past its shell. Then one long entry at each end of the direction and of kappa.
    let mut p = Play::new(&x);
    let g = p.w[at::ROOTS + 5];
    let (low, high) =
        (x.radius - p.value(range::LOW).centred(), x.radius + (g * g + p.value(range::HIGH)).centred());
    (p.w[at::RADIUS], p.w[at::ROOTS + 5]) = (residue(high + 1), residue(-1).root().expect("a root of -1"));
    assert!(p.spell(range::HIGH, 0) && p.spell(range::LOW, high + 1 - low));
    p.rescore(0);
    assert_eq!(p.passes(&[]), (false, true));
    p.untested = vec![390];
    assert_eq!(p.passes(&[]), (true, true));
    for column in [0, 256, 257, 384] {
        let mut p = Play::new(&x);
        p.w[column] = residue(1 << 30);
        let read = Vec::from_iter((rule::NORM..rule::SCORE).map(|r| r + p.limbs()));
        assert_eq!(p.passes(&read), (false, true));
        p.untested = vec![column];
        assert_eq!(p.passes(&read), (true, true));
    }
}

#[test]
fn each_row_of_the_test_is_an_equation() {
    let x = world(3);
    let (mut p, mut d) = (Play::new(&x), Draw::new("glaze-samples/test", &[b"rows"]));
    let ((g, z), split, n) = (p.test(&mut d), lab::parts(&p.st), p.w.len());
    let w = Vec::from_iter(p.w.iter().map(|&v| K::of(v)));
    for j in 0..ROWS {
        // With zero tags and masks the digit 1 reads the weighted sum of the constraints on the values.
        let (mut chi, mut moved) = (vec![K::ZERO; p.limbs() + rule::END], z.clone());
        chi[p.limbs() + rule::TEST + j] = K::of(Fp::ONE);
        moved[j] += 5;
        let sum = Weights::new(&p.st, chi, &g, &moved).solve(
            &p.st,
            &split,
            &w,
            K::of(Fp::ONE),
            &[K::ZERO; 3],
            &[K::ZERO; 3],
        );
        assert!(sum == K::of(residue(-5)) && n == w.len());
    }
}

#[test]
fn fractions_keep_their_true_score_and_move_no_cut() {
    // Ninths a / 9 with kappa whole: a small search makes the norm and both cuts whole numbers.
    let (x, mut d) = (world(0), Draw::new("glaze-samples/test", &[b"ninths"]));
    let (mut p, split) = (Play::new(&x), lab::parts(&x.statement()));
    let column = |m: &[i16], i: usize| (0..257).map(|t| x.k[t] * m[257 * t + i] as i64).sum::<i64>();
    let columns = [0, 1].map(|h| Vec::from_iter((0..257).map(|i| column(&split[h], i))));
    let form = |h: usize, a: &[i64]| a.iter().zip(&columns[h]).map(|(a, c)| a * c).sum::<i64>();
    let find = |d: &mut Draw, class: [i64; 2]| loop {
        let a = Vec::from_iter(x.pre.a.iter().map(|&v| 9 * v as i64 * 99 / 100 + d.below(9) as i64));
        let left = 81 * NORM * NORM - a.iter().map(|v| v * v).sum::<i64>();
        let g = left.isqrt();
        let fit = (0..40).map(|e| g - e).find_map(|g1| {
            let g2 = (left - g1 * g1).isqrt();
            let ok = |g2: &i64| (left - g1 * g1 - g2 * g2) % 81 == 0 && left - g1 * g1 - g2 * g2 < 64 * 81;
            Some((g1, (g2 - 8..g2 + 1).find(ok)?))
        });
        let classes = [form(0, &a).rem_euclid(9), form(1, &a).rem_euclid(9)];
        if let (Some((g1, g2)), true) = (fit, classes == class) {
            return (a, g1, g2, (left - g1 * g1 - g2 * g2) / 81);
        }
    };
    let put = |p: &mut Play, (a, g1, g2, rest): (Vec<i64>, i64, i64, i64)| {
        let ninth = residue(9).inv();
        (0..257).for_each(|i| p.w[i] = residue(a[i]) * ninth);
        (p.w[at::ROOTS], p.w[at::ROOTS + 1], p.granted) = (residue(g1) * ninth, residue(g2) * ninth, true);
        p.spell(range::GAP, rest);
        p.recut(0);
        a
    };
    let a = put(&mut p, find(&mut d, [0, 0]));
    let n1 = (p.value(range::NA) + p.value(range::NB)).centred();
    assert!(
        p.passes(&[]) == (true, true) && (9 * (n1 << 20) - 16 * form(0, &a) - form(1, &a)).abs() <= 9 << 19
    );
    // In another class a cut moves by a multiple of P / 9, which the ranges of its parts refuse.
    let class = (P as i64).rem_euclid(9);
    put(&mut p, find(&mut d, [class, 0]));
    p.needs(&[p.on(range::NA), p.on(range::NB), p.on(range::N0)].concat(), &[]);
    put(&mut p, find(&mut d, [0, class]));
    p.needs(&p.on(range::NB), &[]);
}

#[test]
fn the_chance_to_keep_is_that_of_the_rule() {
    let mut d = Draw::new("glaze-samples/test", &[b"keep"]);
    for case in 0..400 {
        let (wide, s) = ([0.0, 0.03, 0.07, 0.2, 1.0][case % 5], SIGMA as f64);
        let v = Vec::from_iter((0..ROWS).map(|_| normal(&mut d, wide * s)));
        let z = Vec::from_iter(
            v.iter().map(|x| normal(&mut d, s * (case % 3) as f64 / 2.0) + x * (case as i64 % 2)),
        );
        let dot = |a: &[i64], b: &[i64]| a.iter().zip(b).map(|(x, y)| (x * y) as f64).sum::<f64>() / s / s;
        let due = ((dot(&v, &v) / 2.0).exp() / dot(&z, &v).cosh() / 2.0).min(1.0);
        let (e, inverse) = signed::chances(&z, &v);
        let got = (-(e as f64) / 2f64.powi(100)).exp2() * (2f64.powi(120) / inverse as f64).min(1.0);
        assert!((got / due - 1.0).abs() < 1e-9, "{case} {got} {due}");
    }
    let (at_bound, zero) = (vec![signed::TEST.bound.isqrt() / 8; ROWS], vec![0; ROWS]);
    let kept = |d: &mut Draw, z: &[i64], v: &[i64]| (0..400).filter(|_| signed::keep(d, z, v)).count();
    assert!((160..240).contains(&kept(&mut d, &at_bound, &zero)));
    let mut one = zero.clone();
    for (entry, some) in
        [(4 * SIGMA, true), (4 * SIGMA + 1, false), (-4 * SIGMA, true), (-4 * SIGMA - 1, false)]
    {
        one[7] = entry;
        assert_eq!(kept(&mut d, &one, &zero) > 0, some);
    }
    let edge = (signed::TEST.bound / ROWS as i64).isqrt();
    assert!(signed::bounded(&[edge; ROWS]) && !signed::bounded(&[edge + 1; ROWS]));
    assert!(kept(&mut d, &[edge; ROWS], &zero) > 0 && kept(&mut d, &[edge + 1; ROWS], &zero) == 0);
    let far = vec![SIGMA; ROWS];
    assert_eq!((kept(&mut d, &far, &far), kept(&mut d, &zero, &far)), (0, 400));
    let bound = (121 * 59 * SIGMA as i128 * SIGMA as i128 / 100) as i64;
    assert_eq!((SIGMA, signed::TEST.bound), (14 * 32 * 7_651, bound));
}

/// 2^200 exp(x / 2^200), by halving and a series.
fn exp(x: &BigInt) -> BigInt {
    let (one, part): (BigInt, BigInt) = (BigInt::from(1) << 200u32, x >> 12u32);
    let series = (1..40u32).rev().fold(one.clone(), |acc, k| &one + ((&part * acc) >> 200u32) / k);
    (0..12).fold(series, |y, _| (&y * &y) >> 200u32)
}

#[test]
fn the_chance_to_keep_is_rounded_up_by_less_than_its_bound() {
    let (mut d, one) = (Draw::new("glaze-samples/test", &[b"up"]), BigInt::from(1) << 200u32);
    let ln2 = (1..220u32).fold(BigInt::from(0), |sum, k| sum + (&one >> k) / k);
    let capped = |x: BigInt| if x > one { one.clone() } else { x };
    for case in 0..300 {
        let v = Vec::from_iter(
            (0..ROWS).map(|_| normal(&mut d, [0.0, 0.02, 0.07, 0.14][case % 4] * SIGMA as f64)),
        );
        let z = Vec::from_iter((0..ROWS).map(|_| normal(&mut d, (case % 3) as f64 * SIGMA as f64 / 2.0)));
        let dot = |a: &[i64], b: &[i64]| {
            (&one * a.iter().zip(b).map(|(x, y)| x * y).sum::<i64>()) / (SIGMA * SIGMA)
        };
        let (a, b): (BigInt, BigInt) = (dot(&v, &v), dot(&z, &v));
        let due = capped((exp(&(a / 2u32)) << 200u32) / (exp(&b) + exp(&-b)));
        let (e, inverse) = signed::chances(&z, &v);
        // The first coin is exact on the whole part, and reads a power within 2^-109 on the rest.
        let first = exp(&-((BigInt::from(e) * &ln2) >> 100u32));
        let got = (first * capped((&one << 120u32) / inverse)) >> 200u32;
        assert!((&got - (&got >> 107u32) >= due || got == one) && got <= &due + (&due >> 94u32), "{case}");
    }
}

#[test]
fn both_matrices_agree_and_trials_number_2_3() {
    let stream = || mldsa::keccak::Xof::labelled(b"glaze-samples/test").finish();
    let mut hidden = vec![0; ROWS * TESTED];
    signed::hidden_matrix(&mut stream(), &mut hidden);
    let square = hidden.iter().map(|&x| x as f64 * x as f64).sum::<f64>() / hidden.len() as f64;
    assert!(hidden == signed::matrix(&mut stream()) && (square / 1024.0 - 1.0).abs() < 0.04);
    assert!(hidden.iter().map(|&x| x as i64).sum::<i64>().abs() < 25_000);
    // A word past the table takes the next word after its row.
    let seeded = |n: u32| mldsa::keccak::Xof::labelled(b"glaze-samples/test").with(&n.to_le_bytes()).finish();
    let words = |n: u32| {
        let mut bytes = vec![0; 4 * (TESTED + 1)];
        seeded(n).squeeze(&mut bytes);
        Vec::from_iter(bytes.chunks(4).map(|b| u32::from_le_bytes(b.try_into().expect("a word"))))
    };
    let past = |w: &[u32]| w[..TESTED].iter().position(|x| x >> 1 >= SIZES[190]);
    let (n, place) = (0..).find_map(|n| Some((n, past(&words(n))?))).expect("a word");
    let size = SIZES.iter().filter(|&&s| words(n)[TESTED] >> 1 >= s).count();
    signed::hidden_matrix(&mut seeded(n), &mut hidden);
    assert!(hidden[place].unsigned_abs() as usize == size && hidden == signed::matrix(&mut seeded(n)));
    let mut w = world(1).witness().0;
    let (mut all, mut signs) = (0, 0);
    for n in 0..200u32 {
        all += lab::count_trials(&mut w, &n.to_le_bytes()).expect("a trial");
        signs += (w.values[at::SIGN] == Fp::ONE) as usize;
    }
    assert!((400..530).contains(&all) && (70..130).contains(&signs), "{all} {signs}");
}

#[test]
fn trials_end_on_a_vector_that_is_too_long() {
    let mut w = world(1).witness().0;
    w.x.iter_mut().for_each(|x| *x *= 30);
    assert_eq!(lab::count_trials(&mut w, b"long"), Err(Fail::Tries));
}

/// The verifiers, each with the place of its tags.
const TO: [[usize; 2]; 2] = [[2, 0], [3, 1]];

/// Four stores of a small form, with digits of the full length. Party 1 proves.
struct Desk {
    stores: Vec<Store>,
    x: World,
}

impl Desk {
    fn new(n: u64) -> Desk {
        let members = glaze_lasting_samples::deal::members(3, 4, &[1; 32]);
        Desk {
            stores: glaze_lasting_samples::deal::stores(Form::small(1, 1, [6, 5]), &members, &[2; 32]).0,
            x: world(n),
        }
    }

    fn places(&mut self) -> Places {
        Places { setup: *self.stores[0].sid(), run: [5; 64], prover: 1, block: 2, rank: 1 }
    }

    fn with<T>(
        &mut self,
        call: impl Fn(&World, &Places, &[i32], &[glaze_lasting_samples::samples::Toward]) -> T,
    ) -> T {
        let (places, own) = (self.places(), self.stores[1].own().to_vec());
        let copy = |s: &mut Store, h| glaze_lasting_samples::samples::Toward {
            long: moulin_core::secret::Secret::new(s.parts(h).0.long.to_vec()),
            joined: moulin_core::secret::Secret::new(Vec::new()),
        };
        let toward = [copy(&mut self.stores[1], 2), copy(&mut self.stores[1], 3)];
        call(&self.x, &places, &own, &toward)
    }

    fn prove(&mut self, path: &[u8], seed: u8) -> Result<Proof, Fail> {
        self.with(|x, places, own, to| {
            relation::prove(
                &x.statement(),
                places,
                own,
                &x.block(),
                &x.pre,
                x.radius,
                path,
                &[seed; 32],
                &TO,
                to,
            )
        })
    }

    fn cheat(&mut self, w: impl Fn(&mut Witness), how: [i64; 2]) -> Proof {
        self.with(|x, places, own, to| {
            let mut values = x.witness().0;
            w(&mut values);
            lab::prove_on(&x.statement(), places, own, &x.block(), values, how, &TO, to)
        })
    }

    /// None if the proof is not read, and else whether the digit test passes at verifier h with this slice.
    fn verdict(
        &mut self,
        st: Statement,
        places: Places,
        path: usize,
        parts: [&[u8]; 2],
        h: usize,
        slice: usize,
    ) -> Option<bool> {
        let read = relation::read(st, places, path, parts[0], parts[1])?;
        Some(relation::test(&read, h, slice, self.stores[h].parts(1).1) == 0)
    }

    fn passes(&mut self, proof: &Proof, path: usize) -> [Option<bool>; 2] {
        [0, 1].map(|i| {
            let (st, places) = (self.x.statement(), self.places());
            self.verdict(st, places, path, [&proof.listed, &proof.handed[i]], 2 + i, i)
        })
    }
}

#[test]
fn whole_proofs_pass_and_open_their_leaf() {
    let mut handed = 0;
    for n in 0..4 {
        let mut desk = Desk::new(n);
        let proof = desk.prove(&[9; 96], 1).expect("a proof");
        assert_eq!(desk.passes(&proof, 96), [Some(true); 2]);
        let (st, places) = (desk.x.statement(), desk.places());
        let leaves = desk.with(|x, places, own, _| {
            let pre = |j| relation::Pre { a: x.pre.a, j, e: x.pre.e, mu: x.pre.mu };
            relation::leaves(
                places,
                own,
                &x.block(),
                x.attempt - 1,
                &[pre(x.pre.j), pre(x.pre.j), pre([0, 0])],
            )
        });
        let read = relation::read(st, places, 96, &proof.listed, &proof.handed[0]).expect("a proof");
        assert!(read.leaf == leaves[1] && leaves[0] != leaves[1] && read.context == proof.context);
        assert!(
            proof.listed.len() == 96 + relation::listed_bytes(&desk.x.numbers) && read.leaf[48..] == [0; 16]
        );
        handed += proof.handed[0].len() + proof.handed[1].len();
        // Other bytes of the call leave the leaf as it is, and move the samples of y and of the masks.
        let again = desk.prove(&[9; 96], 2).expect("a proof");
        let end = 96 + 32 + 2_950;
        assert!(
            again.listed[..end] == proof.listed[..end]
                && again.listed[end..end + 8] != proof.listed[end..end + 8]
        );
        assert!(
            proof.handed[0][..148] != proof.handed[1][..148] && again.handed[0][..8] != proof.handed[0][..8]
        );
    }
    assert!((395..412).contains(&(handed / 8)), "{handed}");
}

#[test]
fn salts_masks_noises_and_dithers_are_the_draws_of_the_specification() {
    let (mut desk, mut most) = (Desk::new(1), 0);
    let (places, own, n) = (desk.places(), desk.stores[1].own().to_vec(), values::count(&desk.x.numbers));
    let label = Label { setup: places.setup, prover: 1, run: places.run, using: Use::Block(2) };
    let vectors = Vectors::new(&label, 1, 0, 597);
    for seed in 1..5 {
        let proof = desk.prove(&[], seed).expect("a proof");
        let key = |label, seed: &[u8]| Draws::new(&digest(label, &[&desk.x.context, seed]), &places.run);
        let (block, call) =
            (key("glaze-samples/block-draws", &desk.x.seed), key("glaze-samples/call-draws", &[seed; 32]));
        let (listed, mut salt) =
            (samples::unpack::<Fp>(&proof.listed[32..proof.listed.len() - 185], n), [0; 32]);
        block.bytes("salt", desk.x.attempt as usize, &mut salt);
        let (listed, (trial, seen)) = (listed.expect("samples"), &proof.seen);
        most = most.max(*trial);
        for i in 0..2 {
            let parts = [Part { first: 0, count: n }, Part { first: 557 + 20 * i, count: 20 }];
            let masks = samples::unpack::<Fp>(&proof.handed[i][..148], 20).expect("samples");
            let er = [
                block.chain("leaf", desk.x.attempt as usize, ERROR, 400).to_vec(),
                call.chain("first", *trial, ERROR, 66).to_vec(),
                call.chain("second", 0, ERROR, n - 466).to_vec(),
                call.chain("masks", i, ERROR, 20).to_vec(),
            ];
            // cm less [os] and er is ce times the value.
            let (sent, er, held) =
                ([&listed[..], &masks].concat(), er.concat(), inner(&vectors, &parts, &own));
            let cm = |v: usize| sent[v].shl(117).add(I192::pow2(116)).add(seen[i][0][v]);
            let opened = Vec::from_iter(
                (0..n + 20).map(|v| <Fp as Modulus>::split(reduce(cm(v).sub(held[v]).sub(er[v])))),
            );
            let due = call.uniform_p("mask", i, 20);
            assert!(opened.iter().all(|x| x.1 == I192::ZERO) && (0..20).all(|v| opened[n + v].0 == due[v]));
            assert!(due[..] != call.uniform_p("mask", 1 - i, 20)[..] && proof.listed[..32] == salt);
            let (tags, dt) = (
                inner(&vectors, &parts, &desk.stores[1].parts(2 + i).0.long),
                call.chain("dither", 20 * (2 + i), DITHER, n + 20),
            );
            // The rounding that gives counters and tags leaves the rest of each dithered number by its cell.
            let rest = |v: usize| <Fp as Modulus>::split(reduce(tags[v].add(dt[v]))).1;
            assert!((0..n + 20).all(|v| seen[i][1][v] == rest(v)));
            // The counters follow rests and columns. A dither is too short to move one, so the line above holds it.
            let dt = (0..20).flat_map(|c| call.chain("dither", 20 * (2 + i) + c, DITHER, n + 20).to_vec());
            let (mut all, mut counted) = (Vec::from_iter(dt.zip(&tags[..]).map(|(x, y)| x.add(*y))), vec![]);
            samples::rounded::<Fp>(&mut all, &seen[i][0]).0.write(&mut counted);
            assert!(proof.handed[i][148 + 110..proof.handed[i].len() - 64] == counted);
        }
    }
    assert!(most > 0);
}

#[test]
fn slices_pass_across_the_end_of_an_element() {
    // Party 2 takes slices 9 to 13 under other numbers. Slice 10 holds the places 757 to 776.
    let mut desk = Desk::new(0);
    let proof = desk.with(|x, places, own, to| {
        let many = Vec::from_iter((0..14).map(|i| [10 + i, 0]));
        relation::prove(&x.statement(), places, own, &x.block(), &x.pre, x.radius, &[], &[1; 32], &many, to)
    });
    let proof = proof.expect("a proof");
    for i in 9..14 {
        let (st, places) = (desk.x.statement(), desk.places());
        let read = relation::read(st, places, 0, &proof.listed, &proof.handed[i]).expect("a proof");
        let on = desk.stores[2].parts(1).1;
        assert!(relation::test(&read, 10 + i, i, on) == 0 && relation::test(&read, 10 + i, i - 1, on) != 0);
    }
}

#[test]
fn salts_differ_by_attempt_seed_and_block() {
    let (mut desk, mut salts) = (Desk::new(0), std::collections::HashSet::new());
    for (attempt, seed, block) in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] {
        desk.x = world(0);
        (desk.x.attempt, desk.x.seed[0], desk.x.context[0]) = (attempt, seed, block);
        salts.insert(desk.prove(&[], 1).expect("a proof").listed[..32].to_vec());
    }
    assert_eq!(salts.len(), 4);
}

#[test]
fn each_hash_reads_each_of_its_parts() {
    // The parts: samples of leaf, first and second stage, z, pd, samples of masks, counters; then statement and parties.
    let reads = [
        [1, 1, 0],
        [1, 1, 0],
        [0, 1, 0],
        [0, 1, 0],
        [0, 0, 1],
        [0, 0, 1],
        [0, 0, 1],
        [1, 1, 0],
        [0, 0, 1],
        [0, 0, 1],
    ];
    let (x, plain) = (world(0), [[1u8; 64]; 7]);
    let base = lab::hashed(&x.statement(), plain.each_ref().map(|p| &p[..]), [1, 2]);
    assert_eq!(base[2][20..], [0, 0, 0, 0, 1]);
    for (i, due) in reads.iter().enumerate() {
        let (mut st, mut parts, mut parties) = (x.statement(), plain, [1, 2]);
        match i {
            0..7 => parts[i][63] = 2,
            7 => st.binding[63] ^= 1,
            _ => parties[i - 8] = 3,
        }
        let now = lab::hashed(&st, parts.each_ref().map(|p| &p[..]), parties);
        assert_eq!([0, 1, 2].map(|h| (now[h] != base[h]) as u8), *due, "{i}");
        assert!(due[1] == 0 || (now[1][..64] != base[1][..64] && now[1][64..] != base[1][64..]));
    }
    // A read hands each listed field to these hashes, and path and salt to the context.
    let (mut desk, mut leaves) = (Desk::new(0), std::collections::HashSet::new());
    let proof = desk.prove(&[9; 48], 1).expect("a proof");
    for at in [0, 48, 80, 80 + 2_950, 80 + 3_540, proof.listed.len() - 185] {
        let (mut listed, st, places) = (proof.listed.clone(), desk.x.statement(), desk.places());
        listed[at] ^= 1;
        let read = relation::read(st, places, 48, &listed, &proof.handed[0]).expect("a proof");
        assert!(read.context != proof.context, "{at}");
        leaves.insert(read.leaf);
    }
    // The leaf reads salt, samples, name and attempt, and no later field.
    for change in [|s: &mut Statement| s.context[0] ^= 1, |s: &mut Statement| s.attempt += 1] {
        let (mut st, places) = (desk.x.statement(), desk.places());
        change(&mut st);
        leaves.insert(relation::read(st, places, 48, &proof.listed, &proof.handed[0]).expect("a proof").leaf);
    }
    assert_eq!(leaves.len(), 5);
}

#[test]
fn a_proof_serves_its_own_statement_places_and_verifier() {
    let mut desk = Desk::new(1);
    let proof = desk.prove(&[], 1).expect("a proof");
    let parts = [&proof.listed[..], &proof.handed[0][..]];
    let changes: [fn(&mut Statement, &mut Places); 12] = [
        |_, _| (),
        |s, _| s.binding[63] ^= 1,
        |s, _| s.toss[63] ^= 1,
        |s, _| s.context[69] ^= 1,
        |s, _| s.score += glaze_proof::Fp::ONE,
        |s, _| s.link[3] += glaze_proof::Fp::ONE,
        |s, _| s.shifts[1] ^= 1,
        |s, _| s.rotation[5] += 1,
        |_, p| p.setup[0] ^= 1,
        |_, p| p.run[0] ^= 1,
        |_, p| p.block = 0,
        |_, p| p.prover = 0,
    ];
    for (i, change) in changes.iter().enumerate() {
        let (mut st, mut places) = (desk.x.statement(), desk.places());
        change(&mut st, &mut places);
        assert_eq!(desk.verdict(st, places, 0, parts, 2, 0), Some(i == 0), "{i}");
    }
    for (h, slice) in [(3, 0), (2, 1)] {
        let (st, places) = (desk.x.statement(), desk.places());
        assert_eq!(desk.verdict(st, places, 0, parts, h, slice), Some(false));
    }
    let refused: [fn(&mut Statement); 6] = [
        |s| s.rotation.truncate(9),
        |s| s.shifts[0] = 32,
        |s| s.shifts[1] = 32,
        |s| s.numbers.b = 45_201,
        |s| s.c.iter_mut().for_each(|x| *x *= 2),
        |s| s.c.iter_mut().take(99).for_each(|x| *x = 0),
    ];
    for change in refused {
        let (mut st, places) = (desk.x.statement(), desk.places());
        change(&mut st);
        let made = desk.with(|x, p, own, to| {
            relation::prove(&st, p, own, &x.block(), &x.pre, x.radius, &[], &[1; 32], &TO, to).err()
        });
        assert_eq!((made, desk.verdict(st, places, 0, parts, 2, 0)), (Some(Fail::Form), None));
    }
    let other = desk.with(|x, p, own, to| {
        let block = relation::Block { context: [0; 70], seed: x.seed, kappa: x.kappa };
        relation::prove(&x.statement(), p, own, &block, &x.pre, x.radius, &[], &[1; 32], &TO, to).err()
    });
    assert_eq!(other, Some(Fail::Form));
}

#[test]
fn changed_fields_are_refused_or_fail() {
    let mut desk = Desk::new(0);
    let proof = desk.prove(&[9; 48], 1).expect("a proof");
    let (size, last) = (proof.listed.len(), proof.handed[0].len());
    let mut tried = |part: usize, change: &dyn Fn(&mut Vec<u8>)| {
        let mut both = [proof.listed.clone(), proof.handed[0].clone()];
        change(&mut both[part]);
        let (st, places) = (desk.x.statement(), desk.places());
        desk.verdict(st, places, 48, [&both[0], &both[1]], 2, 0)
    };
    // The lowest bit of a path, a salt, a sample of each stage, z, a mask, u bar, each U and the hash.
    for at in [0, 48, 80, 80 + 2_950, 80 + 3_540, size - 185] {
        assert_eq!(tried(0, &|b| b[at] ^= 1), Some(false), "{at}");
    }
    for at in [0, 148, 148 + 33, 148 + 55, 148 + 88, last - 64, last - 1] {
        assert_eq!(tried(1, &|b| b[at] ^= 1), Some(false), "{at}");
    }
    for part in 0..2 {
        assert_eq!((tried(part, &|b| b.push(0)), tried(part, &|b| b.truncate(b.len() - 1))), (None, None));
        assert_eq!(tried(part, &|b| b.truncate(20)), None);
    }
    // Unused bits after samples, z and masks, a residue past P, and counters of another form.
    assert_eq!((tried(0, &|b| b[size - 186] |= 128), tried(0, &|b| b[size - 1] |= 128)), (None, None));
    assert_eq!((tried(1, &|b| b[147] |= 128), tried(1, &|b| b[148..154].fill(255))), (None, None));
    assert_eq!(tried(1, &|b| b[258..last - 64].fill(255)), None);
    let swap = |b: &mut Vec<u8>| {
        let at = (258..last - 64).find(|&i| b[i] & 3 == 1 || b[i] & 3 == 2).expect("two bits");
        b[at] ^= 3;
    };
    assert_eq!(tried(1, &swap), Some(false));
}

#[test]
fn false_witnesses_are_not_proved_and_do_not_pass() {
    let mut desk = Desk::new(2);
    let twin = desk.cheat(|_| (), [2, 0]);
    assert_eq!(desk.passes(&twin, 0), [Some(true); 2]);
    for place in [at::E, at::MU, at::TOP, at::RADIUS, at::LIMBS + 40] {
        let proof = desk.cheat(|w| w.values[place] = w.values[place] + Fp::ONE, [2, 0]);
        assert_eq!(desk.passes(&proof, 0), [Some(false); 2], "{place}");
    }
    let (moved, long) = (desk.cheat(|_| (), [2, 1]), desk.cheat(|_| (), [5, 0]));
    assert_eq!((desk.passes(&moved, 0), desk.passes(&long, 0)), ([Some(false); 2], [None; 2]));
    let changes: [fn(&mut World); 14] = [
        |x| (x.link[1], x.link[2]) = (x.link[1] + world::f(1), x.link[2] + world::f(1)),
        |x| (x.link[1], x.link[2]) = (x.link[1] + world::f(1), x.link[2] - world::f(1)),
        |x| x.score += world::f(x.numbers.slack * 2),
        |x| x.link[1] += world::f(1),
        |x| x.radius += 6_000,
        |x| x.radius -= 6_000,
        |x| x.radius += 1 << 15,
        |x| x.pre.j[0] += 32,
        |x| x.pre.j[1] += 32,
        |x| x.pre.a[3] += 400,
        |x| x.pre.a[3] = 1 << 30,
        |x| x.kappa[0] *= 2,
        |x| x.kappa[9] = 1 << 30,
        |x| x.pre.a = [0; 257],
    ];
    for (i, change) in changes.iter().enumerate() {
        let mut desk = Desk { x: world(2), stores: std::mem::take(&mut Desk::new(2).stores) };
        change(&mut desk.x);
        assert_eq!(desk.prove(&[], 1).err(), Some(Fail::Witness), "{i}");
    }
}
