//! Each of the 24 kinds of constraint refuses a cheat that breaks it alone. A cheat changes a few entries of an honest
//! witness and mends all that depend on them. It takes a step x: at x = 0 it is the twin, which passes, and at x = 1
//! one kind fails, the verifier refuses, and the honest prover has no witness, but for the range of varsigma.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::lppc::{Global, Parallel, System};
use glaze_proof::proof::{Cheat, Setup, Tamper, block_commit_hooked, prove_cheating};
use glaze_proof::relation::{AD, DIGITS, FB, HB, JB, JT, KB, KD, KV, TAIL};
use glaze_proof::relation::{Layout, NA, NK, NORM, SLACK, half, kappa_c, system, witness};
use glaze_proof::{Fp, Params, Refusal, Statement, verify};
use std::cell::RefCell;

/// The seed of a world whose shell lies below the top interval.
const BELOW: u64 = 0;
/// The seed of a world whose shell is a part of the top interval.
const TOP: u64 = 12;
/// 9^6, where the inner product is cut.
const CUT: i64 = 531_441;

thread_local! {
    /// The witness that the hooks of the cheating prover take.
    static ROWS: RefCell<Vec<Vec<Fp>>> = const { RefCell::new(Vec::new()) };
}

/// The block in which a row lies.
fn block_of(l: &Layout, row: usize) -> usize {
    (AD..=FB).rev().find(|&b| l.first[b] <= row).unwrap()
}

/// The kind of a parallel constraint.
fn parallel_kind(l: &Layout, c: Parallel) -> &'static str {
    match c {
        Parallel::Digit(r) if block_of(l, r) == AD => "digits of a",
        Parallel::Digit(r) if block_of(l, r) == KD => "digits of kappa",
        Parallel::Digit(_) => "digits after the toss",
        Parallel::Bit(r) if block_of(l, r) == JB => "bits of J",
        Parallel::Bit(_) => "bits of J'",
        Parallel::Off(..) => "h' off J'",
    }
}

/// The kind of a global constraint, read from the entries that it names and not from its place in the system: its
/// own digits or entry of the leaf, or else the block of its first term.
fn global_kind(l: &Layout, g: &Global) -> &'static str {
    let d = l.plan();
    let named = [
        (DIGITS, d.norm, "norm"),
        (DIGITS, d.low, "lower end"),
        (DIGITS, d.high, "upper end"),
        (DIGITS, d.sigma, "range of varsigma"),
        (DIGITS, d.pad_low, "pad from below"),
        (DIGITS, d.pad_high, "pad from above"),
        (DIGITS, d.n1, "range of n1"),
        (DIGITS, d.n0, "cut"),
        (DIGITS, d.slack, "score"),
        (TAIL, 0, "index of J"),
        (TAIL, 1, "index of J'"),
        (TAIL, 2, "link"),
    ];
    for (block, i, kind) in named {
        if g.lin.iter().any(|&(r, c, _)| (r, c) == l.at(block, i)) {
            return kind;
        }
    }
    match block_of(l, g.lin[0].0) {
        KV => "kappa from its digits",
        JB => "sum of J",
        JT => "sum of J'",
        HB => "sum of h'",
        KB => "k = kappa c",
        FB => "f = O a",
        b => panic!("a constraint of no listed kind, in block {b}"),
    }
}

/// The kinds of constraint that a witness breaks, each constraint tested by itself.
fn broken(l: &Layout, sys: &System, w: &[Vec<Fp>]) -> Vec<&'static str> {
    let mut kinds = Vec::new();
    for &c in &sys.parallel {
        if System::new(l.s, l.rows, vec![c], vec![]).holds(w).is_err() {
            kinds.push(parallel_kind(l, c));
        }
    }
    for g in &sys.global {
        if System::new(l.s, l.rows, vec![], vec![g.clone()]).holds(w).is_err() {
            kinds.push(global_kind(l, g));
        }
    }
    kinds.dedup();
    kinds
}

/// The m balanced digits of the value nearest to x that they hold.
fn digits(x: i64, m: usize) -> Vec<i64> {
    let y = x.clamp(-half(m), half(m)) + half(m);
    (0..m as u32).map(|k| y / 9i64.pow(k) % 9 - 4).collect()
}

/// The first step that is made again after a cheat; all later steps follow.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Redo {
    /// kappa c and O a.
    Images,
    /// varsigma.
    Root,
    /// n1.
    Cut,
    /// The radius, the digits after the toss and the sent score.
    Claim,
    /// Nothing.
    End,
}

/// A witness, with the values that its prover sends.
#[derive(Clone)]
struct Forgery<'a> {
    world: &'a World,
    l: &'a Layout,
    w: Vec<Vec<Fp>>,
    sent: Fp,
    links: [Fp; 4],
    /// A radius that the cheat fixes. Otherwise it is an end of the shell that J and h' name.
    radius: Option<i64>,
    /// The sign of the slack, which lies at one of its ends.
    side: i64,
}

impl Forgery<'_> {
    fn fp(&self, block: usize, i: usize) -> Fp {
        let (r, c) = self.l.at(block, i);
        self.w[r][c]
    }

    fn get(&self, block: usize, i: usize) -> i64 {
        self.fp(block, i).centered()
    }

    fn add(&mut self, block: usize, i: usize, x: i64) {
        let (r, c) = self.l.at(block, i);
        self.w[r][c] += Fp::from_i64(x);
    }

    fn set(&mut self, block: usize, i: usize, x: i64) {
        self.add(block, i, x - self.get(block, i));
    }

    fn set_digits(&mut self, block: usize, from: usize, m: usize, x: i64) {
        for (k, digit) in digits(x, m).into_iter().enumerate() {
            self.set(block, from + k, digit);
        }
    }

    /// Moves x from one place of a block to another.
    fn shift(&mut self, block: usize, from: usize, to: usize, x: i64) {
        self.add(block, from, -x);
        self.add(block, to, x);
    }

    /// The place in J or J' that stands for an index.
    fn place(&self, block: usize, index: usize) -> usize {
        (index + self.world.shifts[block - JB] as usize) % 32
    }

    /// The place of the one in the honest J', and a place 16 parts away.
    fn parts(&self) -> (usize, usize) {
        let u = self.place(JT, self.world.pre.index_top as usize);
        (u, (u + 16) % 32)
    }

    fn a(&self, t: usize) -> i64 {
        let digit = |k| self.w[self.l.a_digit(k, t).0][self.l.a_digit(k, t).1].centered();
        (0..4).rev().fold(0, |acc, k| 9 * acc + digit(k))
    }

    /// Writes a_t. Its lowest digit takes what four digits cannot hold.
    fn set_a(&mut self, t: usize, x: i64) {
        let mut ds = digits(x, 4);
        ds[0] += x - x.clamp(-half(4), half(4));
        for k in 0..4 {
            let (r, c) = self.l.a_digit(k, t);
            self.w[r][c] = Fp::from_i64(ds[k]);
        }
    }

    /// Writes kappa_1 as x past the end of its range, with its digits at that end; they start at place 5.
    fn kappa_past_its_end(&mut self, x: i64) {
        let m = self.l.kappa_digits;
        self.set(KV, 1, half(m) + x);
        self.set_digits(KD, 5, m, half(m));
    }

    /// The sum of products of the first n entries of two blocks.
    fn dot(&self, a: usize, b: usize, n: usize) -> Fp {
        (0..n).fold(Fp::ZERO, |acc, t| acc + self.fp(a, t) * self.fp(b, t))
    }

    /// The end of the shell that J and h' name in a table of ends.
    fn end(&self, ends: &[u32; 63]) -> i64 {
        let below: i64 = (0..31).map(|t| self.get(JB, t) * ends[t] as i64).sum();
        below + (0..32).map(|u| self.get(HB, u) * ends[31 + u] as i64).sum::<i64>()
    }

    fn derive(&mut self, from: Redo) {
        let b = self.world.b_scaled as i64;
        if from <= Redo::Images {
            let kc = kappa_c(&self.world.challenge);
            let a: Vec<i64> = (0..NA).map(|t| self.a(t)).collect();
            for t in 0..256 {
                self.set(KB, t, (0..NK).map(|j| kc[t][j] * self.get(KV, j)).sum());
            }
            for t in 0..NA {
                self.set(FB, t, (0..NA).map(|i| self.world.rotation[t * NA + i] as i64 * a[i]).sum());
            }
        }
        if from <= Redo::Root {
            self.set(KB, 256, (b * b - self.dot(KB, KB, 256).centered()).isqrt());
        }
        if from <= Redo::Cut {
            self.set(FB, 257, (self.dot(KB, FB, 257).centered() + half(6)).div_euclid(CUT));
        }
    }

    /// Picks a radius and an end of the slack that put the sent score at or past the end of what the honest prover
    /// reaches in its shell, and writes each range after the toss as far as its digits hold it.
    fn claim(&mut self) {
        let world = self.world;
        let mut honest = self.clone();
        honest.derive(Redo::Images);
        let reach = [world.low[world.shell], world.high[world.shell]].map(|r| r as i64 * honest.get(FB, 257));
        let (least, most) = (reach[0].min(reach[1]), reach[0].max(reach[1]));
        let (lo, hi, n1) = (self.end(&world.low), self.end(&world.high), self.get(FB, 257));
        let radii = self.radius.map_or([lo, hi], |r| [r, r]);
        let rho = radii.into_iter().find(|r| r * n1 <= least || r * n1 >= most).expect("a radius at the end");
        self.side = if rho * n1 <= least { 1 } else { -1 };
        self.set(KB, 257, rho);
        let norm: i64 = (0..NA).map(|t| self.a(t) * self.a(t)).sum();
        let sigma = self.get(KB, 256);
        let rest = (world.b_scaled * world.b_scaled) as i64 - self.dot(KB, KB, 257).centered();
        let n0 = (self.dot(KB, FB, 257) - Fp::from_i64(CUT) * self.fp(FB, 257)).centered();
        let (d, places) = (self.l.plan(), self.l.slack_digits);
        for (from, m, x) in [
            (d.norm, 8, NORM * NORM - half(8) - norm),
            (d.low, 4, rho - lo - half(4)),
            (d.high, 4, hi - rho - half(4)),
            (d.sigma, 6, sigma - half(6)),
            (d.pad_low, 6, rest - half(6)),
            (d.pad_high, 6, 2 * sigma - rest - half(6)),
            (d.n1, 8, n1),
            (d.n0, 6, n0),
            (d.slack, places, self.side * half(places)),
        ] {
            self.set_digits(DIGITS, from, m, x);
        }
        let product = Fp::new(world.multiplier) * self.fp(KB, 257) * self.fp(FB, 257);
        self.sent = world.pre.e - world.half_b2 - product + Fp::from_i64(self.side * SLACK);
    }

    fn mend(&mut self, from: Redo) {
        self.derive(from);
        if from <= Redo::Claim {
            self.claim();
        }
    }

    /// Whether the honest prover, given the committed a and kappa, has a witness at some radius.
    fn provable(&self, st: &Statement, sys: &System) -> bool {
        let mut pre = self.world.pre.clone();
        pre.a = std::array::from_fn(|t| self.a(t) as i32);
        pre.kappa = std::array::from_fn(|j| self.get(KV, j) as i32);
        let (lo, hi) = (st.low[self.world.shell], st.high[self.world.shell]);
        (lo..=hi).any(|r| witness(self.l, st, &pre, r).is_ok_and(|w| sys.holds(&w).is_ok()))
    }
}

/// Runs a cheat and its twin through the cheating prover, with the block and the leaf that each commits.
fn alone(kind: &str, seed: u64, from: Redo, cheat: fn(&mut Forgery, i64)) {
    let p = Params::level192();
    let world = World::new(p, seed);
    assert_eq!(world.shell >= 31, seed == TOP);
    let l = Setup::new(&p).layout;
    let honest = witness(&l, &world.statement(), &world.pre, world.radius).unwrap().to_vec();
    let take: Tamper = |_, w| ROWS.with_borrow(|rows| w.clone_from(rows));
    for x in [0, 1] {
        let (sent, links) = (world.sent, world.links);
        let mut f = Forgery { world: &world, l: &l, w: honest.clone(), sent, links, radius: None, side: 1 };
        f.mend(Redo::Images);
        cheat(&mut f, x);
        f.mend(from);
        ROWS.set(f.w.clone());
        let block =
            block_commit_hooked(&p, &world.context, &world.block_seed, &world.pre.kappa, take).unwrap();
        let mut opened = world.opened.clone();
        for (i, (r, c)) in l.leaf_places().into_iter().enumerate() {
            opened[i] += f.w[r][c] - honest[r][c];
        }
        let st =
            Statement { sent: f.sent, links: f.links, block: &block, opened: &opened, ..world.statement() };
        let hooks = Cheat {
            witness: Some(take),
            key: Some(take),
            sent_for_witness: Some(world.sent),
            second_mask: None,
        };
        let proof = prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &hooks)
            .unwrap();
        let sys = system(&l, &st);
        let (verdict, kinds) = (verify(&p, &st, &proof), broken(&l, &sys, &f.w));
        if x == 0 {
            assert_eq!((verdict, kinds), (Ok(()), vec![]), "{kind}: the twin");
            assert!(f.provable(&st, &sys), "{kind}: the twin's claim is true");
        } else {
            assert_eq!(verdict, Err(Refusal::Relation), "{kind}: the cheat passed");
            assert_eq!(kinds, [kind], "{kind}: the cheat breaks this kind alone");
            assert_eq!(f.provable(&st, &sys), kind == "range of varsigma", "{kind}: the claim is false");
        }
    }
}

#[test]
fn digits_of_a() {
    // a_5 one past the end of four digits, with the other entries halved so that the norm holds.
    alone("digits of a", BELOW, Redo::Images, |f, x| {
        for t in 0..NA {
            f.set_a(t, if t == 5 { half(4) + x } else { f.a(t) / 2 });
        }
    });
}

#[test]
fn digits_of_kappa() {
    alone("digits of kappa", BELOW, Redo::Images, |f, x| {
        f.kappa_past_its_end(x);
        f.add(KD, 5, x);
    });
}

#[test]
fn digits_after_the_toss() {
    // The slack one past its end, in its lowest digit.
    alone("digits after the toss", BELOW, Redo::End, |f, x| {
        f.add(DIGITS, f.l.plan().slack, f.side * x);
        f.sent += Fp::from_i64(f.side * x);
    });
}

#[test]
fn bits_of_j() {
    // Weights -1, -30 and 31 on the indices 31, 0 and 1 keep the sum and the index, and move the shell by 32 widths.
    alone("bits of J", BELOW, Redo::Claim, |f, x| {
        f.shift(JB, f.place(JB, 31), f.place(JB, 1), x);
        f.shift(JB, f.place(JB, 0), f.place(JB, 1), 30 * x);
    });
}

#[test]
fn bits_of_j_top() {
    // J' and h' name another part, and weights on the indices 0 and 1 bring the index back.
    alone("bits of J'", TOP, Redo::Claim, |f, x| {
        let (u, v) = f.parts();
        let back = if f.world.pre.index_top < 16 { -16 } else { 16 };
        f.shift(JT, u, v, x);
        f.shift(HB, u, v, x);
        f.shift(JT, f.place(JT, 0), f.place(JT, 1), back * x);
    });
}

#[test]
fn h_off_j_top() {
    alone("h' off J'", TOP, Redo::Claim, |f, x| f.shift(HB, f.parts().0, f.parts().1, x));
}

#[test]
fn kappa_from_its_digits() {
    alone("kappa from its digits", BELOW, Redo::Images, |f, x| f.kappa_past_its_end(x));
}

#[test]
fn norm() {
    alone("norm", BELOW, Redo::Images, |f, x| {
        for t in 0..NA {
            f.set_a(t, f.a(t) + x * f.a(t) / 16);
        }
    });
}

#[test]
fn sum_of_j() {
    // A second one at index 0 keeps the index, and adds a second shell to the radius.
    alone("sum of J", BELOW, Redo::Claim, |f, x| f.add(JB, f.place(JB, 0), x));
}

#[test]
fn index_of_j() {
    alone("index of J", BELOW, Redo::Claim, |f, x| f.shift(JB, f.world.shell, (f.world.shell + 2) % 31, x));
}

#[test]
fn sum_of_j_top() {
    // A second one at index 0 keeps the index, and h' moves there.
    alone("sum of J'", TOP, Redo::Claim, |f, x| {
        f.add(JT, f.place(JT, 0), x);
        f.shift(HB, f.parts().0, f.place(JT, 0), x);
    });
}

#[test]
fn index_of_j_top() {
    alone("index of J'", TOP, Redo::Claim, |f, x| {
        let (u, v) = f.parts();
        f.shift(JT, u, v, x);
        f.shift(HB, u, v, x);
    });
}

#[test]
fn sum_of_h() {
    // Below the top interval, h' = J' adds a part of the top interval to the radius.
    alone("sum of h'", BELOW, Redo::Claim, |f, x| f.add(HB, f.parts().0, x));
}

#[test]
fn lower_end_of_the_radius() {
    alone("lower end", BELOW, Redo::Claim, |f, x| f.radius = Some(f.end(&f.world.low) - x));
}

#[test]
fn upper_end_of_the_radius() {
    alone("upper end", BELOW, Redo::Claim, |f, x| f.radius = Some(f.end(&f.world.high) + x));
}

#[test]
fn k_is_kappa_c() {
    alone("k = kappa c", BELOW, Redo::Root, |f, x| f.add(KB, 3, x));
}

#[test]
fn range_of_varsigma() {
    // The two ranges of the pad give 2 varsigma = m in [0, 4 H_6] and 4 (B^2 - ||kappa c||^2 - r) = m^2 with r in
    // [0, 2 H_6]. With three digits for kappa_t neither side reaches P, so m is even and varsigma lies in its range.
    // Only the digits of varsigma can be false, and the claim stays true.
    alone("range of varsigma", BELOW, Redo::End, |f, x| {
        f.set_digits(DIGITS, f.l.plan().sigma, 6, f.get(KB, 256) - half(6) + x);
    });
}

#[test]
fn pad_from_below() {
    alone("pad from below", BELOW, Redo::Cut, |f, x| f.add(KB, 256, x));
}

#[test]
fn pad_from_above() {
    alone("pad from above", BELOW, Redo::Cut, |f, x| f.add(KB, 256, -x));
}

#[test]
fn f_is_o_a() {
    alone("f = O a", BELOW, Redo::Cut, |f, x| f.add(FB, 10, x * CUT));
}

#[test]
fn cut() {
    alone("cut", BELOW, Redo::Claim, |f, x| f.add(FB, 257, x));
}

#[test]
fn range_of_n1() {
    // n0 rises by one, and n1 falls by 9^-6 modulo P.
    alone("range of n1", BELOW, Redo::Claim, |f, x| {
        f.add(FB, 257, -x * Fp::from_i64(CUT).inverse().centered());
    });
}

#[test]
fn score() {
    alone("score", BELOW, Redo::End, |f, x| f.sent += Fp::from_i64(f.side * x));
}

#[test]
fn link() {
    alone("link", BELOW, Redo::End, |f, x| f.links[2] += Fp::from_i64(x));
}

#[test]
fn each_kind_has_all_its_constraints() {
    // A cheat meets one constraint of its kind, so the count shows that none of the others is missing.
    let world = World::new(Params::level192(), BELOW);
    let l = Setup::new(&world.p).layout;
    let sys = system(&l, &world.statement());
    let mut kinds: Vec<(&str, usize)> = Vec::new();
    let parallel = sys.parallel.iter().map(|&c| parallel_kind(&l, c));
    for kind in parallel.chain(sys.global.iter().map(|g| global_kind(&l, g))) {
        match kinds.last_mut() {
            Some((last, n)) if *last == kind => *n += 1,
            _ => kinds.push((kind, 1)),
        }
    }
    let many = [
        ("digits of a", 4 * 17),
        ("digits of kappa", 25),
        ("digits after the toss", 4),
        ("bits of J", 2),
        ("bits of J'", 2),
        ("h' off J'", 2),
        ("kappa from its digits", NK),
        ("k = kappa c", 256),
        ("f = O a", NA),
        ("link", 4),
    ];
    assert_eq!(kinds.len(), 24);
    for (kind, n) in kinds {
        assert_eq!(n, many.iter().find(|m| m.0 == kind).map_or(1, |m| m.1), "{kind}");
    }
    // Each row of digits or bits is named once, and the products pair the rows of h' and J' in order.
    let mut rows = Vec::new();
    for c in sys.parallel {
        match c {
            Parallel::Digit(r) | Parallel::Bit(r) => rows.push(r),
            Parallel::Off(a, b) => assert_eq!(a - l.first[HB], b - l.first[JT]),
        }
    }
    let span = |b: usize| l.first[b]..l.first[b] + l.count[b];
    assert_eq!(rows, [AD, KD, DIGITS, JB, JT].into_iter().flat_map(span).collect::<Vec<usize>>());
}

#[test]
fn each_constraint_of_a_kind_tests_its_own_entry() {
    // A copy of another constraint of the kind keeps the count and passes honest witnesses, but one entry goes untested.
    for p in [Params::level192(), Params::level228()] {
        let world = World::new(p, BELOW);
        let (l, st) = (Setup::new(&p).layout, world.statement());
        let (sys, honest) = (system(&l, &st), witness(&l, &st, &world.pre, world.radius).unwrap().to_vec());
        let first = |block: usize| (0..l.count[block]).map(|r| (l.first[block] + r, 0)).collect::<Vec<_>>();
        let entries =
            |block: usize, from: usize, n: usize| (from..from + n).map(|i| l.at(block, i)).collect();
        let unset = |r: usize| honest[l.first[JT] + r].iter().position(|&x| x == Fp::ZERO).unwrap();
        let kinds: [(&str, Vec<(usize, usize)>); 10] = [
            ("digits of a", first(AD)),
            ("digits of kappa", first(KD)),
            ("digits after the toss", first(DIGITS)),
            ("bits of J", first(JB)),
            ("bits of J'", first(JT)),
            ("h' off J'", (0..l.count[HB]).map(|r| (l.first[HB] + r, unset(r))).collect()),
            ("kappa from its digits", entries(KV, 0, NK)),
            ("k = kappa c", entries(KB, 0, 256)),
            ("f = O a", entries(FB, 0, NA)),
            ("link", entries(TAIL, 3, 4)),
        ];
        for (kind, places) in kinds {
            let parallel = sys.parallel.iter().filter(|&&c| parallel_kind(&l, c) == kind);
            let global = sys.global.iter().filter(|g| global_kind(&l, g) == kind);
            let each: Vec<System> = (parallel.map(|&c| System::new(l.s, l.rows, vec![c], vec![])))
                .chain(global.map(|g| System::new(l.s, l.rows, vec![], vec![g.clone()])))
                .collect();
            let failing = |w: &[Vec<Fp>]| -> Vec<usize> {
                (0..each.len()).filter(|&j| each[j].holds(w).is_err()).collect()
            };
            assert_eq!((each.len(), failing(&honest)), (places.len(), vec![]), "{kind}: the twin");
            for (i, (r, c)) in places.into_iter().enumerate() {
                let mut w = honest.clone();
                w[r][c] += Fp::new(9);
                assert_eq!(failing(&w), [i], "{kind}, entry {i}");
            }
        }
    }
}

#[test]
fn each_sum_reads_all_its_entries() {
    // A term dropped at an entry that is zero in most witnesses passes honest proofs, and frees that entry.
    let worlds = [BELOW, TOP].map(|seed| World::new(Params::level192(), seed));
    assert!((0..2).all(|i| worlds[0].shifts[i] != worlds[1].shifts[i]));
    worlds.iter().for_each(sums_read_all_their_entries);
}

fn sums_read_all_their_entries(world: &World) {
    let (l, st) = (Setup::new(&world.p).layout, world.statement());
    let (sys, honest) = (system(&l, &st), witness(&l, &st, &world.pre, world.radius).unwrap().to_vec());
    let many = ["kappa from its digits", "k = kappa c", "f = O a", "link"];
    let single = sys.global.iter().filter(|g| !many.contains(&global_kind(&l, g))).cloned().collect();
    let single = System::new(l.s, l.rows, vec![], single);
    let sees = |(r, c): (usize, usize), kinds: &[&str]| {
        let mut w = honest.clone();
        w[r][c] += Fp::new(9);
        assert_eq!(broken(&l, &single, &w), kinds, "row {r}, column {c}");
    };
    assert_eq!((single.global.len(), broken(&l, &single, &honest)), (14, vec![]), "the twin");
    let with = |kinds: &[(&'static str, bool)]| kinds.iter().filter(|k| k.1).map(|k| k.0).collect::<Vec<_>>();
    let set = |block: usize, i: usize| honest[l.at(block, i).0][l.at(block, i).1] != Fp::ZERO;
    for t in 0..32 {
        // The place of index 0 has the weight zero in the sum that gives the index.
        let [moved, moved_top] = world.shifts.map(|s| t != s as usize);
        let ends = [("lower end", t < 31), ("upper end", t < 31)];
        let sums = [("sum of J", true), ("index of J", moved), ("sum of h'", t == 31)];
        sees(l.at(JB, t), &with(&[&sums[..], &ends].concat()));
        sees(l.at(JT, t), &with(&[("sum of J'", true), ("index of J'", moved_top)]));
        sees(l.at(HB, t), &["sum of h'", "lower end", "upper end"]);
    }
    for t in 0..NA {
        (0..4).for_each(|k| sees(l.a_digit(k, t), &["norm"]));
        let pads = [("pad from below", true), ("pad from above", true), ("cut", set(FB, t))];
        sees(l.at(KB, t), &with(&[&[("range of varsigma", t == 256)], &pads[..]].concat()));
        sees(l.at(FB, t), &with(&[("cut", set(KB, t))]));
    }
    sees(l.at(KB, 257), &["lower end", "upper end", "score"]);
    sees(l.at(FB, 257), &["cut", "range of n1", "score"]);
    for (i, kind) in ["index of J", "index of J'", "score"].into_iter().enumerate() {
        sees(l.at(TAIL, i), &[kind]);
    }
    let ranges = [
        ("norm", 8),
        ("lower end", 4),
        ("upper end", 4),
        ("range of varsigma", 6),
        ("pad from below", 6),
        ("pad from above", 6),
        ("range of n1", 8),
        ("cut", 6),
        ("score", 11),
    ];
    let places: Vec<&str> = ranges.into_iter().flat_map(|(kind, m)| vec![kind; m]).collect();
    assert_eq!(places.len(), l.digits);
    places.into_iter().enumerate().for_each(|(i, kind)| sees(l.at(DIGITS, i), &[kind]));
}
