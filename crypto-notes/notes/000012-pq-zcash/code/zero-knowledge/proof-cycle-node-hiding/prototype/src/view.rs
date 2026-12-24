//! Theorem 6 and the stops. With the challenges fixed, the masks that the theorem's proof names are solved for so that
//! the view takes a random target value. The formulas are those of the page, and the prover is a black box.
use crate::common::*;
use prover::field::*;
use prover::fold::Folder;
use prover::hash::{proof_word, Dg, Stream, Transcript};
use prover::matrix::Table;
use prover::node::{Frames, Object};
use prover::pcs::{commit, message, tensor, Leaves, Salts};
use prover::prove::{prove, Coins, Prover, Stop};
use prover::registry::Registry;

const K0: usize = 15872;
// where the messages lie in a proof
const N3: usize = 375;
const N4: usize = 381;
const SUMS: usize = 450;
const E0: usize = 678;
const ROOT1: usize = 684;
const COLUMNS: usize = 1286;
/// The place in the proof and the position in G of each padded element.
fn padded() -> Vec<(usize, usize)> {
    let places = (66..SUMS).step_by(3).chain((SUMS + 192..E0).step_by(3));
    places.zip((128..191).chain(97..128).chain(191..237)).collect()
}

/// For an n by m matrix over K of rank n, a matrix R with A R = 1, by rows.
fn right_inverse(a: &[Vec<u64>]) -> Option<Vec<Vec<u64>>> {
    let (n, m) = (a.len(), a[0].len());
    let mut t: Vec<Vec<u64>> =
        (0..n).map(|i| a[i].iter().copied().chain((0..n).map(|j| (i == j) as u64)).collect()).collect();
    let mut r = vec![vec![0; n]; m];
    let mut pivots = vec![];
    for i in 0..n {
        let p = (0..m).find(|&j| t[i][j] != 0)?;
        let (v, row) = (kinv(t[i][p]), t[i].clone());
        for (k, x) in t.iter_mut().enumerate() {
            let c = if k == i { 1 ^ v } else { kmul(x[p], v) };
            x.iter_mut().zip(&row).for_each(|(x, y)| *x ^= kmul(c, *y));
        }
        pivots.push(p);
    }
    pivots.iter().zip(&t).for_each(|(p, x)| r[*p] = x[m..].to_vec());
    Some(r)
}
fn times(r: &[Vec<u64>], b: &[u64]) -> Vec<u64> {
    r.iter().map(|x| x.iter().zip(b).fold(0, |s, (x, y)| s ^ kmul(*x, *y))).collect()
}
/// A basis of F over GF(2) among given elements: reduced vectors by their top bit, each as a sum of chosen elements.
struct Span(Vec<Option<(F, F)>>, Vec<usize>);
fn top(x: F) -> Option<usize> {
    (0..3).rev().find(|&i| x.0[i] != 0).map(|i| 64 * i + 63 - x.0[i].leading_zeros() as usize)
}
impl Span {
    fn new(v: &[F]) -> Option<Span> {
        let mut s = Span(vec![None; 192], vec![]);
        for (i, x) in v.iter().enumerate() {
            let (x, mut c) = s.reduce(*x);
            if let Some(t) = top(x) {
                c.0[s.1.len() / 64] ^= 1 << (s.1.len() % 64);
                s.0[t] = Some((x, c));
                s.1.push(i);
            }
        }
        (s.1.len() == 192).then_some(s)
    }
    fn reduce(&self, mut x: F) -> (F, F) {
        let mut c = F::ZERO;
        while let Some((y, d)) = top(x).and_then(|t| self.0[t]) {
            (x, c) = (x + y, c + d);
        }
        (x, c)
    }
    /// The indices of elements that sum to x.
    fn solve(&self, x: F) -> impl Iterator<Item = usize> + '_ {
        let c = self.reduce(x).1;
        (0..192).filter(move |i| c.0[i / 64] >> (i % 64) & 1 == 1).map(|i| self.1[i])
    }
}
fn eq(r: &[F], i: usize) -> F {
    r.iter().enumerate().fold(F::ONE, |s, (b, x)| s * if i >> b & 1 == 1 { *x } else { *x + F::ONE })
}
/// m(u, j) for 16 <= u < 24 and j < 208
fn mask_weights(w: &Wired) -> Vec<F> {
    let (y, ell) = (w.fs(Y + 8, 3), w.fs(ELL, 8));
    (0..8 * 208).map(|i| eq(&y, i / 208) * eq(&ell, i % 208)).collect()
}
/// Words for the rows below 16 that make a given element of F
fn rows_below_16(w: &Wired) -> Option<Vec<Vec<u64>>> {
    let theta = w.fs(THETA, 6);
    right_inverse(&(0..3).map(|c| (0..16).map(|n| eq(&theta, n).0[c]).collect()).collect::<Vec<_>>())
}
/// The step of the transcript after which Section 3 has the prover stop, with the name of the test.
pub fn stop(w: &Wired) -> Option<(usize, &'static str)> {
    let tail = |s: &usize| match TEST.iter().find(|t| t.0 == *s) {
        Some(t) => w.at(false, *s, 0)[0] & ((1 << t.1) - 1) != 0,
        None if *s == ZETA => w.f(*s).0[2] == 0,
        None => (*s > 50 && *s < ZETA || *s > 65) && (w.f(*s).is_zero() || w.f(*s) == F::ONE),
    };
    if (0..64).any(|i| w.f(Z) == F::k(omega(i))) {
        Some((Z, "T1"))
    } else if w.f(RHO).is_zero() {
        Some((Y + 5, "T2"))
    } else if (w.f(L1) * w.f(L2)).is_zero() || Span::new(&mask_weights(w)).is_none() {
        Some((L2, "T3"))
    } else if (w.f(L3) * eq(&w.fs(THETA, 6), 42)).is_zero() || rows_below_16(w).is_none() {
        Some((L3, "T4"))
    } else {
        (L3 + 1..=LAST).find(tail).map(|s| (s, "T5"))
    }
}

/// A table, with all that proves and checks it.
#[derive(Clone)]
pub struct Job<'a> {
    pub prover: &'a Prover,
    pub frames: &'a Frames,
    pub registry: &'a Registry,
    pub key: Dg,
    pub table: Table,
    pub object: Object,
}
impl<'a> Job<'a> {
    pub fn new(c: &'a Chain, (table, object, ok): (Table, Object, bool)) -> Job<'a> {
        let p = &c.sys.proofs;
        assert!(ok);
        let prover = p.narrow.iter().find(|x| x.circuit.id == object.id).unwrap();
        Job {
            prover,
            frames: &p.frames,
            registry: &p.registry,
            key: p.key,
            table: filled(&prover.circuit.sh, &table),
            object,
        }
    }
    pub fn prove(&self, zone: &[u64], g: &[F], seed: u64) -> Result<Vec<u64>, Stop> {
        let s = |tag, n| Stream::new(&[seed; 8], tag, n);
        let coins = Coins {
            zone: zone.to_vec(),
            g: g.to_vec(),
            a: s("key", 62).words(),
            salts: Salts::Stream(s("salt", 8 * 48 << 13)),
        };
        prove(self.prover, &self.key, self.table.clone(), Some(coins), 0)
    }
    pub fn random(&self, rng: &mut Rng) -> Result<Vec<u64>, Stop> {
        self.prove(&rng.words(64 * 208), &elems(&rng.words(3 * K0)), rng.word())
    }
    pub fn check(&self, proof: &[u64]) -> bool {
        self.frames.check(
            &self.key,
            &Object { proof: proof.to_vec(), ..self.object.clone() },
            &mut Folder::values(self.registry),
        )
    }
    /// f, the rows combined with the weights eq(theta, .)
    fn rows(&self, w: &Wired, zone: &[u64]) -> Vec<F> {
        let e: Vec<F> = (0..52).map(|n| eq(&w.fs(THETA, 6), n)).collect();
        let block = |u: usize| if u < 64 { &zone[208 * u..] } else { self.table.block(u) };
        (0..K0).map(|p| (0..52).fold(F::ZERO, |s, n| s + e[n].mulk(block(p / 4)[4 * n + p % 4]))).collect()
    }
    /// The tail's commitment to f1
    fn root(&self, f1: &[F]) -> Dg {
        let sh = &self.prover.circuit.sh;
        let trees = Transcript::new(proof_word(sh.tag, self.object.rank), &self.key).trees;
        commit(&message(words_of(f1), 96), &Leaves::plain(sh, 1, &trees), 9, sh.lv[1].d, sh.lv[1].t).root
    }
}
/// The points t_j
fn points(w: &Wired) -> Vec<u64> {
    let c: Vec<u64> = w.at(false, 50, 0)[..4].iter().copied().chain((1..3).flat_map(|b| w.at(false, 50, b))).collect();
    let bit = |i: usize| c[i / 64] >> (i % 64) & 1;
    (0..48).map(|j| (0..13).fold((j as u64) << 13, |s, i| s | bit(21 + 13 * j + i) << i)).collect()
}
/// The 52 values of the rows in each opened column, without the salt
fn columns(p: &[u64]) -> Vec<u64> {
    let value = |j: usize, q: usize| {
        let c = &p[COLUMNS + 115 * j..];
        (0..8).fold(c[8 + q], |x, k| x ^ kmul(p[4 + q + k], c[k]))
    };
    (0..48 * 52).map(|i| value(i / 52, i % 52)).collect()
}
/// The free words of the view other than f1: the padded elements with s', E0 and the columns.
fn view(p: &[u64]) -> Vec<u64> {
    [&p[66..E0 + 3], &columns(p)].concat()
}
const SETS: [&str; 5] = ["f1", "s'", "I", "pads", "columns"];

/// Steers the view, leaving out one set of masks if asked to. Returns the number of words missed (a missed f1 counts
/// once), and whether the proof is accepted.
fn steer(job: &Job, w: &Wired, rng: &mut Rng, skip: &str) -> (usize, bool) {
    let (l1, l2, l3, theta) = (w.f(L1), w.f(L2), w.f(L3), w.fs(THETA, 6));
    let (f1, target, seed) = (elems(&rng.words(3 * K0)), rng.words(E0 + 3 - 66 + 48 * 52), rng.word());
    let want = |at: usize| F::at(&target[at - 66..]);
    let (mut zone, other) = (rng.words(64 * 208), elems(&rng.words(3 * K0)));
    let (outside, low) = (job.rows(w, &zone), rows_below_16(w).unwrap());
    let e: Vec<F> = (0..52).map(|n| eq(&theta, n)).collect();
    let run = |zone: &[u64]| {
        let inside = |p: usize| (0..52).fold(F::ZERO, |s, n| s + e[n].mulk(zone[208 * (p / 4) + 4 * n + p % 4]));
        let (i, f1) = (l3.inv(), if skip == "f1" { &other } else { &f1 });
        let g: Vec<F> = (0..K0).map(|p| (f1[p] + if p < 256 { inside(p) } else { outside[p] }) * i).collect();
        w.run(false, || job.prove(zone, &g, seed)).0.expect("good challenges")
    };
    // adds d to f[p]
    let shift = |zone: &mut [u64], p: usize, d: F| {
        times(&low, &d.0).iter().enumerate().for_each(|(n, x)| zone[208 * (p / 4) + 4 * n + p % 4] ^= x)
    };
    let pads = |zone: &mut [u64], n3: bool| {
        let p = run(zone);
        for (at, place) in padded().into_iter().filter(|x| skip != "pads" && n3 == (N3..N4).contains(&x.0)) {
            let scale = if (N4..N4 + 18).contains(&at) { l3 * l1.inv() } else { l3 };
            shift(zone, place, (want(at) + F::at(&p[at..])) * scale);
        }
    };
    if skip != "s'" {
        let (p, span) = (run(&zone), Span::new(&mask_weights(w).iter().map(|m| *m * l2).collect::<Vec<_>>()).unwrap());
        for i in 0..64 {
            span.solve(want(SUMS + 3 * i) + F::at(&p[SUMS + 3 * i..])).for_each(|x| zone[208 * 16 + x] ^= 1 << i);
        }
    }
    // With all padded elements at their targets, E0 moves by lambda_3 times the change of I.
    pads(&mut zone, false);
    pads(&mut zone, true);
    if skip != "I" {
        let d = (want(E0) + F::at(&run(&zone)[E0..])) * (l3 * l2 * eq(&theta, 42)).inv();
        shift(&mut zone, 96, d);
        pads(&mut zone, false);
    }
    if skip != "columns" {
        let basis: Vec<Vec<u64>> = points(w).iter().map(|t| tensor(*t, 6)[..48].to_vec()).collect();
        let (r, now, want) = (right_inverse(&basis).unwrap(), columns(&run(&zone)), &target[E0 + 3 - 66..]);
        for n in 0..52 {
            let d: Vec<u64> = (0..48).map(|j| now[52 * j + n] ^ want[52 * j + n]).collect();
            times(&r, &d).iter().enumerate().for_each(|(p, x)| zone[208 * (p / 4) + 4 * n + p % 4] ^= x);
        }
    }
    let p = run(&zone);
    let missed =
        view(&p).iter().zip(&target).filter(|(a, b)| a != b).count() + (p[ROOT1..ROOT1 + 4] != job.root(&f1)) as usize;
    (missed, w.run(false, || job.check(&p)).0)
}
/// Challenges before the tail, each a corner value with probability 4 / odds. With good set, they pass all tests.
pub fn corners(seed: u64, odds: usize, good: bool) -> Wired {
    let mut rng = Rng::new(3, seed);
    loop {
        let mut w = Wired::new(seed);
        for (s, b) in (RHO..=L3).map(|s| (s, 0)).chain([(SIGMA, 1)]) {
            corner(&mut rng, odds).into_iter().for_each(|x| w.put(false, s, b, x));
        }
        if !good || stop(&w).is_none() {
            return w;
        }
    }
}

/// Steers the view of each job at several sets of challenges: uniform, both blocks of sigma zero, and with corner
/// values.
pub fn targets(c: &Chain, jobs: &[Job], sets: u64) {
    let set = |i: u64| match i % sets {
        0 | 1 => Wired::new(i),
        2 => {
            let mut w = Wired::new(i).with(SIGMA, F::ZERO);
            w.put(false, SIGMA, 1, F::ZERO);
            w
        }
        _ => corners(i, 16, true),
    };
    let runs: Vec<u64> = (0..jobs.len() as u64 * sets).collect();
    let r = par(&runs, |&i| steer(&jobs[(i / sets) as usize], &set(i), &mut Rng::new(4, i), ""));
    for id in c.ids(true) {
        let mine: Vec<_> =
            r.iter().zip(&runs).filter(|x| jobs[(x.1 / sets) as usize].object.id == id).map(|x| x.0).collect();
        let (missed, accepted) = (mine.iter().map(|x| x.0).sum::<usize>(), mine.iter().filter(|x| x.1).count());
        println!("{:>5}: {} runs, words missed {missed}, accepted {accepted}", c.name(id), mine.len());
    }
    let hit = r.iter().filter(|x| **x == (0, true)).count();
    println!("targets of {} words hit and accepted in {hit} of {} runs", 3 * K0 + E0 + 3 - 66 + 48 * 52, r.len());
}

pub fn main(c: &mut Chain) {
    let mut rng = Rng::new(2, 0);
    let id = 11;
    {
        println!("steering the view (two tables of each circuit, ten sets of challenges for each table)");
        let two = |id: u64| [0, 1].map(|i| *c.of(id, 2).iter().cycle().nth(i).unwrap());
        let job = |s: &Step| Job::new(c, c.table(s, &c.sys.relations.filling(&s.wit), &c.draws(s.id, &mut rng), None));
        let jobs: Vec<Job> = c.ids(true).into_iter().flat_map(two).map(job).collect();
        targets(c, &jobs, 10);
        let job = jobs.iter().find(|j| j.object.id == id).unwrap();
        let r = par(&SETS, |s| steer(job, &Wired::new(7), &mut Rng::new(5, 0), s));
        SETS.iter()
            .zip(r)
            .for_each(|(s, r)| println!("control, masks for {s} left alone: missed {}, accepted {}", r.0, r.1));

        println!(
            "\nstops: one challenge at a time set to 0, 1, a point omega(i) or a word, and 200 sets with many such values"
        );
        let mut sets: Vec<Wired> = (0..200).map(|i| corners(1000 + i, [16, 64][i as usize % 2], false)).collect();
        for s in RHO..=LAST {
            sets.extend([F::ZERO, F::ONE, F::k(omega(37)), F::k(rng.word())].map(|x| Wired::new(s as u64).with(s, x)));
        }
        // three or four of the first entries of theta in K; then all challenge words of one step zero
        for n in [3, 4] {
            sets.push((0..n).fold(Wired::new(9), |w, i| w.with(THETA + i, F::k(rng.word()))));
        }
        for s in [SIGMA, L3 + 1, 50, 65] {
            let mut w = Wired::new(8);
            (0..27).for_each(|b| _ = w.set.insert((false, s, b), [0; 8]));
            sets.push(w);
        }
        let r = par(&sets, |w| {
            let (p, last) = w.run(false, || job.random(&mut Rng::new(6, w.seed)));
            match (stop(w), p) {
                (Some((s, t)), Err(Stop::Unlucky)) if s == last => t,
                (None, Ok(p)) if w.run(false, || job.check(&p)).0 => "no stop, accepted",
                _ => "not as stated",
            }
        });
        println!("sets: {}", r.len());
        for t in ["T1", "T2", "T3", "T4", "T5", "no stop, accepted", "not as stated"] {
            println!("{t}: {}", r.iter().filter(|x| **x == t).count());
        }

        println!(
            "\npast a stop: words that two runs with independent masks share, in the view and in the 63 sums f1[p] + lambda_3 R_i"
        );
        let k = F::k(rng.word());
        let w = Wired::new(10);
        let bad = [
            ("none", w.clone()),
            ("lambda_1 = 0", w.with(L1, F::ZERO)),
            ("lambda_2 = 0", w.with(L2, F::ZERO)),
            ("lambda_3 = 0", w.with(L3, F::ZERO)),
            ("theta in K", (0..6).fold(w.clone(), |w, i| w.with(THETA + i, k))),
        ];
        for (name, w) in bad {
            let mut run = || {
                let (zone, g) = (rng.words(64 * 208), elems(&rng.words(3 * K0)));
                let p = w.run(true, || job.prove(&zone, &g, 1)).0.unwrap();
                let f1: Vec<F> = job.rows(&w, &zone).iter().zip(&g).map(|(f, g)| *f + w.f(L3) * *g).collect();
                assert!(p[ROOT1..ROOT1 + 4] == job.root(&f1));
                let sums: Vec<F> = padded()[..63].iter().map(|x| f1[x.1] + w.f(L3) * F::at(&p[x.0..])).collect();
                ([words_of(&f1), &view(&p)].concat(), words_of(&sums).to_vec(), w.run(false, || job.check(&p)).0)
            };
            let (a, b) = (run(), run());
            let same = |a: &[u64], b: &[u64]| a.iter().zip(b).filter(|x| x.0 == x.1).count();
            println!("{name}: {} and {}, accepted {}", same(&a.0, &b.0), same(&a.1, &b.1), a.2 && b.2);
        }
    }
    // a table with one word changed
    let s = c.of(id, 1)[0].clone();
    let (mut t, o, _) = c.table(&s, &c.sys.relations.filling(&s.wit), &c.draws(id, &mut rng), None);
    t.set(256 * 100 + 200, t.get(256 * 100 + 200) ^ 1);
    let refused = Job::new(c, (t.clone(), o.clone(), true)).random(&mut rng) == Err(Stop::Invalid);
    c.sys.proofs.narrow.iter_mut().for_each(|p| p.force = true);
    let job = Job::new(c, (t, o, true));
    let accepted = job.check(&job.random(&mut rng).unwrap());
    println!("\ncontrol, invalid table: the prover refuses it {refused}; proved all the same, accepted {accepted}");
    c.sys.proofs.narrow.iter_mut().for_each(|p| p.force = false);
}
