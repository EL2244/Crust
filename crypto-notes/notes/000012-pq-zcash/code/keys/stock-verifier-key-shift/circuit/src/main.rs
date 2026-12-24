//! test: sizes, one proof of each circuit and cheating witnesses; time N: median times of proving and verifying.
mod adder;
mod lane;
mod planes;
use base::{app, chain, chain_in, hw, Dg, Rng};
use mldsa::native::{expand_a, intt, mat, ntt, P, Q, S87};
use planes::{B, E0};
use prover::{
    circuit::*,
    product_rows::ix,
    prove::{prove, prove_dbg, Dbg},
    region::Region,
    verify::verify,
};
use std::{sync::Arc, time::Instant};

const D_AK: u64 = 50;
const D_KEY: u64 = 51;
const D_TAG: u64 = 52;
const D_REST: u64 = 53;
/// Size of the payment proof with no signature, in signature-rows (two inputs, two outputs).
const UNSIGNED: usize = 503;

enum Arith {
    Adder(adder::Ring),
    Lane(lane::Gen),
}

struct Rel {
    region: Region,
    arith: Arith,
    key: Vec<u32>,
    t1: Vec<u32>,
}

#[derive(Clone)]
struct Wit {
    t: Vec<P>,
    r: Vec<P>,
    t1: Vec<P>,
    e: Vec<P>,
}

fn slots(x: &P) -> P {
    (0..256).map(|p| x[ix(3, p)]).collect()
}

impl Rel {
    fn new(lane: bool, a: &[Vec<P>]) -> Rel {
        let mut region = Region::new();
        if lane {
            let a: Vec<Vec<P>> = a.iter().map(|r| r.iter().map(slots).collect()).collect();
            let (mut g, t1) = lane::Gen::shift(region, &a);
            let key = g.hashed.iter().flat_map(|w| *w..w + 92).collect();
            Rel { region: std::mem::take(&mut g.r), arith: Arith::Lane(g), key, t1 }
        } else {
            let g = adder::Ring::shift(&mut region, a, 5);
            let (key, t1) = g.hashed();
            Rel { region, arith: Arith::Adder(g), key, t1 }
        }
    }

    fn words(&self, x: &Wit) -> Vec<u64> {
        let mut w = vec![0; self.region.io.len()];
        w[0] = !0;
        let u: Vec<P> = x.t1.iter().zip(&x.e).map(|(a, b)| (0..256).map(|j| (a[j] << 13) + b[j]).collect()).collect();
        let key: Vec<P> = x.t.iter().map(|t| slots(&ntt(t))).collect();
        match &self.arith {
            Arith::Adder(g) => g.fill_shift(&mut w, &x.r, &u, &key),
            Arith::Lane(g) => g.fill(&mut w, &x.r, &u, &key),
        }
        w
    }

    fn holds(&self, x: &Wit) -> bool {
        self.region.check(&mut self.words(x))
    }
}

fn uniform(g: &mut Rng, n: usize, lo: i64, hi: i64) -> Vec<P> {
    (0..n).map(|_| (0..256).map(|_| lo + g.below((hi - lo + 1) as u64) as i64).collect()).collect()
}

fn times(a: &[Vec<P>], x: &[P]) -> Vec<P> {
    mat(a, &x.iter().map(ntt).collect::<Vec<_>>()).iter().map(intt).collect()
}

fn plus(x: &[P], y: &[P], sign: i64) -> Vec<P> {
    x.iter().zip(y).map(|(a, b)| (0..256).map(|j| (a[j] + sign * b[j]).rem_euclid(Q)).collect()).collect()
}

/// A key, and tries of Rand until one passes.
fn honest(a: &[Vec<P>], g: &mut Rng) -> Wit {
    let t = plus(&times(a, &uniform(g, 7, -2, 2)), &uniform(g, 8, -2, 2), 1);
    loop {
        let r = uniform(g, 7, -B, B - 1);
        let u = plus(&t, &times(a, &r), 1);
        let t1: Vec<P> = u.iter().map(|p| p.iter().map(|x| (x + 4095) >> 13).collect()).collect();
        let e: Vec<P> = u.iter().map(|p| p.iter().map(|x| x - (((x + 4095) >> 13) << 13)).collect()).collect();
        if t1.concat().iter().all(|x| (1..=1022).contains(x)) && e.concat().iter().all(|x| (-E0..E0).contains(x)) {
            return Wit { t, r, t1, e };
        }
    }
}

/// Sets one coefficient of r or e, and chooses t so that the ring equation still holds.
fn moved(a: &[Vec<P>], x: &Wit, shift: bool, at: (usize, usize), v: i64) -> Wit {
    let mut y = x.clone();
    if shift {
        y.r[at.0][at.1] = v;
    } else {
        y.e[at.0][at.1] = v;
    }
    let u: Vec<P> = y.t1.iter().zip(&y.e).map(|(a, b)| (0..256).map(|j| (a[j] << 13) + b[j]).collect()).collect();
    y.t = plus(&u, &times(a, &y.r), -1);
    y
}

/// A hash chain from ak stands for the rest of the payment, and its value for the note commitment.
/// The statement is a hash of that value, the digest of the shifted key and the tag.
fn circuit(c: &mut Cx, rel: Option<(&Rel, &Arc<Region>, &[u64])>, theta: &[u64; 8]) {
    let wires = rel.map(|(x, r, w)| (x, c.region(r, w)));
    let pick = |ids: &[u32], kv: &[Kv]| ids.iter().map(|i| kv[*i as usize].clone()).collect::<Vec<_>>();
    let mut cm = match &wires {
        Some((x, kv)) => chain_in(c, D_AK, &pick(&x.key, kv)),
        None => c.digest(&[1; 4]),
    };
    for i in 1..UNSIGNED as u64 {
        cm = c.hw(app(D_REST, i), &cm);
    }
    if let Some((x, kv)) = &wires {
        let kd = chain_in(c, D_KEY, &pick(&x.t1, kv));
        let opening: Vec<Kv> = [c.ck(1)].into_iter().chain(cm.clone()).chain(theta.map(|v| c.word(v))).collect();
        let tag = chain_in(c, D_TAG, &opening);
        cm = c.hw(app(D_REST, 0), &[cm, kd, tag].concat());
    }
    c.publish(&cm);
}

/// The same statement, computed outside the circuit.
fn statement(rel: &Rel, w: &[u64], theta: &[u64; 8]) -> Dg {
    let pick = |ids: &[u32]| ids.iter().map(|i| w[*i as usize]).collect::<Vec<_>>();
    let cm = (1..UNSIGNED as u64).fold(chain(D_AK, &pick(&rel.key)), |s, i| hw(app(D_REST, i), &s));
    let tag = chain(D_TAG, &[&[1], &cm[..], theta].concat());
    hw(app(D_REST, 0), &[cm, chain(D_KEY, &pick(&rel.t1)), tag].concat())
}

/// The shape with the fewest queries that holds n blocks at a round error of 2^-132, as signature-rows chooses it.
fn shape(n: usize) -> Shape {
    let n = n + 65;
    let nb = n.next_power_of_two().trailing_zeros() as usize;
    let (d0, d1) = (12.max(nb + 1), if nb > 10 { 13 } else { 12 });
    let f = |t0, g0, t1, g1| {
        Shape::parse(&format!("{nb},50,1,1,8,0,{},6,{d0},{t0},{g0},4,{d1},{t1},{g1}@40", n.div_ceil(4)))
    };
    let ok = |s: Shape| s.bits() >= 132.;
    let t0 = (20..64).find(|t| ok(f(*t, 20, 40, 20))).unwrap();
    let g0 = (10..=20).find(|g| ok(f(t0, *g, 40, 20))).unwrap();
    let t1 = (15..40).find(|t| ok(f(t0, g0, *t, 20))).unwrap();
    let g1 = (10..=20).find(|g| ok(f(t0, g0, t1, *g))).unwrap();
    f(t0, g0, t1, g1)
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let arg: Vec<String> = std::env::args().collect();
    let reps: u64 = match (arg.get(1).map(|a| a.as_str()), arg.get(2).and_then(|n| n.parse().ok())) {
        (None | Some("test"), _) => 0,
        (Some("time"), Some(n)) if n > 0 => n,
        _ => {
            eprintln!("usage: test | time N");
            std::process::exit(2)
        }
    };
    let a = expand_a(&S87, &mldsa::RHO0);
    let (mut g, theta) = (Rng::new(1), [7; 8]);
    let x = honest(&a, &mut g);
    for (name, lane) in [("no key", None), ("adders", Some(false)), ("product lane", Some(true))] {
        let mut rel = lane.map(|l| Rel::new(l, &a));
        let mut blocks = 0;
        if let Some(rel) = &mut rel {
            rel.region.place(&shape(1000));
            blocks = rel.region.nblk;
        }
        let calls = UNSIGNED + if rel.is_some() { 92 + 40 + 2 + 1 } else { 0 };
        let sh = shape(blocks + calls);
        let rel = rel.map(|mut rel| {
            rel.region.place(&sh);
            let r = Arc::new(rel.region.clone());
            (rel, r)
        });
        let build = |mode, x: &Wit| {
            let w = rel.as_ref().map(|r| r.0.words(x));
            let mut c = Cx::new(mode, &sh);
            circuit(&mut c, rel.as_ref().map(|r| (&r.0, &r.1, &w.as_ref().unwrap()[..])), &theta);
            assert_eq!(c.n.hash, calls);
            c.finish()
        };
        let ci = build(Mode::Setup, &x).1.unwrap();
        let run = |seed: u64| {
            let start = Instant::now();
            let (public, proof) = (0..)
                .find_map(|i| {
                    let w = build(Mode::Witness, &x).0;
                    let public = w.x;
                    prove(&ci, &ci.vk, w, &[seed, i, 1, 1], false).map(|p| (public, p))
                })
                .unwrap();
            let mid = Instant::now();
            let (ok, n) = verify(&ci, &public, &proof);
            assert!(ok);
            ((mid - start).as_secs_f64() * 1e3, mid.elapsed().as_secs_f64() * 1e3, public, proof, n.hash)
        };
        if reps > 0 {
            let t: Vec<_> = (0..=reps).map(run).skip(1).collect();
            let m = |f: &dyn Fn(usize) -> f64| median((0..t.len()).map(f).collect());
            println!(
                "{name}: prove {:.0} ms, verify {:.1} ms, proof {:.1} kB",
                m(&|i| t[i].0),
                m(&|i| t[i].1),
                m(&|i| t[i].3.len() as f64 * 8e-3)
            );
            continue;
        }
        let (_, _, public, proof, verifier) = run(0);
        println!(
            "{name}: size {} (Rel {blocks}, calls {calls}), bits {:.1}, verifier calls {verifier}",
            blocks + calls,
            sh.bits()
        );
        let Some((rel, _)) = &rel else { continue };
        assert_eq!(public[1..5], statement(rel, &rel.words(&x), &theta));
        let mut other = public;
        other[1..5].copy_from_slice(&statement(rel, &rel.words(&x), &[8; 8]));
        println!(
            "  added {} = Rel {blocks} + ak 92 + digest of rk 40 + tag 2 + statement 1",
            blocks + calls - UNSIGNED
        );
        println!("  proof accepted; under another tag accepted: {}", verify(&ci, &other, &proof).0);
        let forced = |y: &Wit| {
            let w = || build(Mode::Witness, y).0;
            let p = (0..).find_map(|i| {
                prove_dbg(&ci, &ci.vk, w(), &[9, i, 1, 1], false, &mut Dbg { force: true, ..Default::default() })
            });
            verify(&ci, &w().x, &p.unwrap()).0
        };
        let mut off = x.clone();
        off.t[7][255] ^= 1;
        let bad = [
            moved(&a, &x, true, (6, 255), B),
            moved(&a, &x, false, (7, 0), E0),
            moved(&a, &x, false, (0, 9), -E0 - 1),
            off,
        ];
        println!(
            "  a prover that skips its own check, honest witness: {}; r high, e high, e low, t off by one: {:?}",
            forced(&x),
            bad.map(|y| forced(&y))
        );
        let n = 20;
        planes::UNCHECKED.set(true);
        let mut unchecked = Rel::new(lane.unwrap(), &a);
        unchecked.region.place(&sh);
        planes::UNCHECKED.set(false);
        let mut count_in = |rel: &Rel, f: &mut dyn FnMut(&mut Rng, Wit) -> Wit| {
            (0..n)
                .filter(|_| {
                    let y = honest(&a, &mut g);
                    rel.holds(&f(&mut g, y))
                })
                .count()
        };
        println!("  honest witnesses accepted {}/{n}", count_in(rel, &mut |_, y| y));
        let at = |g: &mut Rng, k| (g.below(k) as usize, g.below(256) as usize);
        for (what, shift, vals) in [
            ("r at an end of its range", true, vec![-B, B - 1]),
            ("e at an end of its range", false, vec![-E0, E0 - 1]),
            ("r out of range", true, vec![B, B + 255, B + 256, 8191 - B]),
            ("e out of range", false, vec![-E0 - 2, -E0 - 1, E0, E0 + 1]),
        ] {
            let mut ok = |rel| {
                vals.iter()
                    .map(|v| count_in(rel, &mut |g, y| moved(&a, &y, shift, at(g, if shift { 7 } else { 8 }), *v)))
                    .sum::<usize>()
            };
            println!(
                "  {what}: accepted {}/{}; without the range checks (control) {}",
                ok(rel),
                n * vals.len(),
                ok(&unchecked)
            );
        }
        for (i, what) in ["t", "r", "t1", "e"].iter().enumerate() {
            let ok = count_in(rel, &mut |g, mut y| {
                let (p, j) = at(g, if *what == "r" { 7 } else { 8 });
                let v = &mut [&mut y.t, &mut y.r, &mut y.t1, &mut y.e][i][p][j];
                *v += if *v > 0 { -1 } else { 1 };
                y
            });
            println!("  one coefficient of {what} off by one: accepted {ok}/{n}");
        }
        let mut w = rel.words(&x);
        rel.region.run(&mut w);
        let flips = 2000;
        let ok = (0..flips)
            .filter(|_| flip_passes(&rel.region, &w, 1 + g.below(w.len() as u64 - 1) as usize, g.below(64)))
            .count();
        println!("  one bit of the input words flipped: accepted {ok}/{flips}");
    }
}

/// Flips one bit of a word. Words that the circuit derives are recomputed, so only a change that survives counts.
fn flip_passes(r: &Region, w: &[u64], i: usize, bit: u64) -> bool {
    let mut v = w.to_vec();
    v[i] ^= 1 << bit;
    r.check(&mut v) && v != w
}
