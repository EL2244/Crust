//! run DIR chain WIDE | faults | times | fit N: the ledger's scenario with SLH-DSA keys, planted faults, times in seconds on one core,
//! and how many of N signatures fit the staircase.
use ledger::fixture::Fixture;
use ledger::scenario::{self, ToyLane};
use ledger::stamp::{Host, Stamp};
use ledger::Rng;
use prover::cx::{Cx, Mode};
use prover::node::{Object, Provers};
use prover::prove::{prove, Prover as Step};
use slh_recursion::fips205::{step, Key};
use slh_recursion::{leaf, leaf::Lie, registry::Prover};
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}
fn timed<T>(h: &mut Host<&mut Prover>, f: impl FnOnce(&mut Host<&mut Prover>) -> T) -> (T, Vec<(usize, f64)>) {
    h.prover.times.clear();
    (f(h), h.prover.times.clone())
}
fn main() {
    prover::keep_memory();
    let a: Vec<String> = std::env::args().collect();
    let (net, mut p) = Prover::load(&a[1]);
    match &a[2][..] {
        "chain" => {
            p.thefts = Some(vec![]);
            let (mut h, mut toy) = (Host::new(&net, &mut p), ToyLane(Rng::seeded(2)));
            let run = scenario::run(&mut h, &mut toy, a[3].parse().unwrap(), 0);
            let p = &h.prover;
            let count = |id| p.times.iter().filter(|x| x.0 as u64 == id).count();
            let specs = &p.system.proofs.frames.specs;
            println!("steps: {}", specs.iter().map(|s| format!("{} {}", s.name, count(s.id))).collect::<Vec<_>>().join(", "));
            for (id, passed) in p.thefts.iter().flatten() {
                println!("circuit {id}, forced: passes with its signatures {}, with a thief's {:?}", passed[0], &passed[1..]);
            }
            let stamps = run.blocks.iter().enumerate().flat_map(|(i, b)| b.packs.iter().map(move |p| (i, p)));
            for ((i, k), e) in stamps.zip(&run.objects) {
                let check = |e: &[u8]| p.system.check(&net, &k.bodies, &run.chain.anchors[k.anchor as usize].word, true, e);
                // a bit of the proof, and a bit of the second folded value
                let refused = [4000, 8 * 165].map(|at| !check(&[&e[..at], &[e[at] ^ 1], &e[at + 1..]].concat()));
                println!(
                    "block {i}: {} bundles, {} bytes, accepted {}, altered refused {refused:?}",
                    k.bodies.len(),
                    e.len(),
                    check(e)
                );
            }
        }
        "faults" => {
            let (key, m, frames) = (Key::new(&[1; 4]), [2; 4], &p.system.proofs.frames);
            let sig = key.sign(&m);
            let good = p.signature(&key.vk, &m, &sig).unwrap();
            let verified = |a: &Object| frames.verify(&p.system.proofs.key, a, &mut *p.system.proofs.oracle());
            println!("honest: sl verifies {}, fw proves {}", verified(&good), p.forward(&good).is_ok());
            println!("bytes: sl {}, fw {}", good.bytes().len(), p.forward(&good).unwrap().bytes().len());
            let shape = &frames.spec(leaf::ID).shape;
            let circuit = prover::matrix::Circuit::load(shape, &format!("{}/c.14", a[1])).unwrap();
            let mut refused = 0;
            for i in (0..sig.len()).step_by(71) {
                let (mut bad, mut c) = (sig.clone(), Cx::new(Mode::Witness, shape));
                bad[i] ^= 1 << (i % 64);
                let fits = p.leaf.lay(frames, &mut c, &p.system.proofs.key, Some((&key.vk, &m, &bad, Lie::None))).is_some();
                refused += (fits && !circuit.failures(&c.finish(leaf::ID).0).is_empty()) as usize;
            }
            println!("altered signatures: the glue refuses {refused} of {}", sig.len().div_ceil(71));
            // a prover that goes on although its table is false
            let forced = Step { region: Some(p.system.proofs.regions[0].clone()), force: true, ..Step::new(circuit) };
            let mut c = Cx::new(Mode::Witness, shape);
            p.leaf.lay(frames, &mut c, &p.system.proofs.key, Some((&key.vk, &m, &sig, Lie::None))).unwrap();
            let (table, places) = (c.finish(leaf::ID).0, &p.leaf.sha.region.pos);
            let (mut leaves, mut steps, n) = (0, 0, 12);
            for i in 0..=n {
                let mut t = table.clone();
                let col = (i as u32 * 5 % 28 << 17) + places[i * 8191 % places.len()];
                t.set(col, t.get(col) ^ ((i > 0) as u64) << (7 * i % 64));
                let x = Object { proof: prove(&forced, &p.system.proofs.key, t, None, 0).unwrap(), ..good.clone() };
                if i == 0 {
                    println!("control: the forced prover on the true table verifies {}", verified(&x));
                } else {
                    (leaves, steps) = (leaves + !verified(&x) as usize, steps + p.forward(&x).is_err() as usize);
                }
            }
            println!("one false bit in the region: {leaves} of {n} proofs refused, fw refuses {steps}");
            // tables that tell one lie and are otherwise consistent
            let (mut path, mut seed, mut root) = (sig.clone(), key.vk, key.vk);
            (path[sig.len() - 1], seed[0], root[3]) = (0, 0, 0);
            let lies = [
                ("none", &sig, Lie::None),
                ("altered path", &path, Lie::None),
                ("other message", &sig, Lie::Shown(key.vk, [3; 4])),
                ("other public seed", &sig, Lie::Shown(seed, m)),
                ("other root", &sig, Lie::Shown(root, m)),
                ("other digest", &sig, Lie::Trace(|t| t.digest.words[0] ^= 1)),
                ("other signed node", &sig, Lie::Trace(|t| t.signed[0][0] ^= 1 << 63)),
                ("other start of a chain", &sig, Lie::Trace(|t| t.chains[0].start[0] ^= 1)),
                ("larger digit", &sig, Lie::Trace(|t| {
                    let (h, x) = (t.seeded, t.chains.iter_mut().find(|x| x.digit < 15).unwrap());
                    (x.start, x.digit) = (step(&h, x.at, x.index, x.digit, &x.start), x.digit + 1);
                })),
                ("larger checksum digit", &sig, Lie::Trace(|t| {
                    let (h, x) = (t.seeded, &mut t.chains[32]);
                    (x.start, x.digit) = (step(&h, x.at, x.index, x.digit, &x.start), x.digit + 1);
                })),
                ("skipped chain", &sig, Lie::Trace(|t| (t.chains[1].start, t.chains[1].digit) = (t.chains[1].end, 15))),
                ("short slot", &sig, Lie::Slot),
                ("one chain twice", &sig, Lie::Twice),
            ];
            for (name, sig, lie) in lies {
                let mut c = Cx::new(Mode::Witness, shape);
                let x = p.leaf.lay(frames, &mut c, &p.system.proofs.key, Some((&key.vk, &m, sig, lie))).unwrap().1;
                let t = c.finish(leaf::ID).0;
                let copy = |q: u32| places.iter().map(|p| t.get((q << 17) + p)).collect::<Vec<_>>();
                let (glue, copies) = (forced.circuit.failures(&t).len(), (0..28).filter(|q| !p.leaf.sha.region.holds(&copy(*q))).count());
                let x = Object { proof: prove(&forced, &p.system.proofs.key, t, None, 0).unwrap(), ..x };
                println!("lie, {name}: {glue} rows of glue and {copies} copies fail, verifies {}, fw proves {}", verified(&x), p.forward(&x).is_ok());
            }
            let other = Object { out: [3; 4], ..good.clone() };
            println!("another root under the same proof: fw refuses {}", p.forward(&other).is_err());
            let mut fw = p.forward(&good).unwrap();
            let check = |a: &Object| frames.check(&p.system.proofs.key, a, &mut *p.system.proofs.oracle());
            let before = check(&fw);
            *fw.acc.last_mut().unwrap() ^= 1;
            println!("fw passes Check {before}; with another second value {}", check(&fw));
        }
        "fit" => {
            let (n, shape): (u64, _) = (a[3].parse().unwrap(), &p.system.proofs.frames.spec(leaf::ID).shape);
            let fits = |i: &u64| {
                let (key, mut c) = (Key::new(&[*i, 0, 0, 7]), Cx::new(Mode::Witness, shape));
                let data = Some((&key.vk, &[*i; 4], &key.sign(&[*i; 4])[..], Lie::None));
                p.leaf.lay(&p.system.proofs.frames, &mut c, &[0; 4], data).is_some() && c.ok
            };
            println!("{} of {n} signatures fit", (0..n).filter(fits).count());
        }
        _ => {
            let h = &mut Host::new(&net, &mut p);
            let mut f = Fixture::new(&net, 8, 0, 0);
            let (mut rows, mut stamps): ([Vec<f64>; 10], Vec<Stamp<Object>>) = Default::default();
            let sum = |t: &[(usize, f64)]| t.iter().map(|x| x.1).sum::<f64>();
            for q in f.payments(&net) {
                let (v, before) = timed(h, |h| f.before(h, &q));
                let (s, after) = timed(h, |h| f.after(h, &q, &v));
                stamps.push(s);
                [sum(&before), sum(&after), after[0].1, after[1].1, after[2].1]
                    .iter()
                    .enumerate()
                    .for_each(|(i, t)| rows[i].push(*t));
            }
            let mut sizes = (0, 0);
            for w in stamps.windows(2) {
                let (m, merge) = timed(h, |h| h.merge(&f, &f.anchor, &w[0], &w[1]).unwrap());
                let (fresh, again) = timed(h, |h| h.cut(&f, &f.anchor, &m, |_| true).unwrap());
                let (block, seal) = timed(h, |h| h.seal(&fresh));
                let check = |s: &Stamp<Object>, block| {
                    let (e, t) = (s.node.object.bytes(), Instant::now());
                    assert!(h.prover.system.check(&net, &s.bodies, &s.node.anchor, block, &e));
                    t.elapsed().as_secs_f64()
                };
                let t = [sum(&merge), sum(&again) + sum(&seal), sum(&seal), check(&m, false), check(&block, true)];
                t.iter().enumerate().for_each(|(i, t)| rows[5 + i].push(*t));
                sizes = (m.node.object.bytes().len(), block.node.object.bytes().len());
            }
            let names = ["before approval", "after approval", "  sl", "  fw", "  rl", "merge", "rerandomize and seal", "seal"];
            for (n, r) in names.iter().chain(&["verify mergeable", "verify block"]).zip(rows) {
                println!("{n}: {:.4}", median(r[1..].to_vec()));
            }
            println!("bytes: mergeable {}, block {}", sizes.0, sizes.1);
        }
    }
}
