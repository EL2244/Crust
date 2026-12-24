//! test_a SECTION: the tests of Appendix E and G.9 of the standard-parts design.
//! Sections: vectors, edges, flips, attacks, forced, evaluators, keys, lane.
use base::{bytes, failed, set_hints, without, Dg, Rng, Z};
use flat::attacks::{common, Attack, Forgery, World};
use flat::{sample::*, Form, SignatureCheck, ID};
use prover::{circuit::*, field::*, hash::prg, prove::*, region::*, second, verify::*};
use rayon::prelude::*;
use rows::native::{self, *};
use rows::stock;
use sc_mldsa::{Witness, *};
use std::{sync::Arc, time::Instant};
use step::{Cheat, Coins, Params, Registry, System};

/// The shapes of A with few queries and no grinding.
const TOY: [&str; 4] = ["11,52,1,1,8,1,298,6,13,8,0,4,9,4,0@71", "12,52,1,1,8,1,550,6,14,8,0,4,10,4,0@71",
    "12,52,1,1,8,1,401,6,14,8,0,5,9,4,0@71", "13,52,1,1,8,1,527,6,15,8,0,5,10,4,0@71"];
const RING: Ring = Ring::Product;

fn registry(s: &Arc<MlDsa>, shape: &str) -> Registry {
    let mut e = flat::entry(ID, shape, Form::standard(s.r), s.clone());
    e.region = Some(s.region.clone());
    let mut r = Registry::new(Params { kdf: Kdf::Tagged(1), cyclic: false, system: System::Real, pers: "SCtest" }, vec![e]);
    r.hashes = Some(proving::coins::STANDARD);
    r
}
fn forced(r: &Registry, x: &Forgery<MlDsa>) -> bool {
    let cheat = Cheat { force: true, ..Default::default() };
    r.step_with(ID, 0, &[], vec![], &x.w, &Coins::default(), &cheat).is_some_and(|o| r.check_bytes(&o.encode(), &x.root))
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn vf(s: &MlDsa, w: &Witness, kd: &Dg, msg: &Dg) -> bool {
    let mut c = Cx::native();
    let (kd, msg) = (c.cd(kd), c.cd(msg));
    s.check(&mut c, 0, w, &kd, &msg);
    c.ok
}
fn random_z(r: &mut Rng) -> Vec<P> {
    let m = S87.zmax();
    (0..7).map(|_| (0..256).map(|_| r.below(2 * m as u64 + 1) as i64 - m).collect()).collect()
}
fn hints(n: usize, o: usize) -> Vec<Vec<bool>> {
    (0..8).map(|i| (0..256).map(|j| ((256 * i + j) * 37 + o) % 2048 < n).collect()).collect()
}
/// The signature (z, h) with the hash that fits if the challenge drops out of the ring equation.
fn without_challenge(k: &Key, ctx: &[u8], msg: &Dg, z: Vec<P>, h: Vec<Vec<bool>>) -> Sg {
    let w = wapprox(k, &z, &vec![0; 256]);
    let w1: P = w.iter().zip(&h).flat_map(|(w, h)| (0..256).map(|j| use_hint(h[j], w[j])).collect::<P>()).collect();
    Sg { ct: native::h(&[&mu(&k.tr, ctx, &bytes(msg))[..], &pack(&w1, 4)].concat(), 64), z, h }
}

fn vectors() {
    for seed in [[1; 4], [2; 4]] {
        let k = device::Keys::new(RING, &seed, b"", &Z);
        println!("{} {}", hex(&k.vk), hex(&bytes(&k.kd)));
    }
}

/// The check against the crates fips204 and ml-dsa.
fn edges() {
    let (s, mut r, mut n) = (MlDsa::new(RING, 1, TOY[0]), Rng::new(1), [0; 2]);
    let mut compare = |vk: &[u8], msg: &Dg, g: &Sg| {
        use ml_dsa::*;
        let ours = RING.unchecked(&key(&S87, vk), msg, g).is_some_and(|w| vf(&s, &w, &RING.key_digest(vk), msg));
        let theirs = sig_encode(&S87, g).is_some_and(|e| {
            let a = stock::verify(&S87, vk, CTX, &bytes(msg), &e);
            let vk = VerifyingKey::<MlDsa87>::decode(vk.try_into().unwrap());
            let b = Signature::<MlDsa87>::decode(e[..].try_into().unwrap()).is_some_and(|g| vk.verify_with_context(&bytes(msg), CTX, &g));
            assert_eq!(a, b);
            a
        });
        assert_eq!(ours, theirs);
        n[ours as usize] += 1;
    };
    for i in 0..40usize {
        let (vk, sk) = stock::keygen(&S87, &[i as u8; 32]);
        let msg = r.dg();
        let sign = |ctx: &[u8]| sig_decode(&S87, &stock::sign(&S87, &sk, &[i as u8; 32], ctx, &bytes(&msg))).unwrap();
        let g = sign(CTX);
        compare(&vk, &msg, &g);
        compare(&vk, &r.dg(), &g);
        compare(&vk, &msg, &sign(b"pqsig\x02"));
        for change in [|g: &mut Sg, i: usize| g.z[i % 7][i] ^= 1, |g: &mut Sg, i: usize| g.h[i % 8][i] ^= true, |g: &mut Sg, i: usize| g.ct[i] ^= 4] {
            let mut x = g.clone();
            change(&mut x, i);
            compare(&vk, &msg, &x);
        }
        for at in [i % 32, 40 + i] {
            let mut other = vk.clone();
            other[at] ^= 1;
            compare(&other, &msg, &g);
        }
    }
    // Under a key with t1 = 0 anyone can sign, so each bound can be met exactly or missed by one.
    let vk = [&[7; 32][..], &[0; 2560]].concat();
    let (k, msg) = (key(&S87, &vk), r.dg());
    let make = |z, h| without_challenge(&k, CTX, &msg, z, h);
    for i in 0..16 {
        for d in [0, 1] {
            for sign in [1, -1] {
                let mut z = random_z(&mut r);
                z[i % 7][i * 41 % 256] = sign * (S87.zmax() + d);
                compare(&vk, &msg, &make(z, hints(75, i)));
            }
            compare(&vk, &msg, &make(random_z(&mut r), hints(75 + d as usize, 9 * i)));
        }
    }
    for e in [G1, 1 - G1, S87.zmax(), -S87.zmax(), 0] {
        compare(&vk, &msg, &make(vec![vec![e; 256]; 7], hints(75, 1)));
    }
    // w' at, below and above every multiple of gamma, with the hint clear and set, at weights 75 and 76
    let a0 = intt(&k.a[0][0])[0];
    for j in 0..=32 {
        for (d, set, over) in (0..12).map(|x| (x % 3 - 1, x / 3 % 2 == 1, x as usize / 6)) {
            let target = (j * G + d).rem_euclid(Q);
            let z = loop {
                let mut z = random_z(&mut r);
                z[0][0] = 0;
                let y = (target - wapprox(&k, &z, &vec![0; 256])[0][0]).rem_euclid(Q) * pw(a0, Q as usize - 2) % Q;
                if y <= S87.zmax() {
                    z[0][0] = y;
                    break z;
                }
            };
            let h = (0..8).map(|i| (0..256).map(|p| i == 0 && if p == 0 { set } else { p <= 75 + over - set as usize }).collect()).collect();
            compare(&vk, &msg, &make(z, h));
        }
    }
    println!("edge cases {}: valid {}, invalid {}; the check and both crates agree on all", n[0] + n[1], n[1], n[0]);
}

/// One bit flipped in each word of a solved check, with nothing recomputed.
fn flips() {
    let g = RING.single();
    let (k, msg) = (device::Keys::new(RING, &[3; 4], b"", &Z), [5; 4]);
    let mut w = RING.witness(&k.vk, &msg, &k.sign(&Z, &msg, &Z).unwrap()).unwrap().words.to_vec();
    assert!(g.r.check(&mut w));
    let mut fixed = g.r.clone();
    fixed.steps.clear();
    let by: Vec<usize> = (0..w.len()).into_par_iter().map(|i| {
        let mut x = w.clone();
        x[i] ^= 1 << (i * 11 % 64);
        if !fixed.run(&mut x).1 { 0 } else if !g.r.x.as_ref().unwrap().ok(&x) { 1 } else { 2 }
    }).collect();
    let n = |k| by.iter().filter(|x| **x == k).count();
    println!("words {}: refused by the bit lane {}, by the product lane alone {}, accepted {}", w.len(), n(0), n(1), n(2));
}

fn change(x: &mut Forgery<MlDsa>, f: impl Fn(&mut Vec<u64>)) {
    for c in &mut x.w.checks {
        let mut w = c.sig.words.to_vec();
        f(&mut w);
        c.sig = Witness::of(w);
    }
}
/// The victim's seat, with the thief's signature words.
fn posing(w: &mut World<MlDsa>) -> Forgery<MlDsa> {
    w.posing(|c, v| *c = flat::Check { nw: c.nw, nm: c.nm, sig: c.sig.clone(), ..v.clone() })
}
fn victim(w: &World<MlDsa>) -> device::Keys {
    device::Keys::new(RING, &w.lone.seeds[0], b"", &Z)
}
fn own() -> Vec<Attack<MlDsa>> {
    vec![
        ("ml.key", posing),
        ("ml.key.words", |w| {
            let mut x = posing(w);
            x.hints.push(("ml.key.words", RING.single().key_words(&key(&S87, &victim(w).vk))));
            x
        }),
        ("ml.msg", |w| {
            let (p, other) = (w.pay("l"), w.pay("l"));
            w.lay(&p, vec![w.sig(&w.lone, 0, &other, 0, 1, true, true)], &[0])
        }),
        // the victim's signature on the same bytes under another context
        ("ml.ctx", |w| {
            let (p, k) = (w.pay("l"), victim(w));
            let msg = values::message(&p.m[0], 1);
            let mut x = w.lay(&p, vec![w.sig(&w.lone, 0, &p, 0, 1, true, true)], &[0]);
            let g = sig_decode(&S87, &k.sign_in(&rows::ctx(0), &msg)).unwrap();
            let words = RING.unchecked(&key(&S87, &k.vk), &msg, &g).unwrap().words;
            change(&mut x, |v| (v.clone_from(&words), v[RING.single().usew() as usize] = rows::ctx_lane(0)).1);
            x
        }),
        ("ml.region", |w| {
            let mut x = posing(w);
            let (g, k) = (RING.single(), key(&S87, &victim(w).vk));
            change(&mut x, |v| g.hashed().iter().zip(g.key_words(&k)).for_each(|(i, y)| v[*i as usize] = y));
            x
        }),
    ]
}
/// Attacks that need no more checks than r.
fn catalogue(r: usize) -> Vec<Attack<MlDsa>> {
    let two = ["a.nw.bit", "a.same", "a.order", "cl.ai.bit"];
    common().into_iter().chain(own()).filter(|a| (r > 1 || !two.contains(&a.0)) && (r < 4 || a.0 != "a.spare")).collect()
}
/// Each named constraint: the attack is refused, and passes once the constraint is deleted.
fn attacks() {
    let (s, f) = (Arc::new(MlDsa::new(RING, 3, TOY[2])), Form::standard(3));
    let intact = registry(&s, TOY[2]);
    for (name, make) in catalogue(3) {
        let x = make(&mut World::new(f, &*s));
        set_hints(x.hints.clone());
        let holds = || flat::holds(&f, &*s, &x.w) == Ok(x.root);
        // the rows of the region are part of the proof system's tables, so these two are deleted outside the proof only
        let proved = !["ml.region", "sig.check"].contains(&name);
        assert!(!holds() && !forced(&intact, &x) && without(&[name], holds), "{name}");
        assert!(!proved || without(&[name], || forced(&registry(&s, TOY[2]), &x)), "{name}");
        println!("{name}: refused; accepted without it, {}", if proved { "on a real proof" } else { "outside the proof" });
        set_hints(vec![]);
        failed();
    }
}
/// False witnesses through the prover: the attacks, and changes to single parts of an honest 2-of-3 or single signer's witness.
fn false_witnesses(s: &MlDsa) -> Vec<Forgery<MlDsa>> {
    let (f, g) = (Form::standard(s.r), RING.single());
    let mut all: Vec<_> = catalogue(s.r).iter().map(|a| Forgery { hints: vec![], ..a.1(&mut World::new(f, s)) }).collect();
    let (t, n) = if s.r > 1 { (2, 3) } else { (1, 1) };
    let (p, given) = quorum(&f, s, 9, t, n, 2);
    let honest = p.assemble(&f, s, &given).unwrap();
    let mut r = Rng::new(s.r as u64);
    let ring = g.parts[..4].iter().map(|x| x.1).sum::<usize>();
    let mut solved = honest.checks[0].sig.words.to_vec();
    g.r.run(&mut solved);
    let inputs = |from: usize, to: usize, r: &mut Rng| loop {
        let i = from + r.dg()[0] as usize % (to - from);
        let mut x = solved.clone();
        x[i] ^= 1;
        g.r.run(&mut x);
        if x[i] != solved[i] { break i }
    };
    // tr, msg, rej, cx; planes of z and v; words of the ring equation, the key among them
    for (from, to, count) in [(1, 16, 9), (16, 576, 10), (576, 1344, 10), (ring + 1, g.span + 1, 16)] {
        for _ in 0..count {
            let (mut w, j, i) = (honest.clone(), r.dg()[0] as usize % s.r, inputs(from, to, &mut r));
            let mut words = w.checks[j].sig.words.to_vec();
            words[i] ^= 1 << (r.dg()[0] % 64);
            w.checks[j].sig = Witness::of(words);
            all.push(Forgery { w, root: p.root(), hints: vec![] });
        }
    }
    all
}
fn forced_witnesses() {
    for (r, shape) in [(1, TOY[0]), (2, TOY[1]), (3, TOY[2]), (4, TOY[3]), (3, SHAPES[2])] {
        let s = Arc::new(MlDsa::new(RING, r, shape));
        let (reg, list) = (registry(&s, shape), false_witnesses(&s));
        let (p, given) = quorum(&Form::standard(r), &*s, 9, 1, 1, 2);
        assert!(forced(&reg, &Forgery { w: p.assemble(&Form::standard(r), &*s, &given).unwrap(), root: p.root(), hints: vec![] }), "an honest witness");
        let accepted = list.iter().filter(|x| forced(&reg, x)).count();
        println!("r {r}, shape {shape}: {} false witnesses forced, {accepted} accepted", list.len());
    }
}

fn points(q: &Region, seed: u64) -> Vec<Vec<F>> {
    let n = second::vars(q);
    let random: Vec<F> = prg(&[seed; 4], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    // Boolean in the rows, in the columns, and in the lanes
    let bits = |from: usize, to: usize| (0..n).map(|i| if (from..to).contains(&i) { F::k(random[i].0[0] & 1) } else { random[i] }).collect();
    vec![bits(0, 0), bits(12, 20), bits(n - 10, n - 2), bits(0, 12)]
}
fn agrees(q: &Region, p: &[F]) -> bool {
    second::value(q, p) == second::value_from_text(q, p)
}
fn evaluators() {
    for r in 1..=4 {
        let q = MlDsa::new(RING, r, SHAPES[r - 1]).region;
        let p = points(&q, r as u64);
        let t = Instant::now();
        assert!(agrees(&q, &p[0]));
        let ms = t.elapsed().as_secs_f64() * 1e3;
        println!("r {r}: tables and constraints agree at a random point and at {} partly Boolean ones", p[1..].iter().filter(|p| agrees(&q, p)).count());
        println!("time r {r}: {ms:.0} ms");
        if r == 1 {
            assert!(second::value_from_text(&q, &p[0]) == second::value_by_entries(&q, &p[0]));
            println!("r 1: the test's own sum equals the sum over single entries");
        }
    }
    let s = Arc::new(MlDsa::new(RING, 3, TOY[2]));
    let p = &points(&s.region, 7)[0];
    let planted: [(&str, fn(&mut Region)); 3] = [
        ("two listed places swapped", |q| q.pl.lst.swap(0, 1)),
        ("a row's node moved", |q| q.pl.units[0].rows[3][1] += 1),
        ("two rows of the product lane swapped after compilation", |q| q.x.as_mut().unwrap().rows.swap(5, 6)),
    ];
    for (name, fault) in planted {
        let mut q = (*s.region).clone();
        fault(&mut q);
        assert!(!agrees(&q, p), "planted fault, {name}: MISSED");
        println!("planted fault, {name}: caught");
    }
    // Blank the eight constraints that copy SampleInBall's output into the planes of c, for check 0. A forger takes c = 0.
    let g = RING.single();
    let first = g.parts[..4].iter().map(|x| x.1).sum::<usize>() as u32 - 8;
    let planes = first..first + 8;
    let mut q = (*s.region).clone();
    let at = g.parts[..4].iter().map(|x| x.2).sum::<usize>() - 8;
    let unit = q.pl.units.len() - 1;
    for row in at..at + 8 {
        let t = q.rpos[row] as usize - q.pl.units[unit].slot;
        q.pl.units[unit].rows[t] = [0; 3];
    }
    q.steps.retain(|x| !matches!(x.1, Step::And(w, ..) if planes.contains(&w)));
    let f = Form::standard(3);
    let mut w = World::new(f, &*s);
    let (pay, k) = (w.pay("l"), key(&S87, &victim(&w).vk));
    let msg = values::message(&pay.m[0], 1);
    let mut x = w.lay(&pay, vec![w.sig(&w.thief, 0, &pay, 0, 1, true, true); 2], &[0]);
    let z = random_z(&mut w.r);
    let sg = without_challenge(&k, CTX, &msg, z.clone(), hints(0, 0));
    let mut words = RING.unchecked(&k, &msg, &sg).unwrap().words.to_vec();
    for v in g.v.iter().flatten() {
        words[v.w as usize..][..24].fill(0);
    }
    let zero = vec![0; 256];
    let v: Vec<P> = wapprox(&k, &z, &zero).iter().map(|x| x.iter().map(|y| vrep(false, *y)).collect()).collect();
    g.x.as_ref().unwrap().fill(&mut words, &[&z[..], &[zero]].concat(), &v, &g.export(&k));
    let seat = flat::Signed { policy: w.lone.policy.clone(), seat: 0, mask: 1, class: 0, sig: Witness::of(words) };
    x.w.checks[0] = seat.check(true, true);
    x.w.checks[1].nw = 1;
    let faulty = Arc::new(MlDsa { ring: RING, r: 3, region: Arc::new(q) });
    let say = |b| if b { "accepted" } else { "refused" };
    println!("8 of {} bit constraints blanked in the tables: a forger who knows only vk is {}; with the tables intact, {}; the evaluator test {}",
        s.region.rows.len(), say(forced(&registry(&faulty, TOY[2]), &x)), say(forced(&registry(&s, TOY[2]), &x)),
        if agrees(&faulty.region, p) { "MISSES the fault" } else { "catches the fault" });
}

fn keys() {
    use flat::keys::*;
    let r = registry(&Arc::new(MlDsa::new(RING, 3, SHAPES[2])), SHAPES[2]);
    let (ci, names) = (r.c[ID].as_ref().unwrap(), [&NAMED[..], &["mlk"]].concat());
    let list = calls(ci);
    let free = |g: &dyn Fn(&Call) -> Option<u64>| list.iter().filter(|x| g(x).is_none()).count();
    let constants: std::collections::HashSet<Dg> = list.iter().filter_map(|x| if let flat::keys::Key::Constant(k) = x.key { Some(k) } else { None }).collect();
    println!("{} compressions, by key {:?}", list.len(), census(ci, &names));
    println!("constant keys {}, of them among the proof system's keys {}", constants.len(), proof_keys(ci).iter().filter(|k| constants.contains(*k)).count());
    println!("not constant: counters {}, lengths {}, flags {}", free(&|x| x.counter), free(&|x| x.length), free(&|x| x.flags));
}

/// A prover whose witness fails only the product lane's equations.
fn lane() {
    let (s, g) = (Arc::new(MlDsa::new(RING, 1, TOY[0])), RING.single());
    let (reg, f) = (registry(&s, TOY[0]), Form::standard(1));
    let ci = reg.c[ID].as_ref().unwrap();
    let (p, given) = quorum(&f, &*s, 1, 1, 1, 1);
    let (honest, mut r) = (p.assemble(&f, &*s, &given).unwrap(), Rng::new(4));
    let ring = g.parts[..4].iter().map(|x| x.1).sum::<usize>();
    for (name, fit_gates, term) in [("sends true values", false, 1), ("sends a gate value that meets the first layer's claim", true, 2)] {
        let mut n = [0; 2];
        for _ in 0..20 {
            let w = loop {
                let mut words = honest.checks[0].sig.words.to_vec();
                let i = ring + 1 + r.dg()[0] as usize % (g.span - ring);
                words[i] ^= 1 << (r.dg()[0] % 64);
                if !g.r.io[i] && g.r.run(&mut words).1 && !g.r.x.as_ref().unwrap().ok(&words) {
                    let mut w = honest.clone();
                    w.checks[0].sig = Witness::of(words);
                    break w;
                }
            };
            for dropped in [0, term] {
                let mut c = Cx::new(Mode::Witness, &ci.sh);
                reg.assign(&mut c, ID, 0, &[], &w, &Cheat::default());
                assert!(c.ok);
                let table = c.finish().0;
                let x = table.x;
                let proof = prove_dbg(ci, &reg.reg, table, &r.dg(), false, &mut Dbg { force: true, fit_gates, dropped, ..Default::default() }).unwrap();
                let mut v = Cx::native();
                v.dropped = dropped;
                let (k, x) = (v.cd(&reg.reg), std::array::from_fn(|i| v.ck(x[i + 1])));
                verify_in(&mut v, ci, k, &x, &proof);
                n[(dropped > 0) as usize] += v.ok as usize;
            }
        }
        let term = ["", "the gamma^16 term of X2", "the terms in mu*"][term as usize];
        println!("a prover who {name}: 20 proofs, accepted {}; without {term}, accepted {}", n[0], n[1]);
    }
}

fn main() {
    match &std::env::args().nth(1).unwrap()[..] {
        "vectors" => vectors(),
        "edges" => edges(),
        "flips" => flips(),
        "attacks" => attacks(),
        "forced" => forced_witnesses(),
        "evaluators" => evaluators(),
        "keys" => keys(),
        "lane" => lane(),
        _ => panic!("unknown section"),
    }
}
