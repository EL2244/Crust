//! base-layer MODE [TRANSACTIONS] [TRIALS]: transactions -> leaf proofs -> aggregate -> level-9 stamp -> base layer.
//! Modes: size, cheat, flip, reject, checks, front, wrap. base-layer inner TRANSACTIONS SEED FILE stores an inner proof.
use base::*;
use base_layer::{circuit::*, front::*, world::*};
use payment::{ledger::*, proofs::Real};
use prover::circuit::{Cx, Mode};
use stamp::{recursion::Agg, *};
use tower::field::{El, Gf};
use tower::{relation::Front, sha::sha256, stream::Stream};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mode = a.get(1).map_or("size", |x| x);
    if !["size", "cheat", "flip", "reject", "checks", "front", "wrap", "inner"].contains(&mode) || mode == "inner" && a.len() != 5 {
        eprintln!("usage: base-layer size|cheat|flip|reject|checks|front|wrap [TRANSACTIONS] [TRIALS] | inner TRANSACTIONS SEED FILE");
        std::process::exit(2);
    }
    let n: usize = a.get(2).map_or(16, |x| x.parse().unwrap());
    let trials: u64 = a.get(3).map_or(400, |x| x.parse().unwrap());
    let mut world = World::new(n, if mode == "inner" { trials } else { 1 });
    let real = registry();
    let t = &real.tower;
    let b = BaseLayer::new(t);
    let bits = [1, t.ids.pm, t.ids.wm, t.ids.deep].map(|i| t.r.c[i].as_ref().unwrap().sh.bits());
    let circuits = t.r.c.iter().flatten().count();
    let (rows, cols) = (b.sx.es.len(), b.sx.ew.len());
    println!("circuits {circuits}, bits per round (leaf, pair, wide, level 9) {bits:.2?}, base circuit {:?}, table rows {rows} columns {cols}", b.n);
    let size = ((64 * BLOCKS * WORDS) as f64).log2();
    println!("products {}, groups {}, nonzero entries {}, witness bits 2^{size:.2}, seed bytes {}", b.products.len(), b.groups, b.ci.nnz(), b.seed_bytes());
    let leaves = world.leaves(&real);
    let statements: Vec<Dg> = leaves.iter().map(|s| s.agg.stmt).collect();
    let start = core_seconds();
    let inner = merge(t, leaves);
    let merging = core_seconds() - start;
    println!("level-9 stamp {:.0} KB over {n} transactions", inner.encode().len() as f64 / 1e3);
    match mode {
        "size" => size_mode(&real, &b, &world, &inner, &statements),
        "cheat" => cheat(t, &b, &inner, trials),
        "flip" => flip(t, &b, &inner, trials, &mut world.rng),
        "reject" => reject(t, &b, &inner),
        "checks" => checks(t, &inner),
        "front" => front(t, &b, &inner),
        "wrap" => wrap_times(t, &inner, merging),
        _ => std::fs::write(&a[4], store(&inner)).unwrap(),
    }
}

fn honest(t: &Tower, b: &BaseLayer, d: &Stamp) -> Witness {
    b.witness(t, &d.agg, &Hook::default()).unwrap()
}

fn size_mode(real: &Real, b: &BaseLayer, world: &World, d: &Stamp, statements: &[Dg]) {
    let t = &real.tower;
    assert!(b.holds(t, &d.agg.stmt, &honest(t, b, d)));
    println!("base layer: last claim holds");
    println!("blocks {BLOCKS}, words {WORDS}, rows {ROWS}, accumulator {} B", 8 * d.agg.acc.len());
    let e = wrap(t, d);
    for drop in [0, statements.len() / 8] {
        let all = e.active();
        let g = e.project(|x| !all.iter().step_by(8).take(drop).any(|y| x == y)).unwrap();
        let keep = g.active();
        let mut block = Block { txs: vec![coinbase(&world.chain)], ..Default::default() };
        block.txs.extend(keep.iter().map(|x| world.jobs[statements.iter().position(|s| s == x).unwrap()].0.encode(&real.p)));
        block.evidence.push(((0..keep.len() as u32).collect(), g.encode()));
        world.chain.clone().apply(real, &block).unwrap();
        let (all, tree) = (block.evidence[0].1.len(), g.tree.encode().len());
        println!("block of {} transactions valid under the ordinary wrap: stamp {all} B, of which statement tree {tree} B", keep.len());
    }
}

fn cheat(t: &Tower, b: &BaseLayer, d: &Stamp, trials: u64) {
    let w = honest(t, b, d);
    let (mut count, mut bad) = (vec![(0, 0); 20], 0);
    for s in 0..trials {
        let (hit, ok) = b.run(t, &d.agg.stmt, &w, 8, s);
        bad += !ok as usize;
        for (c, x) in count.iter_mut().zip(hit) {
            c.0 += 1;
            if x {
                c.1 += 1;
                break;
            }
        }
    }
    let rate = |x: &(i32, i32)| format!("{:.1} ({}/{})", 256. * x.1 as f64 / x.0 as f64, x.1, x.0);
    println!("inconsistent {bad}; hits per 256 by round: {:?}", count.iter().filter(|x| x.0 > 0).map(rate).collect::<Vec<_>>());
}

fn flip(t: &Tower, b: &BaseLayer, d: &Stamp, trials: u64, r: &mut Rng) {
    let (w, st) = (honest(t, b, d), b.stride());
    let mut seen = std::collections::BTreeMap::new();
    for s in 0..trials {
        let x = r.dg();
        let j = if s % 4 == 0 { x[0] as usize % WORDS } else { 166 + x[0] as usize % (WORDS - 166) };
        let i = if s % 40 == 1 { 0 } else { x[1] as usize % BLOCKS } * st + j;
        let mut u = w.clone();
        u.words[i] ^= 1 << (x[2] % 64);
        let k = (b.free(&u.words, i), b.run(t, &d.agg.stmt, &u, 64, s).1);
        seen.entry(k).or_insert(vec![]).push((i / st, j));
    }
    for (k, v) in seen {
        let mut words: Vec<_> = v.iter().map(|x| x.1).collect();
        words.sort();
        words.dedup();
        let (words, odd) = (&words[..words.len().min(40)], &v[..v.len().min(if k.0 != k.1 { 30 } else { 0 })]);
        println!("still a witness {}, claim holds {}: {} flips, words {words:?} {odd:?}", k.0, k.1, v.len());
    }
}

fn reject(t: &Tower, b: &BaseLayer, d: &Stamp) {
    let mut r = Rng::new(5);
    let mut rn = || r.dg()[0] as usize;
    let word = |ok: bool| if ok { "holds" } else { "fails" };
    let go = |name: String, a: &Agg, h: Hook| println!("{name}: {}", word(b.holds_mixed(t, t, t, a, h)));
    let f = Hook { force: true, ..Default::default() };
    go("honest".into(), &d.agg, f.clone());
    let w = b.witness(t, &d.agg, &f).unwrap();
    let places: Vec<usize> = (0..8 * b.seed_bytes()).step_by(7).collect();
    let holds = |p: &&usize| {
        let mut q = w.clone();
        q.seeds[**p / 8] ^= 1 << (**p % 8);
        b.holds(t, &d.agg.stmt, &q)
    };
    println!("seed bit flips {}, claim holds in {}", places.len(), places.iter().filter(holds).count());
    for i in 0..4 {
        let mut s = d.agg.stmt;
        s[i] ^= 1 << (rn() % 64);
        println!("other root: {}", word(b.holds(t, &s, &w)));
    }
    // word 189, where a flip can leave a valid witness, is covered by the flip mode
    for j in [0, 83, 165, 166, 167, 168, 175, 176, 180, 184, 187, 188, 190, 191, 192, 193, WORDS - 1] {
        let (i, k) = (1 + rn() % (BLOCKS - 1), rn() % 64);
        let (at, mut u) = (i * b.stride() + j, w.words.clone());
        u[at] ^= 1 << k;
        let name = format!("witness bit: block {i} word {j} bit {k} (still a witness {})", b.free(&u, at));
        go(name, &d.agg, Hook { flip: Some((at, k as u32)), ..f.clone() });
    }
    for k in 0..12 {
        let mut a = d.agg.clone();
        let i = rn() % a.proof.len();
        a.proof[i] ^= 1 << (rn() % 64);
        go(format!("child proof, random bit {k}"), &a, f.clone());
    }
    for c in [0, 1] {
        let mut a = d.agg.clone();
        *a.acc.last_mut().unwrap() ^= 1;
        go(format!("child accumulator value, consistent tables {c}"), &a, Hook { consistent: c, ..f.clone() });
    }
    let mut a = d.agg.clone();
    a.stmt[0] ^= 1;
    go("child statement".into(), &a, f.clone());
    go("child level".into(), &Agg { height: 8, ..d.agg.clone() }, f);
}

fn checks(t: &Tower, d: &Stamp) {
    // a registry with the same key and an empty leaf relation
    let mut u = registry().tower;
    let (shape, vk) = (u.circuit(0).sh.clone(), u.circuit(0).vk);
    u.r.c[1].as_mut().unwrap().top.iter_mut().for_each(|m| m.ent.iter_mut().for_each(|e| e.1 = Default::default()));
    let mut c = Cx::new(Mode::Witness, &shape);
    c.id = 1;
    for i in 1..5 {
        let x = c.word(77);
        c.public(i, &x);
    }
    let leaf = u.leaf(0, [77; 4], prover::prove::prove(u.circuit(0), &vk, c.finish().0, &[1; 4], false).unwrap());
    let f = u.step(u.ids.deep, &[&u.step(u.ids.pl[0], &[&leaf], None).unwrap()], None).unwrap();
    let deleted = without(&["stamp.decide"], || t.verify(&f, &[[77; 4]]));
    println!("level-9 stamp over a false leaf: verifies {}, with the registry check deleted {deleted}", t.verify(&f, &[[77; 4]]));
    let cases = [
        ("false tables", &u, 0),
        ("true tables", t, 0),
        ("true tables bent to the claim", t, 1),
        ("false accumulation, true tables", &u, 2),
        ("false accumulation, bent tables", &u, 3),
    ];
    for off in ["", "star.table", "star.final", "agg.acc"] {
        without(&[off], || {
            let b = BaseLayer::new(t);
            for (name, x, c) in cases {
                let hook = Hook { force: true, consistent: c, ..Default::default() };
                println!("deleted [{off}] {name}: {}", b.holds_mixed(x, if c > 1 { t } else { x }, t, &f.agg, hook));
            }
        })
    }
    let w = honest(t, &BaseLayer::new(t), d);
    let (mut root, mut key, mut seed) = (d.agg.stmt, registry().tower, w.clone());
    root[1] ^= 1;
    key.r.key[0] ^= 1;
    seed.seeds[0] ^= 1;
    for off in [&[][..], &["star.root"], &["star.key"], &["star.seed"], &["star.final"], &["star.seed", "star.final"]] {
        without(off, || {
            let b = BaseLayer::new(t);
            let r = [b.holds(t, &root, &w), b.holds(&key, &d.agg.stmt, &w), b.holds(t, &d.agg.stmt, &seed)];
            println!("deleted [{}] other root: {}, other key: {}, other seed: {}", off.join(", "), r[0], r[1], r[2]);
        })
    }
}

/// The front end as the tower calls it, on hashed challenges: the packed claim holds, in both of its forms, for known and
/// for hidden messages, and fails after a change. Times go to standard error.
fn front(t: &Tower, b: &BaseLayer, d: &Stamp) {
    let w = honest(t, b, d);
    for (s, grid, raw) in [(120, "14,14/11,11,11", false), (108, "14,14/36,36", true), (128, "6,6,6/6,6,6,6", false), (115, "14,14/7,14,14", false)] {
        let k = Gf::new(s);
        let challenge = |i: usize, m: &[u8], tail: bool| {
            let h = sha256(&[&[i as u8], m].concat());
            let mut c = Stream::new(&h);
            c.raw = (raw && !tail).then(|| h[..17].to_vec());
            c
        };
        let t0 = core_seconds();
        let it = Instance::new(b, Grid::parse(grid), b.public(t, &d.agg.stmt, &w.seeds).unwrap(), [0; 32]);
        let t1 = core_seconds();
        let rounds = it.rounds(&k);
        let mut msgs = vec![];
        let claim = it.prove(&k, &w.words, challenge(0, &[], false), &mut |m| {
            msgs.push(m);
            challenge(msgs.len(), &msgs[msgs.len() - 1], rounds[msgs.len() - 1].tail)
        });
        assert!(msgs.iter().zip(&rounds).all(|(m, r)| 8 * m.len() == r.bits));
        let packed = it.packed(&k, &w.words);
        let h = claim.moments(&k, &packed);
        let t2 = core_seconds();
        let chals: Vec<Stream> = msgs.iter().enumerate().map(|(i, m)| challenge(i + 1, m, rounds[i].tail)).collect();
        let hidden: Vec<_> = msgs.iter().zip(&rounds).map(|(m, r)| r.tail.then(|| m.clone())).collect();
        let (vclaim, value) = it.verify(&k, challenge(0, &[], false), &hidden, chals.clone()).unwrap();
        let t3 = core_seconds();
        let b0 = vclaim.pack(&k, vclaim.theta());
        let t4 = core_seconds();
        eprintln!("s {s} grid {grid}: core-seconds table {:.3}, prover {:.3}, verifier {:.3}, pack {:.3}", t1 - t0, t2 - t1, t3 - t2, t4 - t3);
        let open = |msgs: &[Vec<u8>]| {
            let bits = |(m, c): (&Vec<u8>, &Vec<El>)| c.iter().enumerate().fold(0, |s, (i, x)| s ^ if m[i / 8] >> (i % 8) & 1 == 1 { *x } else { 0 });
            msgs.iter().zip(&value.hidden).fold(value.konst, |s, x| s ^ bits(x))
        };
        // Lemma 2(1): the claim is the sum over j of Fr^j Z(Fr^-j), with Z from the moments or from the packed coefficients
        let theta = |j: u32| vclaim.theta().iter().map(|x| k.frob(*x, s - j)).collect::<Vec<_>>();
        let sum = |h: &[El]| (0..s).fold(0, |v, j| v ^ k.frob(k.dot(&theta(j), h), j));
        let known: Vec<_> = msgs.iter().cloned().map(Some).collect();
        let clear = it.verify(&k, challenge(0, &[], false), &known, chals).unwrap().1.konst;
        let agree = k.dot(&b0, &packed) == k.dot(vclaim.theta(), &h) && k.dot(&vclaim.pack(&k, &theta(5)), &packed) == k.dot(&theta(5), &h);
        let (mut bent, mut other) = (msgs.clone(), packed.clone());
        bent[2][40] ^= 4;
        other[1000] ^= 2;
        println!(
            "kappa {s}, grid {grid}, raw seeds {raw}: message bytes {}, claim holds {}, in the clear {}, pack agrees {agree}; altered message {}, altered witness {}",
            msgs.iter().map(|m| m.len()).sum::<usize>(),
            sum(&h) == open(&msgs),
            sum(&h) == clear,
            sum(&h) == open(&bent),
            sum(&claim.moments(&k, &other)) == clear
        );
    }
}

fn wrap_times(t: &Tower, d: &Stamp, merging: f64) {
    let (mut prove, mut verify, mut size) = (vec![], vec![], vec![]);
    for _ in 0..5 {
        let t0 = core_seconds();
        let e = wrap(t, d).encode();
        let t1 = core_seconds();
        assert!(t.verify_bytes(&e, &d.active()));
        prove.push(t1 - t0);
        verify.push(core_seconds() - t1);
        size.push(e.len());
    }
    let median = |mut v: Vec<f64>| {
        v.sort_by(f64::total_cmp);
        v[2]
    };
    println!("inner proof {} B, merged in {merging:.1} core-seconds", d.encode().len());
    println!("ordinary wrap {size:?} B, median core-seconds to prove {:.2}, to verify {:.3}", median(prove), median(verify));
}
