//! proof_tests verifier|arithmetization|hiding|startup [quick]
use prover::{circuit::*, hash::prg, prove::*, verify::verify};
use proving::{bridge::Second, startup::*};
use rayon::prelude::*;
use reference::verify::Options;
use sc_proof_tests::{arithmetization::*, hiding::*, objects::*, sample, tamper::*, *};
use step::Object;
use tower::setup;

/// A circuit with two tables.
struct Subject { name: String, c: Circuit, second: Second, table: [Witness; 2] }
fn test_circuits() -> Vec<Subject> {
    let mut all: Vec<Subject> = sample::NARROW.iter().map(|(name, s)| {
        let c = sample::circuit(s);
        Subject { name: format!("test circuit, shape {name}"), second: Second::of(&c), table: [1, 2].map(|w| sample::witness(&c, w)), c }
    }).collect();
    let sh = Shape::parse(sample::WITH_REGION);
    let r = sample::region(&sh);
    let c = sample::build_region(Mode::Setup, &sh, &r, 0).1.unwrap();
    all.push(Subject { name: "test circuit with both lanes".into(), second: Second::of(&c), table: [1, 2].map(|w| sample::build_region(Mode::Witness, &sh, &r, w).0), c });
    all
}
fn real_circuits(chain: &Chain) -> Vec<Subject> {
    chain.jobs(1).iter().zip(&chain.jobs(2)).map(|(a, b)| {
        let c = chain.circuit(a.id).clone();
        Subject { name: a.name.into(), second: Second::of(&c), table: [chain.table(a), chain.table(b)], c }
    }).collect()
}
fn standard_circuits(quick: bool) -> Vec<Subject> {
    let vp = values::value::Params::standard(15);
    let c = values::value::setup(&vp, values::value::SHAPE_UNPINNED).0;
    let table = [1, 2].map(|seed| {
        let mut cx = Cx::new(Mode::Witness, &c.sh);
        values::value::circuit(&mut cx, &vp, &c.vk, &values::sample::cells(&vp, &mut base::Rng::new(seed), &[[[seed; 4]; 2]], 10)[0]);
        cx.finish().0
    });
    let mut all = vec![Subject { name: "standard-parts P".into(), second: Second::of(&c), table, c }];
    all.extend((1..=if quick { 1 } else { 4 }).map(|r| {
        let (c, table) = standard(r);
        Subject { name: format!("standard-parts A, r = {r}"), second: Second::of(&c), table, c }
    }));
    all
}
fn yes(b: bool) -> &'static str { if b { "yes" } else { "NO" } }

fn verifier(quick: bool) {
    let (mut chain, mut ok) = (Chain::new(15), true);
    let all: Vec<Subject> = real_circuits(&chain).into_iter().chain(standard_circuits(quick)).chain(test_circuits()).collect();
    println!("honest proofs: accepted by the verifier, by the second with summed hints, by the second with explicit tables; junk proofs with equal state and hints");
    for s in &all {
        let x = s.table[0].x;
        let p = prove(&s.c, &s.c.vk, copy(&s.table[0]), &[1; 4], false).unwrap();
        let v = [verify(&s.c, &x, &p).0, s.second.accepts(&x, &p), s.second.tables(&x, &p, &Options::default()).accepts()];
        let junk = (0..8).into_par_iter().filter(|i| agree(&s.c, &s.second, &x, &prg(&[*i; 4], 0, p.len()))).count();
        println!("  {}: {} bytes, {} {} {}, {junk} of 8", s.name, 8 * p.len(), yes(v[0]), yes(v[1]), yes(v[2]));
        ok &= v == [true; 3] && junk == 8;
    }
    println!("one word changed, in the proof or the statement: changes, accepted by the verifier, accepted by the second");
    for s in all.iter().filter(|s| !s.name.contains("shape") && !s.name.ends_with(['2', '4'])) {
        let p = prove(&s.c, &s.c.vk, copy(&s.table[0]), &[1; 4], false).unwrap();
        let n = flips(&s.c, &s.second, &s.table[0].x, &p, if quick { 97 } else { 1 });
        println!("  {}: {n:?}", s.name);
        ok &= n[1] + n[2] == 0;
    }
    println!("wide shapes: honest proof accepted with summed hints, junk proofs with equal state and hints, changes as above");
    let jobs = chain.jobs(1);
    let wide = chain.wide(&jobs);
    for o in &wide {
        let (c, x) = (chain.circuit(o.id), chain.public(o));
        let second = Second::of(c);
        let junk = (0..2).filter(|i| agree(c, &second, &x, &prg(&[*i; 4], 0, o.proof.len()))).count();
        let (honest, n) = (second.accepts(&x, &o.proof), flips(c, &second, &x, &o.proof, if quick { 4999 } else { 97 }));
        println!("  {}: {} bytes, {}, {junk} of 2, {n:?}", chain.r.entry(o.id).name, 8 * o.proof.len(), yes(honest));
        ok &= honest && junk == 2 && n[1] + n[2] == 0;
    }
    println!("the portable Check, with its own sum for the accumulator: accepts the object; with another root; with another accumulator");
    let table = proving::bridge::table(&chain.r);
    for o in jobs.iter().map(|j| chain.prove(j)).chain(wide) {
        let mut other = o.encode();
        other[3] ^= 1;
        let v = [table.check(&o.encode(), &o.root), table.check(&o.encode(), &[0; 4]), table.check(&other, &o.root)];
        println!("  {}: {}; {}; {}", chain.r.entry(o.id).name, yes(v[0]), yes(v[1]).to_lowercase(), yes(v[2]).to_lowercase());
        ok &= v == [true, false, false];
    }
    let false_acc = chain.over_forged(&jobs[2]);
    let v = [chain.r.verify(&false_acc), chain.r.check(&false_acc), table.check(&false_acc.encode(), &false_acc.root)];
    println!("  Au over a forged child: proof accepted {}, Check {}, portable Check {}", yes(v[0]), yes(v[1]).to_lowercase(), yes(v[2]).to_lowercase());
    ok &= v == [true, false, false];
    println!("one absorbed word changed by a prover that continues from the new challenges");
    for s in all.iter().filter(|s| ["P", "Au", "standard-parts P", "standard-parts A, r = 1", "test circuit with both lanes"].contains(&&s.name[..])) {
        let a = adaptive(&s.c, &s.second, &s.table[0], if quick { 101 } else if s.c.sh.nb > 8 { 8 } else { 1 });
        println!("  {}: {} changes, accepted {} and {}; with one check of the second left out {:?}; a later nonce accepted {} of {}",
            s.name, a.tried, a.first, a.second, a.without, a.nonces_accepted, a.nonces);
        ok &= a.first + a.second == 0 && a.nonces == a.nonces_accepted;
    }
    assert!(ok);
}

fn arithmetization(quick: bool) {
    let d = block_differences();
    println!("narrow block: {} constraints, {} differ from the model", d[0], d[1]);
    let n = if quick { 4 } else { 64 };
    let good = (0..n).into_par_iter().filter(|i| propagates(*i)).count();
    println!("inputs determine every other bit, and give BLAKE3's output, the sum and the AND: {good} of {n} samples");
    let mut ok = d[1] == 0 && good as u64 == n;
    println!("one bit changed in a word that the glue reads, with blocks and factors filled in anew: changes, those that break a constraint, accepted among these, other valid tables");
    for depth in [15, 24] {
        for s in real_circuits(&Chain::new(depth)) {
            assert!(violated(&s.c, &s.second, &s.table[0]) == 0);
            let r = false_tables(&s.c, &s.second, &s.table[0], if quick { 6 } else if s.name == "P" { 1000 } else { 200 }, 1);
            println!("  d = {depth}, {}: {r:?}", s.name);
            ok &= r[2] == 0;
        }
        if quick { break; }
    }
    println!("one committed bit changed after the blocks are filled in: changes, those that break a block, the bit lane or the glue, accepted among these, accepted among the others");
    for s in real_circuits(&Chain::new(15)).iter().chain(&standard_circuits(quick)) {
        let r = false_bits(&s.c, &s.second, &s.table[0], if quick { 6 } else if s.c.sh.nb == 8 { 1000 } else { 200 }, 1);
        println!("  {}: {r:?}", s.name);
        ok &= r[2] == 0;
    }
    let gap = [false_node(true), false_node(false)];
    println!("a node with another length, flags and IV: accepted with the test that its side is a bit {}, without it {}", yes(gap[0]).to_lowercase(), yes(gap[1]));
    assert!(ok && gap == [false, true]);
}

fn hiding(quick: bool) {
    let (chain, mut ok) = (Chain::new(15), true);
    let zk = |v: Vec<Subject>| v.into_iter().filter(|s| s.c.sh.zk).collect::<Vec<_>>();
    let (tests, real) = (zk(test_circuits()), zk(real_circuits(&chain).into_iter().chain(standard_circuits(quick)).collect()));
    let n = if quick { 1 } else { 48 };
    println!("a second witness of the same statement, with masks solved for: samples with the same view");
    for s in &tests {
        let same = (0..n).into_par_iter().map(|i| explain(&s.c, &s.table[0], &s.table[1], 10 + 2 * i, Deleted::None))
            .filter(|e| e.differ.is_empty() && e.same_row && e.same_columns && e.pads_distinct).count();
        println!("  {}: {same} of {n}", s.name);
        ok &= same as u64 == n;
    }
    let n = if quick { 1 } else { 12 };
    println!("a table for another statement, with masks solved for: samples in which only the three words of e0 differ");
    for s in &real {
        let same = (0..n).into_par_iter().map(|i| explain(&s.c, &s.table[0], &s.table[1], 10 + 2 * i, Deleted::None))
            .filter(|e| e.differ == [e.e0, e.e0 + 1, e.e0 + 2] && e.same_row && e.same_columns && e.pads_distinct).count();
        println!("  {}: {same} of {n}", s.name);
        ok &= same as u64 == n;
    }
    println!("control, each pad withheld from the solver in turn: pads, those whose message then differs, those whose message is the same for both tables");
    for s in [&real[0], &real[7], tests.last().unwrap()] {
        let e = explain(&s.c, &s.table[0], &s.table[1], 10, Deleted::None);
        let pads = e.g_pads.iter().enumerate().map(|(i, o)| (Deleted::G(i), *o)).chain(e.w_pads.iter().enumerate().map(|(i, o)| (Deleted::W(i), *o)));
        let pads: Vec<_> = pads.step_by(if quick { 41 } else if s.c.sh.nb > 8 { 5 } else { 1 }).collect();
        let seen: Vec<[bool; 2]> = pads.par_iter().map(|(d, o)| {
            let e = explain(&s.c, &s.table[0], &s.table[1], 10, *d);
            [e.differ.contains(o), e.differ.iter().all(|i| (e.e0..e.e0 + 3).contains(i))]
        }).collect();
        println!("  {}: {}, {}, {}", s.name, pads.len(), seen.iter().filter(|x| x[0]).count(), seen.iter().filter(|x| x[1]).count());
        ok &= seen.iter().all(|x| x[0] != x[1]);
    }
    let n = if quick { 1 } else { 8 };
    println!("simulated proofs of random statements: accepted with one call programmed, accepted without");
    for s in real.iter().chain(tests.last()) {
        let v: Vec<[bool; 2]> = (0..n).into_par_iter().map(|i| {
            let mut x = s.table[0].x;
            x[1..5].copy_from_slice(&prg(&[i; 4], 0, 4));
            simulate(&s.c, &s.second, &s.table[1], &x, i)
        }).collect();
        println!("  {}: {} of {n}, {} of {n}", s.name, v.iter().filter(|x| x[0]).count(), v.iter().filter(|x| x[1]).count());
        ok &= v.iter().all(|x| *x == [true, false]);
    }
    println!("glue entries in the zone: {}", chain.r.c.iter().flatten().filter(|c| !zone_is_free(c)).count());
    println!("log2 of epsilon for one proof, and points opened at the first level");
    for e in chain.r.e.iter().flatten().filter(|e| e.shape.zk) { println!("  {}: {:.1}, {}", e.name, epsilon(&e.shape, e.padded), e.shape.lv[0].t); }
    println!("one table on the same masks under different nonces: proofs after which the opened columns give the table away");
    for s in real.iter().take(if quick { 1 } else { 3 }) { println!("  {}: {}", s.name, repeated_masks(&s.c, &s.table[0], &s.table[1])); }
    let cell = sample::circuit(sample::CELL);
    println!("  test circuit, the cell design's shape, 41 points: {}", repeated_masks(&cell, &sample::witness(&cell, 1), &sample::witness(&cell, 2)));
    let s = &real[0];
    let p = |w: usize| prove_dbg(&s.c, &s.c.vk, copy(&s.table[w]), &[1; 4], false, &mut Dbg::default()).unwrap();
    let key = |p: &[u64]| p[4..4 + s.c.sh.nkey()].to_vec();
    let seeded = [p(0) == p(0), key(&p(0)) != key(&p(1))];
    println!("with a repeated seed: the same table gives the same proof {}, another table other masks {}", yes(seeded[0]), yes(seeded[1]));
    ok &= seeded == [true; 2];
    assert!(ok);
}

fn startup() {
    let mut chain = Chain::new(15);
    let other = Chain::new(24);
    let jobs = chain.jobs(1);
    let mut stored: Vec<Object> = jobs.iter().filter(|j| ["P", "Au", "J", "rel", "seal"].contains(&j.name)).map(|j| chain.prove(j)).collect();
    stored.push(jobs[5].kids[0].clone());
    let (r, reg) = (&chain.r, chain.r.reg);
    println!("shape: words drawn in a round, steps, queries, twice the leaves, depth");
    let (form_t, wallet) = tower::design("standard");
    let standard = form_t.registry(wallet, step::System::Real);
    for (name, r) in [("sealed-cell", r), ("standard-parts", &standard)] {
        let mut seen = vec![];
        for e in r.e.iter().flatten() {
            if seen.contains(&e.shape.dom) { continue; }
            seen.push(e.shape.dom);
            println!("  {name}, of {}: {:?}, {}", e.name, setup::oracle_counts(r.c[e.id].as_ref().unwrap()), e.shape.lv.iter().map(|v| v.d).max().unwrap());
        }
    }
    let (l, named) = (&chain.layout, setup::named_keys());
    let distinct = |all: &[(&step::Registry, &tower::Layout)]| yes(setup::keys_distinct(all, &named)).to_lowercase();
    println!("{} class keys in the sealed-cell registry, and {} named keys", setup::class_keys(r, l).len(), named.len());
    println!("keys distinct across the registries for d = 15, d = 24 and form T: {}; with one registry listed twice: {}",
        distinct(&[(r, l), (&other.r, l), (&standard, &form_t)]), distinct(&[(r, l), (r, l)]));
    let form_t_starts = setup::start(&standard, &form_t, &standard.reg, &[]) && start(&standard, &[]);
    println!("start-up on form T's registry, without stored objects: {}", yes(form_t_starts));
    assert!(form_t_starts);
    let t = std::time::Instant::now();
    let intact = setup::start(r, l, &reg, &[]) && start(r, &stored);
    eprintln!("start-up took {:.1} s", t.elapsed().as_secs_f64());
    println!("start-up of an intact node: {}", yes(intact));
    assert!(intact);
    println!("a verifier with one test missing: found by changing words of a stored P; by stored proofs that fail one test only");
    let (c, table) = (chain.circuit(authority::P), chain.table(&jobs[0]));
    let second = Second::of(c);
    let bad = spoiled(c, &second, &table);
    assert!(bad.iter().all(|b| !verify(c, &b.0, &b.1).0 && !second.accepts(&b.0, &b.1)));
    for missing in ["roots", "closing", "pin", "grinding"] {
        let passes = |x: &[u64; 8], p: &[u64]| second.summed(x, p, &Options::default()).accepts_without(&[missing]);
        let found = [!vectors(r, &stored[..1], &|o| passes(&chain.public(o), &o.proof)), bad.iter().any(|b| passes(&b.0, &b.1))];
        println!("  {missing}: {}; {}", yes(found[0]).to_lowercase(), yes(found[1]).to_lowercase());
        assert!(found[0] || found[1]);
    }
    println!("a compiled table emptied in memory: found by the test of tables; by the second verifier; a forged object accepted by Check");
    for id in chain.r.e.clone().iter().flatten().map(|e| e.id) {
        let (kept, mut empty) = (chain.circuit(id).clone(), without_glue(chain.circuit(id)));
        empty.comp();
        (empty.rep, empty.top) = (kept.rep.clone(), kept.top.clone());
        chain.r.c[id] = Some(empty);
        let found = !setup::tables_agree(&chain.r);
        let second = if chain.circuit(id).sh.wide() { "-" } else { yes(!evaluators(&chain.r)) };
        let e = chain.r.entry(id);
        let forged = if e.shape.wide() { "-" } else { yes(chain.r.check(&chain.forged(id, [9; 4]))) };
        println!("  {}: {}; {second}; {forged}", e.name, yes(found));
        assert!(found);
        chain.r.c[id] = Some(kept);
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let quick = a.len() > 2;
    match &a[1][..] {
        "verifier" => verifier(quick),
        "arithmetization" => arithmetization(quick),
        "hiding" => hiding(quick),
        "startup" => startup(),
        _ => panic!("verifier, arithmetization, hiding or startup"),
    }
}
