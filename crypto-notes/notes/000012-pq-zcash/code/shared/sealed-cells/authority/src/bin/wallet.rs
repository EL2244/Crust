//! wallet counts | attacks | times [REPEATS]: the wallet proofs of the sealed-cell design and their variants.
use base::{seen, without, Rng};
use sc_authority::{attacks, chain::*, relation::*, sample::*, *};
use std::time::Instant;
use step::{Cheat, Coins, Object, Registry, System};
use values::signature::{Scheme, Session};
use values::*;

fn real(e: Vec<step::Entry>) -> Registry {
    Registry::new(registry_params(System::Real), e)
}
fn variant(name: &str) -> Wallet {
    let (mut w, v) = (Wallet::new(15, Scheme::Ap), VARIANTS.iter().find(|v| v.0 == name).unwrap());
    if name.starts_with('P') {
        w.shape_p = v.1.into();
    } else {
        (w.shape_au, w.form.cells) = (v.1.into(), v.2);
    }
    w
}
/// Arr has no room for this J in 2^11 blocks, and this J has no room for two of the faster Au,
/// so those registries leave them out.
fn registry_of(w: &Wallet) -> Registry {
    let mut e = w.entries();
    let faster = w.shape_au == VARIANTS[2].1;
    if w.form.cells < 32 || faster {
        e.retain(|x| x.id != ARR && !(faster && x.id == J));
        e.iter_mut().flat_map(|x| &mut x.slots).for_each(|s| s.ids.retain(|i| *i != ARR));
    }
    real(e)
}
fn bridged() -> Wallet {
    Wallet { form: Form { cells: 32, bridge: true }, ..variant("joined") }
}
fn joined_registry() -> (Wallet, Registry) {
    let w = variant("joined");
    let r = real([w.entries_au(), vec![w.entry_joined()]].concat());
    (w, r)
}

fn counts() {
    println!("circuit: hash calls / capacity, application with the trapdoor branch, bytes, verifier calls, bits, constraints");
    let line = |name: &str, r: &Registry, id: usize| {
        let (e, n) = (r.entry(id), &r.n[id]);
        let statement = (10 + 3 * r.format[id].map_or(0, |f| f.len())).div_ceil(8);
        let verifier = step::verifier(&e.shape).hash + statement + (statement > 16) as usize;
        println!("{name}: {} / {}, {}, {}, {verifier}, {:.2}, {}", n.0.hash, e.shape.cap() - e.shape.zb() - 1,
            n.1 + e.trapdoor as usize, r.size(id), e.shape.bits(), n.0.mul + n.0.dot + n.0.lin);
    };
    for d in [15, 19, 24] {
        line(&format!("P, d = {d}"), &real(vec![Wallet::new(d, Scheme::Ap).entry_p()]), P);
    }
    let r = Wallet::new(15, Scheme::Ap).registry(System::Real);
    for id in [AU0, AU, ARR, J] {
        line(r.entry(id).name, &r, id);
    }
    println!("one payment: {} bytes; two cells: {}; 32 cells: {}", r.size(P) + r.size(AU), 2 * r.size(P) + r.size(AU),
        32 * r.size(P) + r.size(AU));
    for v in VARIANTS.iter().filter(|v| v.0 != "joined") {
        let w = variant(v.0);
        let id = if v.0.starts_with('P') { P } else { AU };
        line(&format!("{} ({})", v.0, v.1), &registry_of(&w), id);
    }
    line(&format!("joined ({SHAPE_JOINED})"), &joined_registry().1, JOINED);
    line("Au with the bridge", &bridged().registry(System::Real), AU);
    line("single proof", &real(vec![Wallet::new(15, Scheme::Ap).entry_single(false)]), P);
    line("single proof, raised boundary", &real(vec![Wallet::new(15, Scheme::Ap).entry_single(true)]), P);
    println!("signature: {} bytes", 8 * Scheme::Ap.filler().1.len());
}

fn attack() {
    let ideal = Wallet::new(15, Scheme::Ideal);
    let (ri, w) = (ideal.registry(System::StandIn), Wallet::new(15, Scheme::Ap));
    let r = w.registry(System::Real);
    let (pv, all) = (Prover::new(&r, w.auth), attacks::all(&w));
    all.iter().for_each(|a| _ = a.apply(&w, &r));
    let outside = |n: &str| ["step.", "check.", "part.", "ap."].iter().any(|p| n.starts_with(p));
    let named: Vec<_> = seen().into_iter().filter(|n| !outside(n)).collect();
    println!("attack; check deleted; intact: relation, forced proof; deleted: relation, forced proof");
    let (mut tally, word) = ([0; 4], |b: bool| if b { "accepted" } else { "refused" });
    let mut by_check: Vec<_> = all.iter().collect();
    by_check.sort_by_key(|a| a.delete.clone());
    for group in by_check.chunk_by(|a, b| a.delete == b.delete) {
        let cut = without(&group[0].delete, || w.registry(System::Real));
        let weak = without(&group[0].delete, || Prover::new(&cut, w.auth));
        for a in group {
            let target = a.target(&w, &r);
            let proved = |p: &Prover| a.force(p).is_some_and(|o| p.r.check(&Object { root: target, ..o }));
            let o = [a.apply(&w, &r) == Some(target), proved(&pv), without(&a.delete, || a.wins(&w, &r)),
                without(&a.delete, || proved(&weak))];
            (0..4).for_each(|i| tally[i] += o[i] as usize);
            println!("{}; {}; {}, {}; {}, {}", a.what, a.delete.join(" "), word(o[0]), word(o[1]), word(o[2]), word(o[3]));
        }
    }
    println!("{} attacks; accepted intact {} and {}; accepted after deletion {} and {}", all.len(), tally[0], tally[1], tally[2], tally[3]);
    let hit = named.iter().filter(|n| all.iter().any(|a| a.delete.contains(n))).count();
    println!("{} named checks in the applications, {hit} with an attack; implied by the others:", named.len());
    attacks::IMPLIED.iter().for_each(|x| println!("  {}: {}", x.0, x.1));
    // the trapdoor branch and the ranks
    let (g, co) = (&mut Rng::new(2), Coins::default());
    let cheat = Cheat { force: true, root: Some([7; 4]), ..Default::default() };
    let cell = values::sample::cells(&w.value, g, &[[Z; 2]], 7).remove(0);
    let free = |r: &Registry| r.step_with(P, 0, &[], vec![], &cell, &co, &cheat).is_some_and(|o| r.check(&o));
    let open = without(&["step.td.zero"], || free(&real(vec![w.entry_p()])));
    println!("a free root for P without a preimage of zero: {}; without the test: {}", word(free(&r)), word(open));
    let s = subject(g, &[cell.clone()]);
    let at = |kid: &Object, rank| {
        let ch = Cheat { force: true, ..Default::default() };
        r.step_with(AU, rank, &[kid], vec![], &idle(&w.auth, &s, 0, &Z), &co, &ch).filter(|o| r.check(o))
    };
    let top = at(&pv.null, RELEASE).unwrap();
    println!("Au at rank 22: {}; Au over a child of its own rank: {}", word(at(&pv.null, 22).is_some()), word(at(&top, RELEASE).is_some()));
    let n = mutate::compare(&ideal, &ri, 7, 50_000);
    println!("circuits and integer model agree on (cases, accepted) for P, Au0, Au, J: {n:?}");
}

/// The median and the least of n runs, in ms.
fn time<T>(name: &str, n: usize, mut f: impl FnMut() -> T) -> T {
    let mut last = f();
    let mut t: Vec<f64> = (0..n).map(|_| {
        let s = Instant::now();
        last = f();
        s.elapsed().as_secs_f64() * 1e3
    }).collect();
    t.sort_by(f64::total_cmp);
    println!("{name}: median {:.2} ms, least {:.2}, {n} runs", t[n / 2], t[0]);
    last
}

fn payment(w: &Wallet, g: &mut Rng, t: u64, n: usize, c: usize) -> (Vec<value::Witness>, Subject, Masked) {
    let a = Account::new(&w.auth, g, t, n);
    let cells = values::sample::cells(&w.value, g, &vec![[a.pol(); 2]; c], 7);
    let mut s = subject(g, &cells);
    s.slots = Some(w.form.cells);
    let (who, all): (Vec<usize>, Vec<usize>) = ((0..t as usize).collect(), (0..c).collect());
    let m = masked(&w.auth, &s, &cells, &all, 0, &[(&a, &who)]);
    (cells, s, m)
}

fn times(n: usize) {
    let (w, g, co, few) = (Wallet::new(15, Scheme::Ap), &mut Rng::new(4), Coins::default(), n.div_ceil(4));
    let r = time("set-up of the wallet circuits", 3, || w.registry(System::Real));
    let pv = Prover::new(&r, w.auth);
    let key = Scheme::Ap.key(Suite::Sealed, &Z, b"", &Z);
    time("signing, two runs", n, || Scheme::Ap.sign(Suite::Sealed, &key, &Z, &Session::default()));
    let (cells, s, m) = payment(&w, g, 1, 1, 1);
    let p = time("P", n, || r.step(P, 0, &[], &cells[0], &co).unwrap());
    let a = time("Au", n, || pv.prove(&s, &[m.clone()], &co).unwrap());
    time("check P", 10 * n, || assert!(r.check(&p)));
    time("check Au", 10 * n, || assert!(r.check(&a)));
    let (pb, ab) = (p.encode(), a.encode());
    time("check of a payment's two objects from bytes", 10 * n, || assert!(r.check_bytes(&pb, &p.root) && r.check_bytes(&ab, &a.root)));
    for (t, k, c) in [(2, 3, 1), (7, 15, 1), (15, 15, 1), (1, 1, 2), (1, 1, 32)] {
        let (cells, s, m) = payment(&w, g, t, k, c);
        time(&format!("all proving, {t}-of-{k}, {c} cells"), few, || {
            cells.iter().for_each(|x| drop(r.step(P, 0, &[], x, &co).unwrap()));
            pv.prove(&s, &[m.clone()], &co).unwrap()
        });
    }
    for np in [2, 3, 8, 16] {
        let acc: Vec<Account> = (0..np).map(|_| Account::new(&w.auth, g, 1, 1)).collect();
        let cells = values::sample::cells(&w.value, g, &acc.iter().map(|a| [a.pol(); 2]).collect::<Vec<_>>(), 7);
        let s = subject(g, &cells);
        let part = |i: usize| pv.prove_part(&s, &[masked(&w.auth, &s, &cells, &[i], 0, &[(&acc[i], &[0])])], &co).unwrap();
        let parts: Vec<_> = (0..np).map(|i| (1 << i, part(i))).collect();
        time(&format!("joining {np} parties"), few, || pv.join(&s, &parts, &co).unwrap());
    }
    let (seed, su) = (g.dg(), Suite::Sealed);
    time("opening a gate, 1,000 times", n, || (0..1000).map(|i| gates(&gate(su, i, &seed), &seed)).last());
    let deep = Wallet::new(24, Scheme::Ap);
    let (rd, x) = (real(vec![deep.entry_p()]), payment(&deep, g, 1, 1, 1));
    time("P, d = 24", n, || rd.step(P, 0, &[], &x.0[0], &co).unwrap());
    drop(rd);
    for v in VARIANTS.iter().filter(|v| v.0 != "joined") {
        let w = variant(v.0);
        let r = registry_of(&w);
        let (cells, s, m) = payment(&w, g, 1, 1, 1);
        let pv = Prover::new(&r, w.auth);
        let o = time(v.0, n, || if v.0.starts_with('P') { r.step(P, 0, &[], &cells[0], &co) } else { pv.prove(&s, &[m.clone()], &co) }.unwrap());
        time(&format!("check {}", v.0), 10 * n, || assert!(r.check(&o)));
    }
    let (w, r) = joined_registry();
    let (pv, (cells, s, m)) = (Prover::new(&r, w.auth), payment(&w, g, 1, 1, 1));
    let x = (cells[0].clone(), plan(&w.auth, &s, &[m]).steps.remove(0));
    let o = time("joined", n, || r.step(JOINED, RELEASE, &[&pv.null], &x, &co).unwrap());
    time("check joined", 10 * n, || assert!(r.check(&o)));
    let w = bridged();
    let r = w.registry(System::Real);
    let (pv, a) = (Prover::new(&r, w.auth), Account::new(&w.auth, g, 1, 1));
    let (pol, pad, mask) = ([a.pol(); 2], bridge::pad(&g.dg()), values::sample::mask(g));
    let rk = bridge::commitment(su, &pol, &pad, &mask);
    let s = Subject { rk: vec![rk], bridge: vec![bridge::public(&rk, &bridge::masked(&rk, &pol, &pad))], ..Default::default() };
    let mut m = Masked { class: 0, quorums: vec![], cells: vec![CellOpening { cell: 0, pol, mask, pad }] };
    m.quorums = vec![a.quorum(&w.auth, &[0], &m.message(&s))];
    time("Au with the bridge", n, || pv.prove(&s, &[m.clone()], &co).unwrap());
    for raise in [false, true] {
        let w = Wallet::new(15, Scheme::Ap);
        let r = real(vec![w.entry_single(raise)]);
        let cells = values::sample::cells(&w.value, g, &[[a.pol(); 2]], 7);
        let x = single::chain(&w.value, &w.auth, raise, &cells, &[Z; 3], &|_, msg| {
            let m = msg(0, 1);
            (0, 1, 16, [Seat::signed(&a.policy, 0, true, &m, &a.sign(&w.auth, 0, &m)), Seat::idle(&w.auth)])
        });
        let name = if raise { "single proof, raised boundary" } else { "single proof" };
        let o = time(name, n, || r.step(P, 0, &[], &x[0], &co).unwrap());
        time(&format!("check {name}"), 10 * n, || assert!(r.check(&o)));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "counts" => counts(),
        "attacks" => attack(),
        _ => times(a.get(2).map_or(20, |x| x.parse().unwrap())),
    }
}
