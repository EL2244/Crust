//! Prints the least of several times on one core, in milliseconds: ring proofs, and steps and checks with and without ring tables.
use prover::{node::*, rings::*};
use ring_proofs::{demo::*, leaves::*};
use std::time::Instant;
fn ms<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut best = (f64::MAX, None);
    for _ in 0..n {
        let t = Instant::now();
        let r = f();
        best = (best.0.min(t.elapsed().as_secs_f64() * 1e3), Some(r));
    }
    (best.0, best.1.unwrap())
}
/// A merge of two, a step on one child, a wide merge of 64 different proofs, a seal, and Check of a masked proof and of a seal.
/// The systems take turns.
fn ordinary(systems: [&System; 3]) -> [[f64; 6]; 3] {
    let go = |sys, id, kids: &[&Object]| step(sys, id, kids, &[1; 4]).unwrap();
    let kids = systems.map(|s| {
        let a = go(s, 5, &[]);
        (0..64).map(|_| go(s, 7, &[&a])).collect::<Vec<_>>()
    });
    let mut best = [[f64::MAX; 6]; 3];
    for turn in 0..12 {
        for ((s, k), best) in systems.iter().zip(&kids).zip(&mut best) {
            let (merge, m) = ms(1, || go(s, 6, &[&k[0], &k[1]]));
            let (one, r) = ms(1, || go(s, 7, &[&m]));
            let wide = if turn % 3 == 0 { ms(2, || go(s, 16, &k.iter().collect::<Vec<_>>())).0 } else { f64::MAX };
            let (seal, z) = ms(1, || go(s, 65, &[&r]));
            let t = [merge, one, wide, seal, ms(10, || assert!(s.check(&r))).0, ms(10, || assert!(s.check(&z))).0];
            best.iter_mut().zip(t).for_each(|(b, t)| *b = b.min(t));
        }
    }
    best
}
fn main() {
    prover::keep_memory();
    let d = Demo::new(true, false);
    let pay: Vec<_> = (0..16).map(|i| d.payment(i)).collect();
    let a = d.step(7, &[&d.step(5, &[], &[1; 4]).unwrap()], &[]).unwrap();
    for n in [1, 2] {
        let (t, l) = ms(9, || d.prove_link(&Data::links(&d.link, &pay[0].0[..n].iter().collect::<Vec<_>>())).unwrap());
        println!("{n} links: prove {t:.0}, verify {:.1}", ms(9, || assert!(verify(&d.sys, &l))).0);
        if n == 2 {
            println!("  the step above it {:.0}", ms(9, || d.step(LINK_STEP, &[&a, &l], &[]).unwrap()).0);
        }
    }
    for n in [1, 2, 4, 32] {
        let rows: Vec<&Signed> = pay.iter().flat_map(|p| &p.1).take(n).collect();
        let (t, r) = ms(5, || d.prove_rows(&Data::rows(&d.row, &rows)).unwrap());
        println!("{n} rows: prove {t:.0}, verify {:.1}", ms(9, || assert!(verify(&d.sys, &r))).0);
        if let Some(x) = ROWS.iter().find(|x| x.0 == n) {
            println!("  the step above it {:.0}", ms(9, || d.step(x.2, &[&a, &r][(n == 32) as usize..], &[]).unwrap()).0);
        }
    }
    let p = prover::field::elems(&a.acc);
    for (name, q) in ["link", "row"].iter().zip(&d.sys.regions) {
        println!("evaluating the {name} table {:.1}", ms(50, || value(q, &at_point(&q.ring(0, 0), &p))).0);
    }
    let master = ms(50, || assert!(d.sys.frames.check_master(&d.sys.key, &a, &mut *d.sys.checker()))).0;
    println!("check of a masked proof in this system, but for the ring tables {master:.1}");
    let [old, new, split] = ordinary([&baseline(), &d.sys, &Demo::new(true, true).sys]);
    for (i, name) in
        ["merge of two", "step on one child", "wide merge of 64", "seal", "check of a masked proof", "check of a seal"]
            .iter()
            .enumerate()
    {
        println!(
            "{name}: {:.1} without ring tables, {:.1} with ({:.2} times), {:.1} split",
            old[i],
            new[i],
            new[i] / old[i],
            split[i]
        );
    }
}
