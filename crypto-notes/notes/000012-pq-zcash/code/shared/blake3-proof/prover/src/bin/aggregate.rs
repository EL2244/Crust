use prover::{circuit::*, hash::*, prove::*, recursion::*};
use std::time::Instant;
fn demo(c: &mut Cx, n: usize, s: u64) { let mut acc = c.digest(&[s, 2, 3, 4]); let z = c.ck(0);
    for i in 0..n { let p = (acc[0].v() % 3) as usize; let e1 = c.bit(p == 1); let e2 = c.bit(p == 2); c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i as u64)); acc = c.node(&t, &acc, &e1, &e2, [&[i as u64, s, 1, 2], &[9, 9, s, i as u64]]); }
    for i in 0..4 { c.public(1 + i, &acc[i]); } }
/// aggregate LEAFSHAPE (id:child:two:ib:k:SHAPE)*   -- proves one node of each kind in order
fn main() { let a: Vec<String> = std::env::args().collect(); let ls = Shape::parse(&a[1]); let reps = if std::env::var("ONCE").is_ok() { 1 } else { 5 };
    let nodes: Vec<(usize, Node)> = a[2..].iter().map(|s| { let p: Vec<&str> = s.split(':').collect(); let n = |i: usize| p[i].parse::<usize>().unwrap(); (n(0), Node { child: n(1), two: n(2) == 1, ib: n(3), k: n(4), sh: Shape::parse(p[5]) }) }).collect();
    let n = ls.cap() - ls.zb() - 1; let mut c = Cx::new(Mode::Setup, &ls); demo(&mut c, n, 1); let r = registry(vec![(1, c.finish().1.unwrap())], nodes.clone()); let l = r.c[1].as_ref().unwrap();
    let mut have: Vec<Agg> = (0..3u64).map(|i| { let mut c = Cx::new(Mode::Witness, &ls); demo(&mut c, n, 9 + i); let w = c.finish().0; Agg { stmt: w.x[1..5].try_into().unwrap(), proof: prove(l, &l.vk, w, &[i; 4], false).unwrap(), acc: vec![], id: 1, height: 0 } }).collect();
    for (id, nd) in &nodes { for _ in 0..1 + (nd.two && nd.child + 1 == *id) as usize { let ok: Vec<&Agg> = have.iter().rev().filter(|a| a.id == nd.child || nd.two && a.id == nd.child + 1).collect(); let ch: Vec<&Agg> = (0..nd.k).map(|i| ok[i % ok.len()]).collect();
        let (mut b, mut v, mut o) = (0f64, 1e9f64, None); for i in 0..reps { let t = Instant::now(); o = aggregate(&r, *id, &ch, i + 1 == reps); if i > 0 || reps == 1 { b += t.elapsed().as_secs_f64() / (reps - 1).max(1) as f64; } } let o = o.unwrap();
        for _ in 0..5 { let t = Instant::now(); assert!(verify_agg(&r, &o, 8)); v = v.min(t.elapsed().as_secs_f64()); }
        println!("bits {:.2} id {} k {} height {} prove {:.0} ms ({:.1}/child) verify {:.1} ms bytes {} +acc {} {:?} nnz {}", nd.sh.bits(), id, nd.k, o.height, b * 1e3, b * 1e3 / nd.k as f64, v * 1e3, o.proof.len() * 8, o.acc.len() * 8, r.n[*id], r.c[*id].as_ref().unwrap().nnz());
        let mut x = o.clone(); x.stmt[0] ^= 1; assert!(!verify_agg(&r, &x, 8)); let mut x = o.clone(); x.acc[5] ^= 1; assert!(!verify_agg(&r, &x, 8)); assert!(!verify_agg(&r, &o, o.height - 1));
        let mut x = ch[0].clone(); x.proof[300] ^= 1; let mut c2 = ch.clone(); c2[0] = &x; assert!(aggregate(&r, *id, &c2, false).is_none());
        have.push(o); } } }
