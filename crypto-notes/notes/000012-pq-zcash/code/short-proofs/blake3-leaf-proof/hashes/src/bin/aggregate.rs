use hashes::{circuit::*, hash::*, demo, prove::*, recursion::*};
use std::time::Instant;
/// aggregate LEAFSHAPE (id:child:two:ib:k:SHAPE)*   -- proves one node of each kind in order
fn main() { let a: Vec<String> = std::env::args().collect(); let ls = Shape::parse(&a[1]); let reps = if std::env::var("ONCE").is_ok() { 1 } else { 3 };
    let nodes: Vec<(usize, Node)> = a[2..].iter().map(|s| { let p: Vec<&str> = s.split(':').collect(); let n = |i: usize| p[i].parse::<usize>().unwrap(); (n(0), Node { child: n(1), two: n(2) == 1, ib: n(3), k: n(4), sh: Shape::parse(p[5]) }) }).collect();
    let n = (1 << ls.nb) - ls.zb() - 1; let mut c = Cx::new(Mode::Setup, &ls); demo(&mut c, n, 1); let r = registry(vec![(1, c.finish().1.unwrap())], nodes.clone()); let l = r.c[1].as_ref().unwrap();
    let mut have: Vec<Agg> = (0..3u64).map(|i| { let mut c = Cx::new(Mode::Witness, &ls); demo(&mut c, n, 9 + i); let w = c.finish().0; Agg { stmt: w.x[1..1 + DW].try_into().unwrap(), proof: prove(l, &l.vk, w, &[i; 4], false).unwrap(), acc: vec![], id: 1, height: 0 } }).collect();
    for (id, nd) in &nodes { for _ in 0..1 + (nd.two && nd.child + 1 == *id) as usize { let ok: Vec<&Agg> = have.iter().rev().filter(|a| a.id == nd.child || nd.two && a.id == nd.child + 1).collect(); let ch: Vec<&Agg> = (0..nd.k).map(|i| ok[i % ok.len()]).collect();
        let (mut b, mut v, mut o) = (1e9f64, 1e9f64, None); for i in 0..reps { let t = Instant::now(); o = aggregate(&r, *id, &ch, i + 1 == reps); b = b.min(t.elapsed().as_secs_f64()); } let o = o.unwrap();
        for _ in 0..5 { let t = Instant::now(); assert!(verify_agg(&r, &o, 8)); v = v.min(t.elapsed().as_secs_f64()); }
        println!("id {} k {} height {} prove {:.0} ms ({:.1}/child) verify {:.1} ms bytes {} +acc {} {:?} nnz {}", id, nd.k, o.height, b * 1e3, b * 1e3 / nd.k as f64, v * 1e3, o.proof.len() * 8, o.acc.len() * 8, r.n[*id], r.c[*id].as_ref().unwrap().m.iter().map(|m| m.ent.len()).sum::<usize>());
        let mut x = o.clone(); x.stmt[0] ^= 1; assert!(!verify_agg(&r, &x, 8)); let mut x = o.clone(); x.acc[5] ^= 1; assert!(!verify_agg(&r, &x, 8)); assert!(!verify_agg(&r, &o, o.height - 1));
        let mut x = ch[0].clone(); x.proof[300] ^= 1; let mut c2 = ch.clone(); c2[0] = &x; assert!(aggregate(&r, *id, &c2, false).is_none());
        for f in [|x: &mut Agg| x.id = 99, |x: &mut Agg| if x.acc.pop().is_none() { x.acc.push(0) }] { let mut x = ch[0].clone(); f(&mut x); let mut c2 = ch.clone(); c2[0] = &x; assert!(aggregate(&r, *id, &c2, false).is_none()); }
        have.push(o); } } }
