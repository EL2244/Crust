//! The circuit file, read back by the independent analyser and evaluator of wirecheck: which words are free, and which of those can change without failing a check.
mod common; use common::*;
use onecell::layout::*; use rayon::prelude::*; use std::collections::*; use wirecheck::{self as wc, Def};
fn rows(f: &[u64]) -> Vec<wc::Row> { let mut o = 8; let mut m: Vec<Vec<wc::Lc>> = (0..64).map(|_| { let (n, e) = (f[o] as usize, f[o + 1] as usize); let (p, x) = (&f[o + 2..o + 2 + n], &f[o + 2 + n..]); o += 2 + n + 4 * e;
        (0..n).map(|r| (if r > 0 { p[r - 1] } else { 0 }..p[r]).map(|i| { let y = &x[4 * i as usize..]; (y[0] as u32, [y[1], y[2], y[3]]) }).collect()).collect() }).collect(); assert_eq!(o, f.len()); let mut rs = vec![];
    for s in 0..32 { let x: Vec<wc::Lc> = m[s].iter().flat_map(|r| (0..1 << f[4]).map(move |y| r.iter().map(|e| (e.0 + if e.0 as u64 >> 8 >= f[5] { y << 8 } else { 0 }, e.1)).collect())).collect(); m[s] = [x, std::mem::take(&mut m[32 + s])].concat(); }
    for i in 0..m[0].len() { let mut g = |s: usize| std::mem::take(&mut m[s][i]); rs.push(wc::Row { p: vec![(g(0), g(1))], c: g(2) }); } for l in std::mem::take(&mut m[3]) { rs.push(wc::Row { p: vec![], c: l }); }
    for i in 0..m[8].len() { let mut g = |s: usize| std::mem::take(&mut m[s][i]); rs.push(wc::Row { p: (0..8).map(|k| (g(16 + k), g(24 + k))).collect(), c: g(8) }); } rs }
#[test] fn free_words() { let l = Layout::new(&Params::new(4), 1536); let g = wc::analyse(rows(&l.file()), &l.order, 168, 0, 1536, 200); assert_eq!(g.err, Vec::<String>::new());
    let kind = |c: u32| if (168..180).contains(&(c & 255)) { "hash input" } else if g.boo[c as usize] { "bit" } else { "other" }; let free: Vec<u32> = l.order.iter().copied().filter(|c| g.def[*c as usize] == Def::Free).collect();
    let sq: HashSet<u32> = g.rows.iter().filter(|r| r.p.len() == 1 && r.p[0].0 == r.p[0].1).flat_map(|r| r.c.iter().map(|e| e.0)).collect(); // a row that squares three words fixes its middle output only together with the last
    let mut n = BTreeMap::new(); for &c in &free { *n.entry(if kind(c) != "bit" && sq.contains(&c) { "square" } else { kind(c) }).or_insert(0) += 1; } println!("{} words in use, free: {n:?}, {} checks", l.order.len(), g.chk.len()); for (k, v) in &g.tabs { println!("  {v} calls: {k}"); }
    // three cells under a 4-of-5 account, with real inputs
    let q = Party::new(1, 4, 5); let a = &q.acct; let (ch, h) = start(&mut Rng::new(1), &[a; 6], &[]); let p: Vec<Plan> = (0..6).map(|i| act(a, Some(h[i]), a, if i == 0 { K - 13 * FEE_UNIT } else { K })).collect();
    let mut d = draft(&mut Rng::new(2), &ch, &FD, H, Tx::default(), &p, &[3], 2, 64); d.approve(&ch, 4, 0, 0, &q.all(), &Z).unwrap();
    for (i, w) in d.wits.iter().enumerate() { let mut t = vec![0; 1536 * WORDS]; assert_eq!(l.witness(w, &mut t, &mut vec![]), Some(item(&FD, &w.fact.digest()))); let at = |c: u32| t[(c >> 8) as usize * WORDS + (c & 255) as usize - 166];
        // every block meets the constraints of one call, one selection and one addition
        assert!(t.par_chunks(WORDS).all(|b| { let (mut z, mut x) = ([0; 256], [[0; 192]; 2]); z[166..200].copy_from_slice(b); let [u, v] = &mut x; prover::block::trace(&mut z, u, v); z[166..200] == *b && prover::block::check(&z) }));
        let (v, r) = g.run(at); assert!(r.iter().all(|x| *x == 0) && l.order.iter().all(|c| v[*c as usize] == at(*c)));
        let loose: Vec<u32> = free.par_iter().copied().filter(|f| [1, 1 << 40].iter().take(if g.boo[*f as usize] { 1 } else { 2 }).any(|m| { let (u, r) = g.run(|c| at(c) ^ if c == *f { *m } else { 0 }); r.iter().all(|x| *x == 0) && u[168..176] == v[168..176] })).collect();
        let mut b = BTreeMap::new(); for c in &loose { *b.entry(if kind(*c) == "hash input" { format!("call {}", c >> 8) } else { kind(*c).into() }).or_insert(0) += 1; } println!("cell {i} of 3: {} words can change alone: {b:?}", loose.len()); } }
