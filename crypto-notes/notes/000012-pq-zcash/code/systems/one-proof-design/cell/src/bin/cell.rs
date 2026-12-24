//! cell counts | cell circuit R BLOCKS FILE | cell time REPS
//! R is the number of signature checks, or value or authority for the two halves of a split cell
//! cell bulk R BLOCKS SEED TOTAL FD MINTS FIRST N WITNESSES ITEMS TXS : payments FIRST..FIRST+N of TOTAL under one anchor; MINTS caches the first notes
//! cell apply SEED TOTAL FD MINTS TXS ITEMS : decodes the transactions and applies them as one block, without its proof
use onecell::{bulk::*, layout::*, relation::*, tx::*};
use prover::hash::by;
use rayon::prelude::*;
use std::{io::Write, time::Instant};
fn hex(s: &str) -> [u64; 4] { base::words(&(0..32).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<_>>()).try_into().unwrap() }
fn main() { let a: Vec<String> = std::env::args().collect(); let n = |i: usize| a[i].parse::<usize>().unwrap();
    match a[1].as_str() {
        "counts" => for (r, b, part) in [(4, 1536, Part::Whole), (16, 5760, Part::Whole), (0, 192, Part::Value), (4, 1424, Part::Authority)] { let l = Layout::new(&Params { part, ..Params::new(r) }, b); let e = l.rows.iter().flatten().flatten().map(|r| r.len()).sum::<usize>();
            println!("{part:?}, {r} checks: {} hash calls, {} adders, {} blocks of {WORDS} words ({} words spare, and {} in each copy), {} sums of products, {} products, {} linear rows, {} entries in the file", l.n.hash, l.n.alu, b, l.spare[0], l.spare[1], l.count(8), l.count(0), l.count(3), e); }
        "circuit" => std::fs::write(&a[4], base::bytes(&Layout::new(&params(&a[2]), n(3)).file())).unwrap(),
        "bulk" => { let w = World::cached(&params(&a[2]), n(3), n(4) as u64, n(5), hex(&a[6]), Some(&a[7])); let mut f = [10, 11, 12].map(|i| std::io::BufWriter::new(std::fs::File::create(&a[i]).unwrap())); let end = n(8) + n(9); assert!(end <= n(5));
            for lo in (n(8)..end).step_by(64) { let v: Vec<_> = (lo..end.min(lo + 64)).into_par_iter().map(|i| { let d = w.payment(i); let mut o = vec![0; n(3) * WORDS]; let it = w.lay.witness(&d.wits[0], &mut o, &mut vec![]).unwrap(); assert_eq!(it, w.item(&d.tx)); (o, it, d.tx.encode()) }).collect();
                for (o, it, t) in v { f[0].write_all(by(&o)).unwrap(); f[1].write_all(by(&it)).unwrap(); f[2].write_all(&t).unwrap(); } } }
        "apply" => { let mut w = World::cached(&params("value"), 192, n(2) as u64, n(3), hex(&a[4]), Some(&a[5])); let b = std::fs::read(&a[6]).unwrap(); let (mut p, mut t, mut it) = (&b[..], vec![], vec![]);
            let t0 = Instant::now(); while !p.is_empty() { t.push(Tx::decode(&mut p, ENVELOPE).expect("encoding")); } let r = w.chain.apply(&w.fd, &t, &[], |i| { it = i.concat(); true }); let ms = t0.elapsed().as_secs_f64() * 1e3;
            std::fs::write(&a[7], by(&it)).unwrap(); println!("{} transactions, {} bytes: {r:?}, {ms:.2} ms on one core", t.len(), b.len()); }
        _ => { let w = World::new(4, 1536, 1, n(2), [1; 4]); let (mut t, mut o, mut b) = ([vec![], vec![], vec![], vec![]], vec![0; 1536 * WORDS], vec![]);
            for i in 0..n(2) { let t0 = Instant::now(); let mut d = w.draft(i); let t1 = Instant::now(); w.approve(i, &mut d); let t2 = Instant::now(); w.lay.witness(&d.wits[0], &mut o, &mut b).unwrap(); let t3 = Instant::now(); w.chain.items(&w.fd, &d.tx).unwrap();
                for (k, x) in [t1 - t0, t2 - t1, t3 - t2, t3.elapsed()].iter().enumerate() { t[k].push(x.as_secs_f64() * 1e3); } }
            for (k, s) in ["build", "approve and sign", "witness", "item from the transaction"].iter().enumerate() { t[k].sort_by(f64::total_cmp); println!("{s}: least {:.3} ms, median {:.3} ms", t[k][0], t[k][n(2) / 2]); } } } }
