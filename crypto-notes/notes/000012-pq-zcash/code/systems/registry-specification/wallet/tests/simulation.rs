use wallet::{net::*, world::*};
fn go(seed: u64, k: usize, snat: u64, builders: bool, mx: usize, n: u64) { let p = params(k, snat, [5, 3, 5, 7, 8]); let mut w = World::new(IdealB(p.clone(), mx), &p, 4, auth::TEST, seed); w.n.builders = builders; w.run(n, 35); w.drain();
    let c = w.n.sync_pruned(320).unwrap(); assert!(c.0.hash == w.n.ch.hash && c.1 > 10); let b = w.n.bodies.iter().flat_map(|b| b.iter());
    println!("seed {seed} k {k} snat {snat} builders {builders}: {:?}\n  multi-part {} ports {} queries {} private {} reused stamps {} window {} re-sign {} why {:?}", w.stat, b.clone().filter(|t| t.parts.len() > 1).count(), b.flat_map(|t| &t.parts).filter(|q| q.port.is_some()).count(), w.srv.asked.len(), w.srv.pir, w.n.reused, w.window, w.w.iter().map(|x| x.resign).sum::<usize>(), w.srv.why); }
#[test] fn native() { go(1, 4, 6, false, 8, 900) } #[test] fn certified() { go(2, 3, 1, true, 4, 900) } #[test] fn no_builders() { go(3, 3, 1, false, 4, 500) } #[test] fn small_parts() { go(4, 2, 2, true, 2, 600) }
#[test] fn mixed_parameters() { for s in 5..9 { go(s, 2 + s as usize % 3, [1, 2, 3, 6][s as usize % 4], s % 2 == 0, 4, 400) } }
