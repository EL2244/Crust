//! From wallet proofs to the block proof: every step of the tower on real payments with two inputs and two outputs.
//! [PLAIN=1] [ONE=1] [SHAPE=..] [THIRD=1] [REPS=n] block_bench S|L PAYMENTS one|all
//! "one" registers only the (2,2) wallet circuit, "all" the twelve of the specification. THIRD adds the third wrap to the registry.
//! Times follow a bar and are medians.
use base::*;
use payment::{leaf::*, ledger::*, proofs::*, sample::*};
use stamp::*;
use std::time::Instant;

fn timed<T>(reps: usize, mut f: impl FnMut() -> T) -> (T, f64) {
    let mut v: Vec<(T, f64)> = (0..reps).map(|_| { let t = Instant::now(); let o = f(); (o, t.elapsed().as_secs_f64() * 1e3) }).collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1));
    v.swap_remove(reps / 2)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let env = |k: &str| std::env::var(k).ok();
    let ok = a.len() == 4 && ["S", "L"].contains(&&a[1][..]) && a[2].parse::<usize>().is_ok_and(|n| n >= 32) && ["one", "all"].contains(&&a[3][..]);
    assert!(ok, "usage: block_bench S|L PAYMENTS one|all, with at least 32 payments");
    let (scale, n, all, third) = (Scale::parse(&a[1]), a[2].parse::<usize>().unwrap(), a[3] == "all", env("THIRD").is_some());
    let reps = env("REPS").map_or(3, |s| s.parse().unwrap());
    let s = Sample::new(scale, Signing { plain: env("PLAIN").is_some(), one: env("ONE").is_some() }, 2, 2, n);
    let shape = env("SHAPE").unwrap_or(scale.geometries()[0].into());
    let groups = if all { all_classes(scale) } else { vec![(&shape[..], vec![Class { ins: 2, outs: 2, bus: false }])] };
    let (rl, t) = timed(1, || Real::new(&s.p, &groups, if third { Profile::ThirdWrap } else { Profile::Throughput }));
    let (tw, i) = (&rl.tower, &rl.tower.ids);
    let nnz: usize = tw.r.c.iter().flatten().map(|c| c.nnz()).sum();
    println!("registry: {} circuits, {nnz} stored matrix entries, accumulator {} B | setup {t:.0} ms", tw.r.c.iter().flatten().count(), 24 * tw.r.node[i.tm].as_ref().unwrap().1.len());
    let leaves = s.prove(&rl);

    // One step, its circuit, and the check of its stamp outside a circuit (proof and accumulator).
    let show = |name: &str, id: usize, ch: &[&Stamp], floor: u64| {
        let (o, tp) = timed(reps, || tw.step_from(id, ch, floor).unwrap());
        let (e, act) = (o.encode(), o.active());
        let (_, tv) = timed(2 * reps + 1, || assert!(tw.verify_bytes(&e, &act)));
        let (ci, c) = (tw.r.c[id].as_ref().unwrap(), &tw.r.n[id]);
        println!("{name}: level {}, calls {} of {}, bits {:.2}, {} B | prove {tp:.0} ms, check {tv:.1} ms", o.height(), c.hash, ci.sh.cap() - 1, ci.sh.bits(), e.len());
        o
    };
    let first: Vec<&Stamp> = leaves.iter().take(16).collect();
    let pair = show("small merge of 2 wallet proofs", i.pl[0], &first[..2], 1);
    let quad = show("small merge of 2 small merges", i.pm, &[&pair, &pair], 1);
    show("large merge of 8 small merges", i.wp, &[&quad; 8], 1);
    let mut m = show("large merge of 16 wallet proofs", i.wl[0], &first, 1);
    // Higher levels merge eight copies of one child, each cut down to its first 16 payments so that the map stays small.
    for _ in 2..=8 - third as u64 {
        let mut k = 0;
        let c = m.project(|_| { k += 1; k <= 16 }).unwrap();
        m = show("large merge of 8 large merges", i.wm, &[&c; 8], 1);
    }
    let w = show("wrap", i.wrap, &[&m], 9 - third as u64);
    if third { show("terminal wrap", i.td, &[&show("third wrap", i.deep, &[&w], 9)], 10); } else { show("terminal wrap", i.tm, &[&w], 10); }

    // The whole batch.
    let (root, t) = timed(reps, || tw.aggregate(leaves.clone()).unwrap());
    println!("{n} payments merged: level {}, {} B | {t:.0} ms, {:.1} ms per payment", root.height(), root.encode().len(), t / n as f64);
    let (f, t) = timed(reps, || tw.finalize(&root, third).unwrap());
    println!("block proof by {} wraps: {} B | {t:.0} ms", 2 + third as usize, f.encode().len());
    for cut in [0, n / 8] {
        let drop: std::collections::HashSet<Dg> = f.active().into_iter().step_by(8).take(cut).collect();
        let g = f.project(|d| !drop.contains(d)).unwrap();
        let (b, act) = (s.block(&leaves, &g), g.active());
        let e = &b.evidence[0].1;
        let (_, ts) = timed(2 * reps + 1, || assert!(tw.verify_bytes(e, &act)));
        let mut copies = vec![s.chain.clone(); 2 * reps + 1];
        let (_, tb) = timed(2 * reps + 1, || copies.pop().map(|mut c| { c.apply(&rl, &b).unwrap(); c }));
        let hashes = |b: &Block| count(|| s.chain.clone().apply(&rl, b).unwrap()).1;
        let empty = Block { txs: b.txs[..1].to_vec(), ..Default::default() };
        println!("  block of {} payments, {cut} cut: stamp {} B, of which map {} B, bodies {} B, {:.1} ledger hashes per part | check stamp {ts:.1} ms, apply block {tb:.1} ms",
            n - cut, e.len(), g.tree.encode().len(), b.txs[1..].iter().map(|x| x.len()).sum::<usize>(), (hashes(&b) - hashes(&empty)) as f64 / (n - cut) as f64);
    }
    let (one, t) = timed(reps, || tw.finalize(&leaves[0], third).unwrap());
    println!("block proof over one wallet proof: {} B | {t:.0} ms", one.encode().len());

    // What a validator refuses.
    let (e, act, mut r) = (f.encode(), f.active(), Rng::new(7));
    let flips = (0..200).filter(|_| { let mut x = e.clone(); let k = r.below(8 * e.len() as u64) as usize; x[k / 8] ^= 1 << (k % 8); tw.verify_bytes(&x, &act) }).count();
    let mut other = act.clone();
    other[n / 2][0] ^= 1;
    let mut block = s.block(&leaves, &f);
    block.txs.swap(1, 2);
    let mut bad = leaves[..16].to_vec();
    bad[5].agg.proof[1000] ^= 1;
    let got = [tw.verify_bytes(&e, &other), s.chain.clone().apply(&rl, &block).is_ok(), tw.aggregate(bad).is_some()];
    println!("accepted: {flips} of 200 flipped bits, another statement {}, parts out of order {}, a merge over a damaged wallet proof {}", got[0], got[1], got[2]);
    assert!(flips == 0 && got == [false; 3]);

    // A covering stamp for 32 blocks, each with a block proof and then also with an unmerged wallet proof.
    for extra in [0, 1] {
        let blocks: Vec<Vec<Stamp>> = (0..32).map(|j| [&[f.clone()], &leaves[j..j + extra]].concat()).collect();
        let (c, t) = timed(1, || tw.cover_blocks(&blocks).unwrap());
        let (e, roots) = (c.encode(), c.active());
        let (_, tv) = timed(2 * reps + 1, || assert!(tw.verify_cover(&e, &roots)));
        println!("covering stamp over {} stamps of 32 blocks: level {}, {} B, {} B per block, {} cuts | prove {t:.0} ms, check {tv:.1} ms", roots.len(), c.height(), e.len(), e.len() / 32, c.tree.cuts());
    }
}
