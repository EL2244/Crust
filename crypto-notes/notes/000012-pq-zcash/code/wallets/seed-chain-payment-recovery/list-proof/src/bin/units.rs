//! units RATE,UNITS[,JUNK,FAT] ...: proves the lists of generated units and checks them as a reader does.
//! Counts go to standard output and times to standard error.
use list_proof::{circuit::*, gadgets::*, lists::*, proofs::*};
use std::time::Instant;
fn main() {
    let clock = Instant::now();
    let s = Lists::new();
    eprintln!("set-up {:.1} s", clock.elapsed().as_secs_f64());
    for a in std::env::args().skip(1) {
        let a: Vec<f64> = a.split(',').map(|x| x.parse().unwrap()).collect();
        assert!(a.len() >= 2 && a[1] >= 1., "usage: units RATE,UNITS[,JUNK,FAT] ...");
        units(&s, a[0], a[1] as u32, *a.get(2).unwrap_or(&0.) as i32, *a.get(3).unwrap_or(&0.) as i32);
    }
}
fn units(s: &Lists, rate: f64, n: u32, junk: i32, fat: i32) {
    let mut t = [0.; 9];
    let mut timed = |i: usize, from: Instant| t[i] += from.elapsed().as_secs_f64();
    let (first, keys, mut sent, mut groups, mut bundles) = ([7; 4], Keys::new(), vec![], 0, 0);
    let mut lay = Layout::new(&first);
    for unit in 1088..1088 + n {
        let blocks = generate(unit, rate, junk, fat);
        let (roots, cuts, list) = serve(&keys, unit, &blocks);
        let from = Instant::now();
        let w = work(&blocks, &cuts);
        (groups, bundles) = (groups + cuts.len(), bundles + w.tiles.iter().map(|t| t.slots.len()).sum::<usize>());
        let phi = lay.add(w, |phi| tuple(unit, &roots, phi, &list).unwrap().0).unwrap();
        timed(0, from);
        sent.push((unit, roots, phi, list));
    }
    let (mut proofs, mut merges, kinds) = (vec![], 0, [COMMON, WIDE].map(|i| lay.leaves.iter().filter(|l| l.id == i).count()));
    for l in &lay.leaves {
        let from = Instant::now();
        proofs.push(s.leaf(l).unwrap());
        timed(1, from);
    }
    while proofs.len() > 1 {
        let from = Instant::now();
        let merged = s.merge(MERGE, &proofs.drain(..proofs.len().min(8)).collect::<Vec<_>>()).unwrap();
        proofs.insert(0, merged);
        merges += 1;
        timed(2, from);
    }
    let mut p = proofs.remove(0);
    for id in [DOWN, POOL] {
        let from = Instant::now();
        p = s.wrap(id, &p).unwrap();
        timed(id as usize - 1, from);
    }
    // a join as a server makes it for each new proof: here the second child is ignored
    let from = Instant::now();
    p = s.merge(JOIN, &[p]).unwrap();
    timed(5, from);
    let from = Instant::now();
    let p = s.wrap(SEAL, &p).unwrap().0;
    timed(6, from);
    let (words, keys) = ([&p.acc[..], &p.proof].concat(), Keys::new());
    let from = Instant::now();
    let own: Vec<_> = sent.iter().map(|(unit, roots, phi, list)| tuple(*unit, roots, phi, list).unwrap()).collect();
    timed(7, from);
    assert!(own.iter().zip(&sent).all(|(x, u)| flags_hold(&keys, u.0, &x.1)));
    let tuples: Vec<_> = own.iter().map(|x| x.0).collect();
    let from = Instant::now();
    let ok = (0..20).all(|_| s.check(&words, &first, n as u64, &first, &tuples, &[]));
    timed(8, from);
    // a reader of the first unit alone
    let further: Vec<_> = tuples[1..].iter().map(|x| hash(TUPLE, x)).collect();
    let alone = s.check(&words, &first, n as u64, &first, &tuples[..1], &further);
    let from = Instant::now();
    (0..20).for_each(|_| own.iter().for_each(|x| assert!(product(&x.1, &x.0[13..19]) == x.0[19..])));
    let per = from.elapsed().as_secs_f64() / 20. / groups as f64;
    let sections: Vec<&Section> = lay.leaves.iter().flat_map(|l| &l.sections).collect();
    let sum = |f: fn(&Section) -> usize| sections.iter().map(|s| f(s)).sum::<usize>();
    println!(
        "rate {rate}, junk {junk}, {n} units: {bundles} bundles, {groups} groups; {} tiles, {} pairs, {} wide steps, {} steps of the walk",
        sum(|s| s.tiles.len()), sum(|s| s.pairs.len()), sum(|s| s.wides.len()), sum(|s| s.walks.len())
    );
    println!(
        "  {} sections, {} common and {} wide leaves, {merges} merges; proof {} bytes; accepted {ok}, by a reader of one unit {alone}",
        sections.len(), kinds[0], kinds[1], 8 * words.len()
    );
    assert!(ok && alone);
    let leaves = lay.leaves.len() as f64;
    eprintln!(
        "seconds: opening and layout {:.3} a unit; leaf {:.3}; merge {:.3}; down {:.3}, pool {:.3}, join {:.3}, seal {:.3}",
        t[0] / n as f64,
        t[1] / leaves,
        t[2] / merges.max(1) as f64,
        t[3],
        t[4],
        t[5],
        t[6]
    );
    let shared = (t[0] + t[2] + t[1] / leaves * sections.len() as f64 / SECTIONS as f64) / n as f64;
    eprintln!(
        "a unit: {shared:.2} s with full leaves and before the last four steps; {:.2} s in this run, with all steps",
        t[..7].iter().sum::<f64>() / n as f64
    );
    eprintln!(
        "reader: tuple {:.2} ms a unit, of which the product {:.1} ns an excerpt; proof {:.1} ms",
        t[7] / n as f64 * 1e3,
        per * 1e9,
        t[8] * 50.
    );
}
