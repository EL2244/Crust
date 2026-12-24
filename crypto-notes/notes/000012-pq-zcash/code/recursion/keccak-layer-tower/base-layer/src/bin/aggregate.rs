//! aggregate PARAMS INNER..: compresses stored inner proofs with a tower. The proof is the statement tree, the table rounds' challenges and the layers.
//! aggregate PARAMS --tests INNER: drops transactions, and alters the list, the proof and the inner proof.
use base_layer::{circuit::*, front::*, world::*};
use stamp::{tree::Tree, Stamp};
use tower::{layer::Fault, measure, sha::sha256, tower::Tower};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 || a[2] == "--tests" && a.len() != 4 {
        eprintln!("usage: aggregate PARAMS INNER.. | aggregate PARAMS --tests INNER");
        std::process::exit(2);
    }
    let real = registry();
    let (t, base) = (&real.tower, BaseLayer::new(&real.tower));
    let bytes = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let digest = sha256(&bytes(&[&base.encode()[..], &t.r.key].concat()));
    let tw = Tower::over(&std::fs::read_to_string(&a[1]).unwrap(), &digest);
    let front = |root: &[u64; 4], seeds: &[u8]| {
        Some(Instance::new(&base, Grid::parse(tw.layers[0].p.str("grid")), base.public(t, root, seeds)?, digest))
    };
    let statement = |root: &[u64; 4], seeds: &[u8]| [bytes(&t.r.key), bytes(root), seeds.to_vec()].concat();
    let prove = |inner: &Stamp, hook: Hook| {
        let (w, root) = (base.witness(t, &inner.agg, &hook).unwrap(), &inner.agg.stmt);
        let (p, rep) = tw.prove(&statement(root, &w.seeds), &front(root, &w.seeds).unwrap(), &w.words, Fault::default());
        ([inner.tree.encode(), w.seeds, p].concat(), rep)
    };
    // 'active' lists the digests of the block's transactions
    let verify = |active: &[[u64; 4]], p: &[u8]| {
        (|| {
            let (tree, n) = Tree::decode(p, &mut |i| active.get(i).copied())?;
            let (seeds, root) = (p.get(n..n + base.seed_bytes())?, tree.root());
            Some(
                tree.active() == active
                    && tree.levels_ok(0)
                    && tw.verify(&statement(&root, seeds), &front(&root, seeds)?, &p[n + seeds.len()..]),
            )
        })()
        .unwrap_or(false)
    };
    let read = |f: &str| load(t, &std::fs::read(f).unwrap()).unwrap();
    if a[2] == "--tests" {
        let inner = read(&a[3]);
        let (all, proof, word) = (inner.active(), prove(&inner, Hook::default()).0, |ok| if ok { "accepted" } else { "refused" });
        println!("honest, {} transactions: {}", all.len(), word(verify(&all, &proof)));
        let drop: Vec<_> = all.iter().step_by(8).copied().collect();
        let cut = inner.project(|x| !drop.contains(x)).unwrap();
        let p = [&cut.tree.encode()[..], &proof[inner.tree.encode().len()..]].concat();
        println!("{} dropped, {} more bytes: {}", drop.len(), p.len() - proof.len(), word(verify(&cut.active(), &p)));
        let mut other = all.clone();
        other[0][0] ^= 1;
        println!("another list: {}", word(verify(&other, &proof)));
        let at: Vec<usize> = (0..8 * proof.len()).step_by(307).chain((0..8 * 1200).step_by(53)).collect();
        use rayon::prelude::*;
        println!(
            "flipped bits accepted: {} of {}",
            at.par_iter()
                .filter(|b| {
                    let mut p = proof.clone();
                    p[*b / 8] ^= 1 << (*b % 8);
                    verify(&all, &p)
                })
                .count(),
            at.len()
        );
        let mut bad = read(&a[3]);
        bad.agg.proof[1000] ^= 1;
        println!("tower over an altered inner proof: {}", word(verify(&all, &prove(&bad, Hook { force: true, ..Default::default() }).0)));
        return;
    }
    let sum: usize = a[2..]
        .iter()
        .map(|f| {
            let inner = read(f);
            measure::run(f.rsplit('/').next().unwrap(), || prove(&inner, Hook::default()), |p| verify(&inner.active(), p))
        })
        .sum();
    println!("mean {:.0} bytes", sum as f64 / (a.len() - 2) as f64);
}
