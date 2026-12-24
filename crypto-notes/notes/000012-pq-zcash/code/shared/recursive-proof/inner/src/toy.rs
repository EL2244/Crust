//! A toy chain of epoch trees, for tests and timings.
use crate::format::Format;
use crate::prove::prove_planted;
use crate::table::{Statement, Table};
use crate::tree::{nullifier, tree_hash, EpochTree, Quad, Read, POS_LEAF, POS_NODE};
use prover::hash::prg;

pub fn quads(seed: u64, n: usize) -> Vec<Quad> {
    prg(&[seed, 0, 0, 0], 0, 4 * n).chunks(4).map(|c| c.try_into().unwrap()).collect()
}
/// Epochs 0..n with up to `size` random values each, and the listed (epoch, value) pairs besides.
pub fn chain(pk: &Quad, n: u64, size: usize, extra: &[(u64, Quad)]) -> Vec<EpochTree> {
    let mut trees: Vec<EpochTree> = vec![];
    for e in 0..n {
        let mut v = quads(1000 + e, size * (e as usize % 5) / 4);
        v.extend(extra.iter().filter(|x| x.0 == e).map(|x| x.1));
        trees.push(EpochTree::new(pk, e, v, trees.last().map_or([0; 4], |t| t.record)));
    }
    trees
}
/// Reads around value(epoch), from the newest epoch down to lo. None if a value is in its tree.
pub fn reads(trees: &[EpochTree], lo: u64, value: impl Fn(u64) -> Quad) -> Option<Vec<Read>> {
    trees[lo as usize..].iter().rev().map(|t| t.read(&value(t.epoch))).collect()
}
/// A table with up to four runs of n reads each, on paths of the given depth with random siblings.
pub fn deep_table(f: &Format, runs: usize, n: u64, depth: usize) -> Table {
    assert!(runs <= 4);
    let keys = quads(7, runs);
    let value = |j: usize, e: u64| if f.service_kind() { quads(8 + e, 4)[j] } else { nullifier(&keys[j], e) };
    let (mut prev, mut all) = ([0; 4], vec![vec![]; runs]);
    for e in 0..n {
        let mut top: [Quad; 4] = quads(e << 8, 4).try_into().unwrap();
        for j in 0..runs {
            let rnd = quads(e << 8 | 1 + j as u64, 4 * depth + 1);
            let leaf = rnd[4 * depth][0] & ((1 << (2 * depth - 2)) - 1) | (j as u64) << (2 * depth - 2);
            let mut q: Vec<[Quad; 4]> = rnd.chunks_exact(4).map(|c| c.try_into().unwrap()).collect();
            q[0][0][3] = value(j, e)[3] / 2;
            q[0][1][3] = q[0][0][3] | 1 << 63;
            for h in 0..depth {
                let y = tree_hash(&f.pk, q[h].as_flattened().try_into().unwrap(), if h == 0 { POS_LEAF } else { POS_NODE });
                (if h + 1 < depth { &mut q[h + 1] } else { &mut top })[(leaf >> (2 * h) & 3) as usize] = y;
            }
            all[j].push(Read { epoch: e, prev, leaf, at: 0, quads: q });
        }
        all.iter_mut().for_each(|r| r.last_mut().unwrap().quads.push(top));
        prev = all[0].last().unwrap().record();
    }
    let mut t = Table::new(f, prev);
    for (j, r) in all.iter_mut().enumerate() {
        r.reverse();
        if f.kind == crate::Kind::List {
            t.list_run(f, j, keys[j], &r.iter().map(|x| value(j, x.epoch)).collect::<Vec<_>>(), r);
        } else if f.service_kind() {
            t.service_run(f, j, &r.iter().map(|x| value(j, x.epoch)).collect::<Vec<_>>(), r);
        } else {
            t.key_run(f, j, keys[j], r);
        }
    }
    t
}
/// An honest proof, and then proofs that a cheating prover makes against one check of the verifier each.
pub fn forgeries(f: &Format) -> Vec<(String, Statement, Vec<u64>)> {
    let good = deep_table(f, 2, 20, 5);
    let mut bad = good.clone();
    bad.statement.ports[1].lo += 1;
    let mut o = vec![];
    let mut add = |what: &str, f: &Format, t: &Table, fault, solve| {
        o.push((what.to_string(), t.statement.clone(), prove_planted(f, t, fault, solve).unwrap()));
    };
    add("honest", f, &good, 0, false);
    add("a false statement", f, &bad, 0, false);
    add("a false statement, with w solved for", f, &bad, 0, true);
    add("other values s with the same w", f, &good, 1, false);
    add("another folded polynomial with the same claim", f, &good, 2, false);
    add("a false value outside the domain", f, &good, 3, false);
    add("another last polynomial with the same claim", f, &good, 4, false);
    add("other points opened", f, &good, 5, false);
    add("a mask that is too wide", f, &good, 13, false);
    for l in 0..f.levels.len() {
        let mut g = f.clone(); // it keeps the start string
        g.levels[l].g = 0;
        add(&format!("no grinding at the points of level {l}"), &g, &good, 0, false);
    }
    if f.grind.0 > 0 {
        add("no grinding at the values s", f, &good, 11, false);
        add("no grinding at the folds", f, &good, 12, false);
    }
    let honest = o[0].clone();
    let mut edit = |what: &str, g: &dyn Fn(&mut Vec<u64>)| {
        o.push((what.to_string(), honest.1.clone(), honest.2.clone()));
        g(&mut o.last_mut().unwrap().2);
    };
    let tail = 6 * f.m(f.levels.len() - 1);
    edit("another sibling on a path", &|p| *p.iter_mut().rev().nth(tail).unwrap() ^= 1);
    edit("another last message", &|p| *p.last_mut().unwrap() ^= 1);
    o
}
