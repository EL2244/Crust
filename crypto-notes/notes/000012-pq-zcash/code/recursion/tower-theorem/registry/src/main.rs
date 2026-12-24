//! Sizes of a full registry of the prototype: for each circuit its proof parameters, the hash calls and
//! field multiplications of its verifier, and the nonzero entries of its matrices, written out in full.
use payment::{proofs::Real, sample::{all_classes, params, Scale, Signing}};
use prover::{block::mats, circuit::*, verify::verify};
use stamp::{recursion::proof_len, *};

fn shape(s: &Shape) -> String {
    let levels: Vec<String> = s.lv.iter().map(|l| format!("{},{},{},{}", l.k, l.d, l.t, l.g)).collect();
    format!("{},{},{},{},{},{},{},{}", s.nb, s.rows, s.lanes, s.zk as u8, s.ns, s.bin, s.nfin, levels.join(","))
}

/// A repeated subcircuit is stored once, and stands for 2^kb copies.
fn entries(c: &Circuit) -> usize {
    let count = |m: &[Csr]| m.iter().map(|x| x.ent.len()).sum::<usize>();
    (count(&c.rep) << c.kb) + count(&c.top)
}

fn main() {
    // The twelve wallet circuits at scale L, in one geometry for each number of inputs.
    let tower = Real::new(&params(Scale::L, Signing::default()), &all_classes(Scale::L), Profile::Throughput).tower;
    println!("id kind children shape calls multiplications entries");
    println!("0 block 0 - 0 0 {}", mats().col.iter().map(|c| c.len()).sum::<usize>());
    for (id, c) in tower.r.c.iter().enumerate() {
        let Some(c) = c else { continue };
        let children = tower.r.node[id].as_ref().map_or(0, |n| n.0.k);
        // The verifier's sequence of operations does not depend on the proof.
        let n = verify(c, &[1, 0, 0, 0, 0, id as u64, 0, 0], &vec![1; proof_len(c).1]).1;
        let kind = if children == 0 { "wallet" } else { "merge" };
        // A gate of the dot-product lane stands for eight products.
        println!("{id} {kind} {children} {} {} {} {}", shape(&c.sh), n.hash, n.mul + 8 * n.dot, entries(c));
    }
}
