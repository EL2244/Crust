//! Sizes of the circuits, of their verifiers and of the merges. Nothing here depends on randomness.
use hidden::{lineup::*, merge::Proof, system::*};

fn main() {
    for s in smalls() {
        println!("approval circuit {:?}: {:?}, nonzeros {}", s.schemes, s.counts[0], s.approval.nnz());
        let all = s.reg.table.nonzeros(2);
        println!("wrap: {:?}, nonzeros {}; gate variables {}, nonzeros under the gate {all}", s.counts[1], all - s.approval.nnz(), s.dims.vars());
    }
    for name in NAMES {
        let f = cell(name);
        let ci = &f.circuit;
        let calls: Vec<usize> = f.counts.iter().map(|c| c.hash).collect();
        let pieces: Vec<usize> = if ci.alt.is_empty() { vec![ci.nnz()] } else { ci.pieces().iter().map(|p| p.nnz()).collect() };
        println!("{name}: calls by member {calls:?}, room {}, nonzeros by piece {pieces:?} = {}", ci.sh.cap() - ci.sh.zb() - 1, pieces.iter().sum::<usize>());
        println!("  verifier {:?}", f.verify(&Proof::default()).1);
        if !name.ends_with("shared") {
            let (r, id, n) = f.merges(16, &shape(&format!("merge-{name}")));
            println!("  16-to-1 merge at index {id}: {n:?}, accumulator variables {}", r.node(id).dims.vars());
        }
    }
}
