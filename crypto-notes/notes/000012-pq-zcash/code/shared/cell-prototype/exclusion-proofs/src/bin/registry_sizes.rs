//! registry_sizes: the circuits of the full-size tower with pruning on (five shard digits).
//! For each it prints its role, the number of its shape, the hash calls used and
//! the nonzero entries of its glue matrices, stored and with every copy written out.
use cell::{kit::SHAPE_SMALL, objects::Params, relation::setup, signature::Sigs};
use prover::circuit::*;
use stamp::*;

fn main() {
    let params = Params::new(1, false);
    let (cell, count) = setup(&params, &Sigs::new("ap"), &Shape::parse(SHAPE_SMALL));
    let cell_calls = count.hash;
    let tower = Tower::new_x(vec![vec![cell]], Profile::Throughput, Some(5));
    let ids = &tower.ids;
    let role = |i: usize| match i {
        _ if ids.groups[0].contains(&i) => "cell",
        _ if ids.wl.contains(&i) => "merge of 64 cells, with clearing",
        _ if ids.u.contains(&i) => "update",
        _ if i == ids.wm => "merge of 8 wide proofs",
        _ if i == ids.down => "step down",
        _ if i == ids.wrap => "wrap of the step down",
        _ if ids.pl.contains(&i) => "merge of 2 cells, with clearing",
        _ if i == ids.pm => "merge of 2 proofs",
        _ if ids.tl.contains(&i) => "block proof over one cell, with clearing",
        _ if i == ids.tm || i == ids.td => "block proof",
        _ if i == ids.deep => "further wrap",
        _ => "other",
    };
    let (mut stored, mut full) = (0, 0);
    println!("id shape calls/blocks stored written-out role");
    for (i, c) in tower.r.c.iter().enumerate() {
        let Some(c) = c else { continue };
        let entries = |m: &[Csr]| m.iter().map(|x| x.ent.len()).sum::<usize>();
        let (rep, top) = (entries(&c.rep), entries(&c.top));
        let all = (rep << c.kb) + top;
        let calls = if i == 1 { cell_calls } else { tower.r.n[i].hash };
        println!("{i} @{} {calls}/{} {} {all} {}", c.sh.dom, c.sh.cap(), rep + top, role(i));
        stored += rep + top;
        full += all;
    }
    println!("total stored {stored} written-out {full}");
}
