//! The time in which the reference verifier checks an inner proof of each size, on one thread. Each cell, named
//! T-of-N, fills one inner proof with this crate's prover, which it drops before the check.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../registry/examples/support/cost.rs"]
mod cost;
#[path = "../../reference/tests/common/mod.rs"]
mod reference;

use aggregate::two_layer::{Prover, check_signature, register};
use aggregate_reference::inner::check_inner;
use common::*;

/// The header of n keys, and an inner proof for t of them on the text.
fn proved(t: usize, n: usize, body: &Text) -> (Vec<u8>, Vec<u8>) {
    let (keys, at) = (signers(0, n), indices(t, n));
    let listed = register(&list(&keys), drawn(), &Threads).unwrap();
    let checked = spread(t, |j| {
        let signature = keys[at[j]].sign(&body.ctx, &body.body);
        check_signature(&listed, &message(body), at[j] as u32, &signature).unwrap()
    });
    (listed.header().to_bytes(), Prover::new(&listed, threads()).unwrap().prove_inner(&checked).unwrap())
}

fn main() {
    cost::each(&["192-of-256", "960-of-1024", "4032-of-4032"], "checks on one thread", |cell| {
        let (t, n) = cell.split_once("-of-").unwrap();
        let (header, proof) = proved(t.parse().unwrap(), n.parse().unwrap(), &text(&[0x5e; 32]));
        let (list, message) = (reference::opened(&header).unwrap(), reference::signed());
        let pairs: Vec<(usize, &[u8])> = (0..list.keys()).map(|i| (i, &message[..])).collect();
        let (nu, system) = (list.class().nu, list.class().bytes[0]);
        let tables = reference::inner_tables(nu, system);
        let check = |_| check_inner(&list, &pairs, &proof, &tables).unwrap();
        let covered = cost::report(&format!("check_inner, 2^{nu} slots"), cost::runs(), check);
        println!("    {} bytes cover {} keys", proof.len(), covered.len())
    })
}
