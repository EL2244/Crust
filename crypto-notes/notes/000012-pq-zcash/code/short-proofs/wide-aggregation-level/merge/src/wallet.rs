//! Wallet proofs come from the registry design's own prover; only their circuits are carried over.
use crate::{recursion::Agg, Stamp, Tower, Tree}; use prover::{circuit::*, field::F}; use rayon::prelude::*;
pub fn circuit(shape: &str, c: &narrow::circuit::Circuit) -> Circuit { assert!(c.reg.is_none() && c.alt.is_empty()); let m = |v: &[narrow::circuit::Csr]| v.iter().map(|m| Csr { ptr: m.ptr.clone(), ent: m.ent.iter().map(|e| (e.0, F(e.1 .0))).collect() }).collect();
    Circuit { kb: c.kb, tb: c.tb, rep: m(&c.rep), top: m(&c.top), vk: c.vk, id: c.id, ..Circuit::empty(&Shape::parse(shape)) } }
/// One hiding proof for each witness, under the tower's key and its number for the shape.
pub fn prove(t: &Tower, c: &narrow::circuit::Circuit, n: usize, wit: impl Fn(usize) -> narrow::circuit::Witness + Sync) -> Vec<Stamp> { let mut c = c.clone(); (c.vk, c.sh.dom) = (t.r.key, t.circuit(c.id as usize).sh.dom); let c = &c;
    (0..n).into_par_iter().map(|i| (0..8).find_map(|a| { let w = wit(i); let d = w.x[1..5].try_into().unwrap(); narrow::prove::prove(c, &c.vk, w, &[i as u64, a, 0, 0], false).map(|proof| stamp(c.id, d, proof)) }).unwrap()).collect() }
fn stamp(id: u64, stmt: base::Dg, proof: Vec<u64>) -> Stamp { Stamp { agg: Agg { proof, stmt, acc: vec![], id: id as usize, height: 0 }, tree: Tree::Leaf(stmt) } }
pub fn store(file: &str, v: &[Stamp]) { std::fs::write(file, base::bytes(&v.iter().flat_map(|s| [&[s.agg.proof.len() as u64, s.agg.id as u64][..], &s.agg.stmt, &s.agg.proof].concat()).collect::<Vec<_>>())).unwrap(); }
pub fn load(file: &str) -> Option<Vec<Stamp>> { let w = base::words(&std::fs::read(file).ok()?); let (mut r, mut v) = (&w[..], vec![]); while !r.is_empty() { let (h, t) = r.split_at_checked(6)?; let (p, t) = t.split_at_checked(h[0] as usize)?; v.push(stamp(h[1], h[2..].try_into().unwrap(), p.to_vec())); r = t; } Some(v) }
