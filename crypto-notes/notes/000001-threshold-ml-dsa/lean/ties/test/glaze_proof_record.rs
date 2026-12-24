//! Writes statements, witnesses, what the prover gives and the verdicts of verify, for GlazeProofRun.lean.
//! glaze-proof-run.sh copies it into the tests of the crate glaze-proof for one run.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::proof::{Cheat, prove_cheating};
use glaze_proof::{Fp, Params, Statement, block_commit, leaf, leaf_digest, prove, verify};
use std::fmt::Write;

fn line(out: &mut String, name: &str, bytes: impl IntoIterator<Item = u8>) {
    let hex: String = bytes.into_iter().map(|b| format!("{b:02x}")).collect();
    writeln!(out, "{name} = {hex}").unwrap();
}

fn elements(v: &[Fp]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_bytes()).collect()
}

fn case(out: &mut String, p: &Params, st: &Statement, proof: &[u8]) {
    line(out, "sent", elements(&[st.sent]));
    line(out, "proof", proof.to_vec());
    line(out, "verdict", [verify(p, st, proof).map_or_else(|e| 1 + e as u8, |_| 0)]);
}

#[test]
fn record() {
    let mut out = String::new();
    for (p, seed) in [(Params::level192(), 1), (Params::level228(), 2)] {
        let w = World::exact(p, seed);
        let st = w.statement();
        let numbers = [p.lambda as usize, p.hash_bytes, p.salt_bytes, p.lp, p.rho, p.queries, p.eta];
        line(&mut out, "level", numbers.map(|x| x as u8));
        line(&mut out, "challenge", w.challenge.map(|x| x as u8));
        line(&mut out, "rotation", w.rotation.iter().flat_map(|x| x.to_le_bytes()));
        line(&mut out, "shifts", w.shifts);
        line(&mut out, "low", w.low.iter().flat_map(|x| x.to_le_bytes()));
        line(&mut out, "high", w.high.iter().flat_map(|x| x.to_le_bytes()));
        line(&mut out, "link challenge", elements(&w.link_challenge));
        line(&mut out, "links", elements(&w.links));
        line(&mut out, "numbers", [w.b_scaled, w.half_b2.to_u64(), w.multiplier].map(u64::to_le_bytes).concat());
        line(&mut out, "context", w.context.clone());
        line(&mut out, "block", w.block);
        line(&mut out, "opened", elements(&w.opened));
        line(&mut out, "leaf", leaf_digest(&p, &w.context, 5, &w.opened, &vec![9; p.salt_bytes]));
        let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
        line(&mut out, "a", w.pre.a.iter().flat_map(|x| x.to_le_bytes()));
        line(&mut out, "kappa", w.pre.kappa.iter().flat_map(|x| x.to_le_bytes()));
        line(&mut out, "indices", [w.pre.index, w.pre.index_top]);
        line(&mut out, "shares", [elements(&[w.pre.e]), elements(&w.pre.mu)].concat());
        line(&mut out, "radius", w.radius.to_le_bytes());
        line(&mut out, "block seed", w.block_seed);
        line(&mut out, "seed", w.seed);
        line(&mut out, "values", elements(&leaf(&p, &w.context, &w.block_seed, &w.pre).unwrap()));
        line(&mut out, "commitment", block_commit(&p, &w.context, &w.block_seed, &w.pre.kappa).unwrap());
        line(&mut out, "sent", elements(&[st.sent]));
        line(&mut out, "proved", proof.clone());
        case(&mut out, &p, &st, &proof);
        case(&mut out, &p, &st, &proof[1..]);
        for at in [0, 12_000, proof.len() - 1] {
            let mut other = proof.clone();
            other[at] ^= 1;
            case(&mut out, &p, &st, &other);
        }
        let lie = Statement { sent: st.sent + Fp::new(1 << 33), ..st };
        let cheat = Cheat { sent_for_witness: Some(st.sent), ..Default::default() };
        case(&mut out, &p, &lie, &prove_cheating(&p, &lie, &w.pre, w.radius, &w.block_seed, &w.seed, &cheat).unwrap());
    }
    std::fs::write(std::env::var("GLAZE_RECORD").unwrap(), out).unwrap();
}
