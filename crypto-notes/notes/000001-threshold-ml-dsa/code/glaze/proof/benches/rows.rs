//! Rows for the argument of a released attempt, at 192 and 228 bits: the bytes of a proof, of the opened leaf, of
//! a block's commitment and of the cap of its tree that a party keeps, and the times to commit a block, to prove
//! with and without the kept cap, and to verify, on one thread. A leaf and a commitment are counted twice: packed as
//! a proof packs them, and as glaze sends them, with 6 bytes for an element and 64 for a digest.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use glaze_proof::hash::Digest;
use glaze_proof::pack::fp_bytes;
use glaze_proof::params::soundness;
use glaze_proof::relation::LEAF;
use glaze_proof::{Params, block_commit_with_cap, leaf, prove, prove_with_cap, verify};
use harness::{Row, Setting, bench};
use std::time::Instant;

const ID: &str = "glaze";

fn level(p: Params) {
    let setting = Setting::default()
        .with("security", p.lambda as usize)
        .with("log-n", p.log_n as usize)
        .with("queries", p.queries);
    let runs = if bench::quick() { 3 } else { 25 };
    let mut world = World::new(p, 1);
    let (mut bytes, mut proving, mut capped, mut committing) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut last, mut cap_len) = (Vec::new(), 0);
    for r in 0..runs {
        world.seed[0] = r as u8;
        world.block_seed[1] = r as u8;
        let t = Instant::now();
        let (digest, cap) =
            block_commit_with_cap(&p, &world.context, &world.block_seed, &world.pre.kappa).expect("a block");
        committing.push((t.elapsed().as_secs_f64(), 1));
        world.block = digest;
        cap_len = cap.len();
        world.opened = leaf(&p, &world.context, &world.block_seed, &world.pre).expect("a leaf");
        let st = world.statement();
        let t = Instant::now();
        let proof = prove(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed)
            .expect("an honest proof");
        proving.push((t.elapsed().as_secs_f64(), 1));
        let t = Instant::now();
        let again = prove_with_cap(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cap)
            .expect("a proof");
        capped.push((t.elapsed().as_secs_f64(), 1));
        assert_eq!(again, proof);
        assert_eq!(verify(&p, &st, &proof), Ok(()));
        bytes.push((proof.len() as f64, 1));
        last = proof;
    }
    let st = world.statement();
    Row::mean(ID, &setting, "proof-bytes", "B", &bytes).print();
    Row::exact(ID, &setting, "leaf-bytes", fp_bytes(LEAF) + p.salt_bytes, "B").print();
    Row::exact(ID, &setting, "leaf-bytes-sent", 6 * LEAF + p.salt_bytes, "B").print();
    Row::exact(ID, &setting, "commit-bytes", p.hash_bytes, "B").print();
    Row::exact(ID, &setting, "commit-bytes-sent", size_of::<Digest>(), "B").print();
    Row::exact(ID, &setting, "cap-bytes", cap_len, "B").print();
    Row::median(ID, &setting, "commit-ms", &committing).print();
    Row::median(ID, &setting, "prove-ms", &proving).print();
    Row::median(ID, &setting, "prove-cap-ms", &capped).print();
    Row::time(ID, &setting, "verify-ms", || verify(&p, &st, &last)).print();
    let s = soundness(&p);
    Row::exact(ID, &setting, "soundness-bits", s.bits().floor() as usize, "bits").print();
}

fn main() {
    level(Params::level192());
    level(Params::level228());
}
