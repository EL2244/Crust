//! Test vectors: the parameters, the layout, the hashes and one proof at each level, pinned in
//! vectors/glaze-proof.txt. WRITE_VECTORS=1 writes the file anew.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::hash::{Transcript, sample_fps, sample_index};
use glaze_proof::proof::Setup;
use glaze_proof::relation::{system, witness};
use glaze_proof::{Fp, Params, leaf_digest, prove, verify};
use harness::vectors::Vectors;

fn bytes(v: &[Fp]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_bytes()).collect()
}

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-proof.txt");
    let head = "The argument of Glaze: a transcript, then parameters, statement, witness and proof at each level. \
                Elements take 8 bytes, and tests/common draws the statements.";
    let mut v = Vectors::open(path, head);
    let mut t = Transcript::new(b"glaze-proof/transcript");
    t.absorb(b"bytes", b"abc");
    t.absorb_fps(b"elements", &[Fp::ONE, -Fp::ONE]);
    t.absorb_number(b"number", 7);
    let mut s = t.stream(b"draws");
    v.bytes("three elements", &bytes(&sample_fps(&mut s, 3)));
    v.text("an index below 8192", &sample_index(&mut s, 8192).to_string());
    for (p, seed) in [(Params::level192(), 1), (Params::level228(), 2)] {
        let name = |what: &str| format!("{} bits, {what}", p.lambda);
        let su = Setup::new(&p);
        let (l, sh) = (&su.layout, &su.shape);
        v.text(&name("parameters"), &format!("{p:?}"));
        v.text(&name("first rows"), &format!("{:?} of {}", l.first, l.rows));
        v.text(&name("columns, layer, rows"), &format!("{} {} {}", sh.nu, sh.nc, sh.nr));
        let w = World::exact(p, seed);
        let st = w.statement();
        v.digest(&name("rotation"), &w.rotation.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
        v.digest(&name("challenge"), &w.challenge.map(|x| x as u8));
        v.text(
            &name("shifts, shell, radius, b"),
            &format!("{:?} {} {} {}", w.shifts, w.shell, w.radius, w.b_scaled),
        );
        v.bytes(&name("sent score and links"), &[bytes(&[w.sent]), bytes(&w.links)].concat());
        v.bytes(&name("block seed"), &w.block_seed);
        v.bytes(&name("block commitment"), &w.block[..p.hash_bytes]);
        v.digest(&name("leaf"), &bytes(&w.opened));
        let salt = vec![9u8; p.salt_bytes];
        v.bytes(&name("leaf digest"), &leaf_digest(&p, &w.context, 5, &w.opened, &salt)[..p.hash_bytes]);
        let sys = system(l, &st);
        v.text(&name("constraints"), &format!("{} {}", sys.parallel.len(), sys.global.len()));
        v.digest(&name("witness"), &bytes(&witness(l, &st, &w.pre, w.radius).unwrap().concat()));
        let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
        assert_eq!(verify(&p, &st, &proof), Ok(()));
        v.text(&name("length of the proof"), &proof.len().to_string());
        v.digest(&name("proof"), &proof);
    }
    v.finish();
}
