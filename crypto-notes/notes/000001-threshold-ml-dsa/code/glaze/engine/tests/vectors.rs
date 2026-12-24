//! Test vectors: the table's coefficients, the constant top of each row's chain, the layouts of small and full pools,
//! and one pool on the insecure engine at 8 of 8 with its signature, pinned in vectors/glaze-engine.txt. WRITE_VECTORS=1
//! writes the file anew.
#[allow(dead_code)]
mod common;
use glaze_engine::gates::{table_coefficients, top};
use glaze_engine::place::Placement;
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::engine::Plain;

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-engine.txt");
    let mut v = Vectors::open(
        path,
        "glaze-engine: the table's coefficients, top, layouts, and one pool and signature.",
    );
    let mut bytes = Vec::new();
    for c in table_coefficients() {
        bytes.extend_from_slice(&c.value().to_le_bytes());
    }
    v.digest("table coefficients", &bytes);
    for r in glaze::params::ROWS.iter() {
        let d = glaze::params::derive(r);
        let far = glaze::comb::far(d.level, d.window);
        v.text(&format!("top for {} of {}", r.t, r.n), &top(r.chain, far).value().to_string());
    }
    for (attempts, chain) in [(24, 13), (16380, 13), (32760, 13), (16384, 21), (32768, 21)] {
        let p = Placement::new(attempts, chain).expect("within the caps");
        let l = p.layout();
        v.text(
            &format!("layout of {attempts} attempts, chain {chain}"),
            &format!(
                "{} ciphertexts, {} pairs, {} opened slots, largest row {}",
                l.ciphertexts(),
                l.pairs(),
                l.shown_count(),
                p.largest_row()
            ),
        );
    }
    let mut meter = Meter::new(8).with_transcript();
    let (pk, sig) =
        common::whole::<Plain>(&mut meter, 8, 6, Seeds::Fixed("glaze-engine/vectors")).expect("signed");
    v.digest("public key", &pk);
    v.digest("signature", &sig);
    v.bytes("transcript", &meter.transcript());
    v.finish();
}
