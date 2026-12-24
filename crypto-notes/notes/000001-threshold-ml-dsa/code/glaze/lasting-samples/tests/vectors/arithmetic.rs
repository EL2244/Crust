//! Vectors of residues modulo Q2, of the vectors va and of inner products.
use glaze_lasting_samples::draws::Draws;
use glaze_lasting_samples::inner::{Label, Use, Vectors as Public, inner};
use glaze_lasting_samples::params::{DITHER, ERROR, LEAF, OWN};
use glaze_lasting_samples::wide;
use harness::vectors::Vectors;
use moulin_mpc::ring::I192;

fn packed(x: &[I192]) -> Vec<u8> {
    let mut out = Vec::new();
    wide::pack(x, &mut out);
    out
}

#[test]
fn vectors() {
    let head = "glaze-lasting-samples, section 2. Set-up sid = 64 bytes 01, run sid = 64 bytes 02, prover 3. Residues take 22 \
                bytes. Entry j of x is (j^2 mod 33554393) - 2^24, over two vectors in a row. Draws are on 64 bytes 03 and \
                this sid, and their values are reduced modulo Q2.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/arithmetic.txt"), head);
    let label = |using| Label { setup: [1; 64], prover: 3, run: [2; 64], using };
    for (name, using) in [("set-up", Use::Setup), ("upload", Use::Upload), ("block 258", Use::Block(258))] {
        let va = label(using).vector(1, 5);
        v.bytes(&format!("first two coefficients of entry 4, number 1, {name}"), &packed(&va[1024..1026]));
        v.digest(&format!("five entries, number 1, {name}"), &packed(&va));
    }
    let x = Vec::from_iter((0..2 * 39 * 256i64).map(|j| (j * j % 33_554_393 - (1 << 24)) as i32));
    let public = Public::new(&label(Use::Block(258)), 39, 250, 12);
    v.bytes(
        "[x] at the places 250 to 261 of block 258, rank 39",
        &packed(&inner(&public, &[public.all()], &x)),
    );
    let d = Draws::new(&[3; 64], &[2; 64]);
    for (k, chain) in [OWN, LEAF, ERROR, DITHER].into_iter().enumerate() {
        let values = Vec::from_iter(d.chain("chain", k, chain, 5).iter().map(|&x| wide::reduce(x)));
        v.bytes(&format!("five values of chain {k} (chain, {k})"), &packed(&values));
    }
    v.finish();
}
