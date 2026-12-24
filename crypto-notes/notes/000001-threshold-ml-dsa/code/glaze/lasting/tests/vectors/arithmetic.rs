//! Draws, chains, values at the roots, vectors, the matrix and the rounding of products.
use glaze_lasting::draws::{self, Draws};
use glaze_lasting::matrix::Matrix;
use glaze_lasting::params;
use glaze_lasting::ring::{self, Vectors as Public};
use glaze_lasting::zq::{self, Zq};
use harness::vectors::Vectors;
use moulin_mpc::ring::I192;
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::write_values;

fn packed(x: &[Zq]) -> Vec<u8> {
    let mut out = Vec::new();
    zq::pack(x, &mut out);
    out
}

fn words(x: &[I192]) -> Vec<u8> {
    x.iter().flat_map(|v| v.0).flat_map(u64::to_le_bytes).collect()
}

#[test]
fn arithmetic() {
    let head = "glaze-lasting, section 2. The key of draws is on 64 bytes 01 and the sid of 64 bytes 02. Residues mod Q are packed \
                at 132 bits,\nvalues mod P at 44, integers of chains take 24 bytes, and other integers 16, 8 or 2. x is draw \
                (x, 0) of 2,304 residues.\nThe vectors have rank 3 under the store of 64 bytes 03 and this sid. The toss has \
                this sid, the number 1 and the total of 64 bytes 04.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/arithmetic.txt"), head);
    let d = Draws::new(&[1; 64], &[2; 64]);
    let mut bytes = [0u8; 48];
    d.bytes("bytes", 7, &mut bytes);
    v.bytes("bytes (bytes, 7)", &bytes);
    v.bytes("three draws mod Q (q, 1)", &packed(&d.uniform_q("q", 1, 3)));
    v.bytes("four draws mod P (p, 2)", &write_values(&d.uniform_p("p", 2, 4)));
    let chains =
        [params::NOISE, params::PROJECTION, params::PRODUCT, params::LANE, params::LIFT, params::TIE];
    for (k, chain) in chains.into_iter().enumerate() {
        v.bytes(&format!("five values of chain {k} (chain, {k})"), &words(&d.chain("chain", k, chain, 5)));
        v.bytes(&format!("top of chain {k}"), &words(&[draws::top(chain)]));
    }
    let (x, a) = (d.uniform_q("x", 0, 2_304), Public::new(&[3; 64], &[2; 64], 2, 3));
    let mut hat = x.to_vec();
    ring::forward(&mut hat);
    v.bytes("values 0 and 1 of the first element of x", &packed(&hat[..2]));
    v.digest("values of x", &packed(&hat));
    v.digest("values of <a_j, x> on the first 3 elements", &packed(&a.inner(&hat[..768])));
    v.digest("values of a_j t a_j on the last 6 elements", &packed(&a.quadratic(&hat[768..])));
    v.digest("weights of the first 2 elements of x through a_j", &packed(&a.adjoint(&x[..512])));
    let phases: Vec<i64> = d.chain("nz", 0, params::NOISE, 512).iter().map(|n| n.low_i64()).collect();
    v.digest("slots of (nz, 0), 512 values", &write_values(&ring::slots(&phases)));
    let phi = ring::functional(&d.uniform_p("w", 0, 512));
    v.digest("phi of (w, 0), 512 weights", &phi.iter().flat_map(|f| f.to_le_bytes()).collect::<Vec<_>>());
    let g = Matrix::read(&Coin::on([2; 64], 1, [4; 64]), 512);
    v.text("row 5 of G begins", &format!("{:?}", &g.row(5)[..12]));
    v.digest("G", &(0..48).flat_map(|r| g.row(r).to_vec()).flat_map(i16::to_le_bytes).collect::<Vec<_>>());
    v.text("K2", &g.short().to_string());
    v.digest("G times (nz, 0)", &g.times(&phases).iter().flat_map(|y| y.to_le_bytes()).collect::<Vec<_>>());
    v.digest("the first 48 values of x times G", &packed(&g.back(&x[..48])));
    let sent: Vec<u64> = x[..256].iter().map(|y| ring::top_bits(*y, 48)).collect();
    v.text("the first values of x at 48 bits", &format!("{:?}", &sent[..3]));
    v.digest("Decode of the first 256", &write_values(&ring::decode(&sent, 48)));
    v.finish();
}
