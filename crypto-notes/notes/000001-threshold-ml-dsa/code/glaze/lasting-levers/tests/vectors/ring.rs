//! Chains of the classes, vectors, products, matrices, top bits and carries.
use glaze_lasting_levers::class::Class::*;
use glaze_lasting_levers::draws::Draws;
use glaze_lasting_levers::matrix::Matrix;
use glaze_lasting_levers::ring::{self, Vectors as Public};
use glaze_lasting_levers::zq::{self, Zq};
use harness::vectors::Vectors;
use moulin_mpc::wire::write_values;

fn packed(x: &[Zq]) -> Vec<u8> {
    let mut out = Vec::new();
    zq::pack(x, &mut out);
    out
}

#[test]
fn ring() {
    let head = "glaze-lasting-levers, section 2. The key of draws is on 64 bytes 01 and the sid of 64 bytes 02, and x is draw \
                (x, 0) of 1,536 residues.\nVectors have rank 3 under the store of 64 bytes 03 and this sid, matrices have 256 \
                columns on the seed of 64 bytes 04,\nand forms in bytes are those of the vectors of glaze-lasting.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/ring.txt"), head);
    let d = Draws::new(&[1; 64], &[2; 64]);
    let x = d.uniform_q("x", 0, 1_536);
    for class in [A, B, C, HashedA, HashedB, HashedC] {
        let (c, n) = (class.constants(), class.number());
        let chains =
            [c.noise, c.projection, c.product, c.lane].map(|chain| d.chain("chain", 0, chain, 2).to_vec());
        let words = Vec::from_iter(chains.concat().iter().flat_map(|y| y.0).flat_map(u64::to_le_bytes));
        v.digest(&format!("two values of nz, y, pm and g (chain, 0), class {n}"), &words);
        let a = Public::new(&[3; 64], class, &[2; 64], 3, 3);
        let products = a.bilinear(&x, &[[0, 0], [1, 1], [2, 2], [0, 2], [1, 2]]);
        v.digest(&format!("values of a_j x a_k for 00, 11, 22, 02 and 12, class {n}"), &packed(&products));
        let g = Matrix::read(class, &[4; 64], 256);
        let entries = Vec::from_iter((0..c.rows).flat_map(|r| g.row(r).to_vec()).flat_map(i16::to_le_bytes));
        v.digest(&format!("G, class {n}"), &entries);
        let short = |&k: &i16| Matrix::of(class, vec![k; c.rows * c.slots / 16]).short();
        let least = Vec::from_iter(0..734).partition_point(short);
        let name =
            format!("K2 on G, and the least k that fails as each entry of a sixteenth of the cap, class {n}");
        v.text(&name, &format!("{} {least}", g.short()));
    }
    let top = Vec::from_iter(x[..256].iter().map(|y| ring::top(*y, 5)));
    v.text("the first values of x at 5 bits", &format!("{:?}", &top[..12]));
    v.digest("slots of Q times the first 256", &write_values(&ring::carried(&top)));
    v.finish();
}
