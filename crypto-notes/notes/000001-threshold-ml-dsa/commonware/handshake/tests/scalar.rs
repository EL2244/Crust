//! The map from a draw to a scalar against its reading in Lean, which prints the vectors.
use chain_handshake::composite::{self, CT};
use fastp::{CURVE_WORDS, Cpu, P521, Secret, Work};
use harness::{seed::fixed, unhex, vectors};

/// fastp takes scalars from 1 to n - 1 alone, and these give distinct points.
#[test]
fn each_draw_gives_the_point_of_its_scalar() {
    let (mut words, mut work) = (vec![0; CURVE_WORDS], Box::<Work>::default());
    let curve = P521::new(&mut words, &mut work, Cpu::detect()).unwrap();
    let (_, pk) = composite::generate(&fixed("key", 0));
    let lines = vectors::read("vectors/scalar.txt");
    assert_eq!(lines.len(), 62);
    for (draw, scalar) in lines {
        let coins = [vec![7; 32], unhex(&draw)].concat().try_into().unwrap();
        let (ct, _) = composite::encapsulate(&pk, &coins).unwrap();
        let point = curve.public_key(&mut work, &Secret(unhex(&scalar).try_into().unwrap())).unwrap();
        assert_eq!(&ct[CT - 132..], point.as_ref(), "{draw}");
    }
}
