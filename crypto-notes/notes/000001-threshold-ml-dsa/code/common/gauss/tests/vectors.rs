//! Digests of draws from fixed bytes, pinned in vectors/draws.txt, so that a change of compiler or of code that moves any
//! value fails. WRITE_VECTORS=1 writes the file anew.
use gauss::Block;
use gauss::Shape;
use harness::Vectors;
use harness::seed::fixed;

/// The values of draw number d of a shape, as little-endian bytes, and whether the draw is good.
fn draw(shape: &Shape, l: usize, k: usize, d: u64) -> (Vec<u8>, bool) {
    let blocks: Vec<Block> =
        (0..shape.blocks() as u64).map(|b| fixed::<136>("gauss/vectors", d * 1000 + b)).collect();
    let (mut one, mut two) = (vec![[0; 256]; l], vec![[0; 256]; k]);
    let good = shape.sample(&blocks, &mut one, &mut two);
    let mut out = Vec::new();
    for p in one.iter().chain(two.iter()) {
        for v in p.iter() {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    (out, good)
}

#[test]
fn draws_match_their_vectors() {
    let mut v = Vectors::open("vectors/draws.txt", "Digests of draws of the sampler from fixed bytes.");
    // Variances of nonces and pieces at ML-DSA-65 (l = 5, k = 6) and ML-DSA-87 (l = 7, k = 8), and the least.
    let shapes = [
        ((32 * 225_500_000, 1), (225_500_000, 1), 5, 6),
        ((13_998, 256), (552, 256), 5, 6),
        ((32 * 199_400_000, 1), (199_400_000, 1), 7, 8),
        ((1, 4), (1, 4), 5, 6),
    ];
    for (m, (one, two, l, k)) in shapes.into_iter().enumerate() {
        let shape = Shape::new(one, two, l, k);
        for d in 0..3 {
            let (values, good) = draw(&shape, l, k, d);
            assert!(good);
            v.digest(&format!("shape {m} draw {d}"), &values);
        }
    }
    v.finish();
}
