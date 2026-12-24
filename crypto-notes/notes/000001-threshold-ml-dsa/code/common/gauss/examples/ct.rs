//! Both samplers on secret bytes, for ct.sh: at the least and the greatest variance, and with and without a ladder.
use gauss::{Block, Planes, Shape};

fn bytes(draw: u64, i: u64) -> Block {
    ct::secret(harness::seed::fixed("gauss", draw << 32 | i))
}

fn main() {
    let shapes = [((1, 4), (3, 2), 5, 6), ((496, 1), (497, 1), 7, 8), ((9_000, 7), (496 << 20, 1), 5, 6)];
    for (draw, (one, two, l, k)) in (0..).zip(shapes) {
        let shape = Shape::new(one, two, l, k);
        let blocks: Vec<Block> = (0..shape.blocks() as u64).map(|i| bytes(draw, i)).collect();
        let (mut first, mut second) = (vec![[0; 256]; l], vec![[0; 256]; k]);
        assert!(ct::open(shape.sample(&blocks, &mut first, &mut second)));
    }
    for (draw, (variance, l)) in (8..).zip([((1, 4), 1), ((2_000, 3), 15), ((496 << 24, 1), 5)]) {
        let planes = Planes::new(variance, l);
        let word = |i| u64::from_le_bytes(bytes(draw, i)[..8].try_into().unwrap());
        let words: Vec<u64> = (0..planes.words() as u64).map(word).collect();
        assert!(ct::open(planes.sample(&words, &mut vec![[0; 256]; l])));
    }
}
