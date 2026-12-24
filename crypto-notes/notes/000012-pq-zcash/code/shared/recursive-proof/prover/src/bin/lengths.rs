//! lengths RUNS < shapes.txt: the lengths that the encoder gives under random challenges, for each shape with a padded length.
use prover::{codec, node::Frames, shape::Shape};
fn main() {
    let runs: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    for l in std::io::stdin().lines().map(|l| l.unwrap()).filter(|l| l.contains('=')) {
        let (name, s) = l.split_once(' ').unwrap();
        let (sh, cap) = Shape::parse(s, 1, false);
        let (proof, cap) = (vec![0; Frames::proof_words(&sh)], cap.unwrap());
        let mut v: Vec<usize> = (0..runs).map(|i| 942 + 8 * codec::encode(&sh, &[i, 1, 2, 3], &[1; 8], &proof).unwrap().len()).collect();
        v.sort();
        let mean = v.iter().sum::<usize>() as f64 / runs as f64;
        let sd = (v.iter().map(|&x| (x as f64 - mean).powi(2)).sum::<f64>() / runs as f64).sqrt();
        let (q99, over) = (v[v.len() * 99 / 100], v.iter().filter(|&&x| x > cap).count() as f64 / runs as f64);
        println!("{name} long {} mean {mean:.0} sd {sd:.0} q99 {q99} cap {cap} over {over:.4}", 1320 + 8 * proof.len());
    }
}
