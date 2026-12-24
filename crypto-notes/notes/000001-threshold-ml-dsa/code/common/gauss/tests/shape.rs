//! Shapes and draws of the sampler.
use gauss::Block;
use gauss::Planes;
use gauss::Poly;
use gauss::Shape;
use harness::seed::fixed;

/// The blocks of draw number d under the label.
fn blocks(shape: &Shape, label: &str, d: u64) -> Vec<Block> {
    (0..shape.blocks() as u64).map(|b| fixed::<136>(label, d * 1000 + b)).collect()
}

#[test]
fn shapes_of_44_and_60_lanes_build() {
    assert_eq!(Shape::new((64, 256), (64, 256), 5, 6).blocks(), 320);
    assert_eq!(Shape::new((64, 256), (64, 256), 7, 8).blocks(), 448);
}

#[test]
#[should_panic]
fn a_shape_of_40_lanes_is_refused() {
    Shape::new((64, 256), (64, 256), 5, 5);
}

#[test]
#[should_panic]
fn a_shape_of_64_lanes_is_refused() {
    Shape::new((64, 256), (64, 256), 8, 8);
}

/// The mean and the variance of the values of both parts over 24 draws, at variances 4096 and 1024.
fn moments() -> [(f64, f64); 2] {
    let shape = Shape::new((4096, 1), (1024, 1), 5, 6);
    let (mut one, mut two) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
    let mut sums = [(0f64, 0f64, 0f64); 2];
    for d in 0..24 {
        assert!(shape.sample(&blocks(&shape, "gauss/moments", d), &mut one, &mut two));
        for (part, polys) in [&one, &two].into_iter().enumerate() {
            for p in polys.iter() {
                for &v in p.iter() {
                    sums[part].0 += 1.0;
                    sums[part].1 += f64::from(v);
                    sums[part].2 += f64::from(v) * f64::from(v);
                }
            }
        }
    }
    sums.map(|(n, s, s2)| (s / n, s2 / n - (s / n) * (s / n)))
}

#[test]
fn draws_have_the_shape_variances() {
    let [(m1, v1), (m2, v2)] = moments();
    assert!(m1.abs() < 2.0 && (v1 / 4096.0 - 1.0).abs() < 0.05, "part one: mean {m1}, variance {v1}");
    assert!(m2.abs() < 1.0 && (v2 / 1024.0 - 1.0).abs() < 0.05, "part two: mean {m2}, variance {v2}");
}

#[test]
fn a_draw_is_a_function_of_its_blocks() {
    let shape = Shape::new((4096, 1), (1024, 1), 5, 6);
    let (mut a, mut b): (Vec<Poly>, Vec<Poly>) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
    let (mut c, mut d): (Vec<Poly>, Vec<Poly>) = (vec![[0; 256]; 5], vec![[0; 256]; 6]);
    let _ = shape.sample(&blocks(&shape, "gauss/same", 0), &mut a, &mut b);
    let _ = shape.sample(&blocks(&shape, "gauss/same", 0), &mut c, &mut d);
    assert!(a == c && b == d);
    let _ = shape.sample(&blocks(&shape, "gauss/same", 1), &mut c, &mut d);
    assert!(a != c);
}

/// The variances whose ladders take the most bits, at twelve levels and at ten.
const WIDEST: [(u64, u64); 2] = [(496 * 4u64.pow(11) + 1, 1), (496 * 4u64.pow(9) + 1, 1)];

#[test]
fn four_shapes_alone_lack_bits_at_the_widest_ladders() {
    let all = (11..=15).flat_map(|n| (0..=n).map(move |l| (l, n - l)));
    let refused = |&(l, k): &(usize, usize)| {
        std::panic::catch_unwind(|| Shape::new(WIDEST[0], WIDEST[1], l, k)).is_err()
    };
    assert_eq!(all.filter(refused).collect::<Vec<_>>(), [(8, 3), (9, 2), (10, 1), (11, 0)]);
}

/// Word p holds bit p of each of the 64 strings.
fn planes(blocks: &[Block]) -> Vec<u64> {
    let strings: Vec<&[u8]> = blocks.as_flattened().chunks(blocks.len() / 64 * 136).collect();
    let word = |p: usize| (0..64).map(|i| u64::from(strings[i][p / 8] >> (p % 8) & 1) << i).sum();
    (0..8 * strings[0].len()).map(word).collect()
}

#[test]
fn planes_draw_as_a_shape_with_no_second_part() {
    for (l, k) in [(11, 0), (12, 0), (5, 6)] {
        let shape = Shape::new((4096, 1), (4096, 1), l, k);
        let input = blocks(&shape, "gauss/planes", 0);
        let (mut one, mut two, mut out) = (vec![[0; 256]; l], vec![[0; 256]; k], vec![[0; 256]; l]);
        assert!(shape.sample(&input, &mut one, &mut two));
        assert!(Planes::new((4096, 1), l).sample(&planes(&input), &mut out));
        assert_eq!(out == one, k == 0);
    }
}
