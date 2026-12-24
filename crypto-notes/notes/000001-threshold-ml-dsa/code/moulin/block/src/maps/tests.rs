use moulin_core::hash::g;
use moulin_lines::profile::D18;

use super::*;
use crate::suite::{Suite, Ten};

fn random(name: &str, count: usize) -> Vec<Fp> {
    g("block/test", &[name.as_bytes()]).values(count).to_vec()
}

fn toss(total: u8) -> Coin {
    Coin::on([1; 64], 1, [total; 64])
}

/// Whether <M x, y> = <x, M' y> for the map of the first and the transpose of the second.
fn adjoint(map: &dyn Linear, other: &dyn Linear, inputs: usize, outputs: usize) -> bool {
    let (x, y) = (random("x", inputs), random("y", outputs));
    let dot = |a: &[Fp], b: &[Fp]| a.iter().zip(b).fold(Fp::ZERO, |sum, (&a, &b)| sum + a * b);
    let (forward, back) = (map.apply(&x), other.transpose(&y));
    assert!(forward.len() == outputs && back.len() == inputs);
    dot(&forward, &y) == dot(&x, &back)
}

#[test]
fn each_transpose_is_the_adjoint_of_its_map() {
    for p in [Ten::PROFILE, D18] {
        let (lines, mixer) = (Lines::new(p, &toss(2)), Mixer::new(&p));
        assert!(adjoint(&lines, &lines, p.outer(), 2 * p.lines()));
        assert!(adjoint(&mixer, &mixer, p.lines(), p.coordinates()));
        // Control: the transpose under another coin.
        assert!(!adjoint(&lines, &Lines::new(p, &toss(3)), p.outer(), 2 * p.lines()));
    }
}

#[test]
fn the_largest_weights_do_not_overflow() {
    let mut lines = Lines::new(D18, &toss(2));
    lines.public.fill(0);
    let back = lines.transpose(&vec![-Fp::ONE; 2 * D18.lines()]);
    let point = D18.meets(0, 0, 0, 90);
    let on = |a: usize| {
        (D18.prime * 90 - 90 * a) % D18.prime * D18.prime + (D18.prime * 8_100 - 90 * a * a) % D18.prime
    };
    assert!((0..18).all(|a| D18.meets(a, on(a) / D18.prime, on(a) % D18.prime, 90) == point));
    let sum = (0..18).map(|a| D18.weight(D18.kind(a, on(a)), 90) as i64).sum::<i64>();
    assert_eq!(back[point].centred(), -sum);
}

/// An output moves with an input just if it reads that input.
#[test]
fn reads_names_the_inputs_of_an_output() {
    let p = Ten::PROFILE;
    let lines = Lines::new(p, &toss(2));
    for output in
        [0, 14_044, 14_080, 14_118, 14_119, p.lines() - 1].into_iter().flat_map(|l| [l, p.lines() + l])
    {
        let mut unit = vec![Fp::ZERO; 2 * p.lines()];
        unit[output] = Fp::ONE;
        let (back, mut read) = (lines.transpose(&unit), lines.reads(output).unwrap());
        read.sort_unstable();
        assert_eq!(read, Vec::from_iter((0..p.outer()).filter(|&i| back[i] != Fp::ZERO)));
    }
}

#[test]
fn each_direction_reads_a_stream_of_its_own() {
    let (lines, size) = (Lines::new(D18, &toss(2)), D18.direction_bytes());
    for a in 0..18 {
        assert_eq!(lines.public[size * a..size * a + 32], toss(2).stream(64 + a, 0).bytes::<32>());
    }
    assert_ne!(toss(2).stream(64, 0).bytes::<32>(), toss(2).stream(65, 0).bytes::<32>());
}
