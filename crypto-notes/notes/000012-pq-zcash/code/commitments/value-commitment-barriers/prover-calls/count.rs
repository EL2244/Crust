//! Counts the distinct hash calls that one wallet proof makes, by kind.
use prover::{circuit::*, hash::*, prove::*};
#[allow(dead_code)]
#[path = "leaf.rs"]
mod leaf;

const PROOFS: u64 = 100;
const KINDS: [(&str, &[u64]); 6] = [
    ("leaves", &[T_LEAF]),
    ("tree nodes and roots", &[T_NODE, T_ROOT]),
    ("salts, masks and seed", &[T_PRG]),
    ("transcript", &[T_TR]),
    ("circuit", &[8, 9, 10, 11, 12, 13, 14, 15]),
    ("grinding", &[GRINDING]),
];

fn main() {
    let shape = Shape::parse(&std::env::args().nth(1).unwrap());
    let steps = shape.cap() - shape.zb() - 2;
    let mut setup = Cx::new(Mode::Setup, &shape);
    leaf::demo(&mut setup, steps, 1);
    let circuit = setup.finish().1.unwrap();
    build_id(); // a constant of the program, hashed once

    let mut counts = vec![vec![]; KINDS.len()];
    for i in 0..PROOFS {
        *POINTS.lock().unwrap() = Some(Default::default());
        let mut c = Cx::new(Mode::Witness, &shape);
        leaf::demo(&mut c, steps, 7 + i);
        prove(&circuit, &circuit.vk, c.finish().0, &[i, 2, 3, 4], false).unwrap();
        let points = POINTS.lock().unwrap().take().unwrap();
        for ((_, tags), count) in KINDS.iter().zip(&mut counts) {
            count.push(points.iter().filter(|p| tags.contains(&p.0)).count());
        }
    }

    println!("{:24}{:>10}{:>10}{:>10}", format!("{PROOFS} proofs"), "least", "mean", "most");
    let mut fixed = 0;
    for ((name, _), c) in KINDS.iter().zip(&counts) {
        let (least, most) = (c.iter().min().unwrap(), c.iter().max().unwrap());
        println!("{name:24}{least:10}{:10}{most:10}", c.iter().sum::<usize>() / c.len());
        if *name != "grinding" {
            fixed += most;
        }
    }
    println!("all but grinding, at most {fixed}");
}
