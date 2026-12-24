//! seals G WEIGHT VALUE [AUTHORITY]: one block proof over 64 * 2^G payments, with the proofs named as in sizes.out.
//! WEIGHT is that of time against bytes in the choice of a shape. Prints the tiles of 128 calls that each verifier takes,
//! the bytes, and milliseconds per payment on receipt and after the list closes, with grinding counted at its mean.
use ladder::{bench::cases, block_proof::*};
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 3 {
        eprintln!("usage: seals G WEIGHT VALUE [AUTHORITY]");
        std::process::exit(2)
    }
    let (g, mut all, mut r) = (a[0].parse::<usize>().unwrap(), cases(), base::Rng::new(4));
    let mut pick = |n: &String| all.remove(all.iter().position(|x| x.name == n).expect("a proof named in sizes.out"));
    let (mut value, mut authority) = (pick(&a[2]), a.get(3).map(pick));
    let rules = rules(&mut value, authority.as_mut(), g, 8, a[1].parse().unwrap());
    let n = 64 << g;
    let given = [proofs(&value, n, &mut r), authority.as_ref().map_or(vec![], |x| proofs(x, n, &mut r))];
    let t = Instant::now();
    let lists = [0, 1].map(|l| receive(&rules, l, &given[l]));
    let early = t.elapsed().as_secs_f64() * 1e3 / n as f64;
    let mut s = seal::sealer::Sealer::new(&rules, 0);
    let (mut late, mut proof) = (f64::MAX, vec![]);
    for _ in 0..2 {
        let t = Instant::now();
        proof = seal(&mut s, &lists);
        let (all, (spent, made, expected)) = (t.elapsed().as_secs_f64() * 1e3, seal::kernels::grinding());
        late = late.min((all - spent + spent / made * expected) / n as f64);
    }
    let t = Instant::now();
    assert!(check(&rules, &proof, &lists));
    let check = t.elapsed().as_secs_f64() * 1e3;
    let tiles = rules.lanes.each_ref().map(|l| l.program.tiles());
    println!(
        "{:12} {:4} payments  tiles {:2} + {:2}  {:6} bytes  {early:5.1} + {late:5.1} ms each  check {check:4.1} ms  {}",
        a[2..].join(" + "), n, tiles[0], tiles[1] * authority.is_some() as usize, proof.len(), rules.formats[0].format.text()
    );
}
