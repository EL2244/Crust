mod relation;
mod search;
use base::Rng;
use prover::{circuit::Shape, prove::*, verify::verify};
use relation::*;
use std::time::Instant;

const RUNS: usize = 40;

/// Proves and verifies RUNS statements, at every position in turn.
/// Returns mean bytes, the verifier's hash calls, and mean milliseconds to prove and to verify.
fn run(shape: &Shape, k: usize) -> (usize, usize, f64, f64) {
    let circuits: Vec<_> = (0..k).map(|i| circuit(shape, k, i)).collect();
    let mut rng = Rng::new(k as u64);
    let (mut words, mut verifier_calls, mut tp, mut tv) = (0, 0, 0., 0.);
    for n in 0..=RUNS {
        let c = &circuits[n % k];
        let s = Secrets::sample(k, n % k, &mut rng);
        let t0 = Instant::now();
        let proof = prove(c, &c.vk, witness(shape, &s), &rng.dg(), false).unwrap();
        let t1 = Instant::now();
        let (ok, count) = verify(c, &s.statement().public(), &proof);
        assert!(ok);
        if n > 0 {
            tp += (t1 - t0).as_secs_f64();
            tv += t1.elapsed().as_secs_f64();
            words += proof.len();
            verifier_calls = count.hash;
        }
    }
    let ms = 1e3 / RUNS as f64;
    (8 * words / RUNS, verifier_calls, tp * ms, tv * ms)
}

fn tests(shape: &Shape, k: usize, i: usize) {
    let c = circuit(shape, k, i);
    let mut rng = Rng::new(1);
    let s = Secrets::sample(k, i, &mut rng);
    let proof = prove(&c, &c.vk, witness(shape, &s), &rng.dg(), false).unwrap();
    let check = |name: &str, change: &dyn Fn(&mut Statement)| {
        let mut st = s.statement();
        change(&mut st);
        println!("k {k} i {i} {name}: accepted {}", verify(&c, &st.public(), &proof).0);
    };
    check("true statement", &|_| {});
    check("z + 1", &|st| st.z = st.z.wrapping_add(1));
    check("other advert", &|st| st.advert[0] ^= 1);
    check("other listed hash", &|st| st.listed[k - 2][3] ^= 1);
    check("other position", &|st| st.i = (i + 1) % k);
    let other = circuit(shape, k, (i + 1) % k);
    println!("k {k} i {i} other circuit: accepted {}", verify(&other, &s.statement().public(), &proof).0);
    let flips = (0..proof.len()).step_by(37).filter(|&w| {
        let mut p = proof.clone();
        p[w] ^= 1 << (w % 64);
        verify(&c, &s.statement().public(), &p).0
    });
    println!("k {k} i {i} one bit flipped, {} places: accepted {}", proof.len().div_ceil(37), flips.count());
    for (name, word) in [("largest value", 2 * OFFSET - 1), ("value out of range", 2 * OFFSET)] {
        let mut x = s.clone();
        x.value.word = word;
        let made = prove(&c, &c.vk, witness(shape, &x), &rng.dg(), false);
        println!("k {k} i {i} {name}: proved {}", made.is_some());
        let forced = prove_dbg(&c, &c.vk, witness(shape, &x), &rng.dg(), false, &mut Dbg::default()).unwrap();
        let ok = verify(&c, &x.statement().public(), &forced).0;
        println!("k {k} i {i} {name}, without the prover's own check: accepted {ok}");
    }
}

const USAGE: &str = "search K,.. LOG2BUDGET,..  |  sizes K:SHAPE ..  |  times K:SHAPE ..  |  tests K:SHAPE ..";

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if !matches!((a.get(1).map_or("", |x| x), a.len()), ("search", 4) | ("sizes" | "times" | "tests", 3..)) {
        eprintln!("usage: {USAGE}");
        std::process::exit(2)
    }
    let list = |s: &str| s.split(',').map(|x| x.parse().unwrap()).collect::<Vec<usize>>();
    if a[1] == "search" {
        println!("k, calls, trees, log2 of the budget, shape, bits, bytes of the proof, log2 of the work");
        for (k, b) in list(&a[2]).into_iter().flat_map(|k| list(&a[3]).into_iter().map(move |b| (k, b))) {
            for binary in [true, false] {
                let s = search::best(calls(k), binary, 1 << b).unwrap();
                let (trees, work) = (if binary { "binary" } else { "ternary" }, search::work(&s) as f64);
                let (name, bits, bytes) = (search::show(&s), s.bits(), search::bytes(&s));
                println!("{k} {} {trees} {b} {name} {bits:.2} {bytes} {:.1}", calls(k), work.log2());
            }
        }
        return;
    }
    match a[1].as_str() {
        "sizes" => println!("k, shape, bits, calls proved, bytes of the proof, bytes per party, calls to verify"),
        "times" => println!("k, shape, ms to prove, ms to verify"),
        _ => {}
    }
    for item in &a[2..] {
        let (k, name) = item.split_once(':').unwrap();
        let (k, shape): (usize, Shape) = (k.parse().unwrap(), Shape::parse(name));
        if a[1] == "tests" {
            tests(&shape, k, k / 2);
            continue;
        }
        let (bytes, verifier_calls, tp, tv) = run(&shape, k);
        if a[1] == "times" {
            println!("{k} {name} {tp:.1} {tv:.2}");
        } else {
            // a party adds z, and half of each listed hash
            let party = bytes + 8 + 16 * (k - 1);
            println!("{k} {name} {:.2} {} {bytes} {party} {verifier_calls}", shape.bits(), calls(k));
        }
    }
}
