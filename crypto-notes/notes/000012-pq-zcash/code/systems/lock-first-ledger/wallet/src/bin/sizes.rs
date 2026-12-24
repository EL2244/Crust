//! Proves and verifies both parts of sample payments. Prints counts and sizes, or times with the argument "times".
//! Two further arguments replace the shapes.
use lock_first_wallet::{device::*, host::*, sample::payment, statement::*, *};
use prover::{circuit::*, prove::prove, verify::verify};
use std::time::Instant;

fn run(name: &str, shape: &str, times: bool, build: impl Fn(&mut Cx, u64)) -> usize {
    let sh = Shape::parse(shape);
    let mut c = Cx::new(Mode::Setup, &sh);
    build(&mut c, 0);
    let (calls, products, adders) = (c.n.hash, c.n.mul, c.n.alu);
    let circuit = c.finish().1.unwrap();
    let (mut proving, mut verifying, mut bytes, mut queries) = (vec![], vec![], 0, 0);
    for seed in 1..=21 {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, &sh);
        build(&mut c, seed);
        let w = c.finish().0;
        let x = w.x;
        let p = prove(&circuit, &circuit.vk, w, &[seed, 0, 0, 0], false).unwrap();
        proving.push(t.elapsed().as_secs_f64() * 1e3);
        let t = Instant::now();
        let (ok, count) = verify(&circuit, &x, &p);
        verifying.push(t.elapsed().as_secs_f64() * 1e3);
        assert!(ok);
        (bytes, queries) = (bytes.max(8 * p.len()), count.hash);
    }
    let median = |v: &mut Vec<f64>| { v.sort_by(f64::total_cmp); v[v.len() / 2] };
    if times {
        println!("{name} prove_ms {:.0} verify_ms {:.2}", median(&mut proving), median(&mut verifying));
    } else {
        println!("{name} shape {shape} room {} calls {calls} products {products} adders {adders} bytes {bytes} verifier_calls {queries}", sh.cap() - sh.zb() - 1);
    }
    bytes
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let times = args.get(1).is_some_and(|a| a == "times");
    let shape = |i: usize, s: &'static str| args.get(i).map_or(s, |a| a.as_str());
    let samples: Vec<_> = (0..=21).map(payment).collect();
    let host_bytes = run("host", shape(2, HOST_SHAPE), times, |c, s| {
        let w = &samples[s as usize].0;
        host(c, &host_public(&w.statement.digest(), &w.aux), w)
    });
    let device_bytes = run("device", shape(3, DEVICE_SHAPE), times, |c, s| {
        let w = &samples[s as usize].1;
        device(c, &w.aux.digest(), w)
    });
    if !times {
        let aux = 8 * Aux::default().words().len();
        println!("lookups_per_slot {LOOKUPS} tree_depth {DEPTH} aux_bytes {aux} item_bytes {}", host_bytes + device_bytes + aux);
    }
}
