//! proxy PARAMS [RUNS]: towers over a preimage under BLAKE2s, or under a chain of Keccak calls.
use tower::{blake2s::*, field::El, keccak, layer::Fault, measure, rounds::LayeredFront, stream::Stream, tower::*, trace::Trace};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 2 {
        eprintln!("usage: proxy PARAMS [RUNS]");
        std::process::exit(2);
    }
    let t = Tower::new(&std::fs::read_to_string(&a[1]).unwrap());
    let (kind, n) = t.params.tower.str("base").split_once(':').unwrap();
    let (n, runs): (usize, usize) = (n.parse().unwrap(), a.get(2).map_or(1, |x| x.parse().unwrap()));
    let (p, e, mut sum) = (&t.layers[0].p, t.fields[0].as_ref().unwrap(), 0);
    for run in 0..runs {
        let msg = Stream::new(&[255, run as u8]).bytes(168 * n).to_vec();
        let name = format!("run {run}");
        if kind == "blake2s" {
            let msg = &msg[..64 * n];
            let x = blake2s(msg);
            let rel = Blake2s::new(n, x);
            let batch = |mut c: Stream| {
                let mut v = 0;
                (rel.claim(e, &c.els(e, rel.equations().div_ceil(e.s as usize)), &mut v), v)
            };
            let front =
                LayeredFront { rel: &rel, e, plan: plan(p), equations: rel.equations(), describe: x.to_vec(), batch: Box::new(batch) };
            sum += measure::run(&name, || t.prove(&x, &front, &rel.wires(msg), Fault::default()), |q| t.verify(&x, &front, q));
        } else {
            let (rounds, mut s) = (t.layers[0].keccak, [0; 25]);
            let inputs: Vec<_> = msg
                .chunks(168)
                .map(|b| {
                    keccak::absorb(&mut s, b);
                    let i = s;
                    keccak::permute(&mut s, rounds);
                    i
                })
                .collect();
            let x = keccak::digest(&s);
            let rel = Trace::new(n, &p.schedule(), rounds, p.num("inv"));
            // the inner part passes from call to call, and the last output starts with x
            let batch = |mut c: Stream| {
                let tau = c.els(e, rel.junctions(e.s));
                let (mut wi, mut wo, mut v): (Vec<El>, Vec<El>, El) = (vec![0; 1600 * n], vec![0; 1600 * n], 0);
                for i in 0..n {
                    for b in 1344..1600 {
                        let w = c.el(e);
                        wi[1600 * i + b] = w;
                        if i > 0 {
                            wo[1600 * (i - 1) + b] = w;
                        }
                    }
                }
                for b in 0..256 {
                    let w = c.el(e);
                    wo[1600 * (n - 1) + b] = w;
                    if x[b / 8] >> (b % 8) & 1 == 1 {
                        v ^= w;
                    }
                }
                (rel.claim(e, &tau, &wi, &wo), v)
            };
            let front = LayeredFront {
                rel: &rel,
                e,
                plan: plan(p),
                equations: 1600 * n * p.schedule().len() + 256,
                describe: x.to_vec(),
                batch: Box::new(batch),
            };
            sum += measure::run(&name, || t.prove(&x, &front, &rel.wires(&inputs), Fault::default()), |q| t.verify(&x, &front, q));
        }
    }
    println!("mean {:.0} bytes", sum as f64 / runs as f64);
}
