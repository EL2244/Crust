//! gate_form : lengths of the presentations, and tests of consistency. gate_form time : the verifier's pass through one class's circuit.
use inputs::{backward, form::*, trace::*, *};
use prover::{circuit::Shape, verify::verify};
use std::time::Instant;

/// Name, period of advice in a call, depth, and highest layer for field products.
const FORMS: [(&str, usize, usize, usize); 4] = [("depth-4", 4, 4, 4), ("depth-8", 8, 8, 8), ("gates", 1, 4, 1), ("gates-deep-products", 1, 4, 4)];

fn run(time: bool) {
    let mut rng = Rng(1);
    for shape in ["10,49,1,1,8,0,224,6,13,35,18,4,12,25,18", MAIN, LARGEST] {
        let ci = wallet_circuit(&Shape::parse(shape), ID);
        let (x, proof) = wallet_proof(&ci, &ci.vk, 1, ID);
        let (t, ok) = Trace::new(&ci, &x, &proof);
        assert!(ok);
        let calls = t.calls.len();
        if time {
            for (name, period, j, limit) in FORMS {
                let g = GateForm::new(&t, period, j, limit);
                let mut ms: Vec<f64> = (0..5).map(|_| { let s = Instant::now(); backward::pull(&g, &mut rng, None); s.elapsed().as_secs_f64() * 1e3 }).collect();
                ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
                println!("pass {} {} {:.0} ms", calls, name, ms[2]);
            }
            continue;
        }
        let products: usize = t.rows.iter().map(|r| r.products.len()).sum();
        println!("shape {}: calls {}, rows {}, products {}", shape, calls, t.rows.len(), products);
        // other proofs: an honest one, ones with a flipped bit, and a proof for other matrices under the registered key
        let mut cases = vec![wallet_proof(&ci, &ci.vk, 2, ID)];
        for _ in 0..11 {
            let mut p = proof.clone();
            let i = rng.next() as usize % p.len();
            p[i] ^= 1 << (rng.next() % 64);
            cases.push((x, p));
        }
        let traces: Vec<_> = cases.iter().map(|(x, p)| (Trace::new(&ci, x, p).0, verify(&ci, x, p).0, p)).collect();
        let mut other = wallet_circuit(&ci.sh, ID + 256);
        (other.vk, other.id) = (ci.vk, ID);
        let (ox, op) = wallet_proof(&other, &ci.vk, 3, ID + 256);
        let forged = Trace::new(&other, &ox, &op);
        assert!(forged.1 && !verify(&ci, &ox, &op).0);
        for (name, period, j, limit) in FORMS {
            let g = GateForm::new(&t, period, j, limit);
            let (bits, parts) = g.committed_bits();
            println!("form {} {} W {} j {} nu {}", calls, name, bits, j, g.nu().iter().map(|n| n.to_string()).collect::<Vec<_>>().join(","));
            println!("  advice a call {}, AND gates a call {}, other bits {:?}", g.call.advice, g.call.ands, parts);
            println!("  left operands {:?}, of calls {:?}; check wires {}; groups {} and {}", g.left, g.left_calls, g.check_wires(), g.claims[0].groups(), g.claims[1].groups());
            let w = g.witness();
            let zero = Witness { val: vec![0; w.val.len()], adv: w.adv.iter().map(|a| vec![0; a.len()]).collect() };
            println!("  honest consistent {}, projection gives the proof {}, zero string consistent {}, pass agrees with the wires {}",
                g.consistent(&w, &ci), g.t.project(&g.derive(&w).0) == proof, g.consistent(&zero, &ci), backward::pull(&g, &mut rng, Some(&w)));
            if calls != 1466 { continue; }
            let on = |u: &Trace| { assert!(t.same_circuit(u)); let h = GateForm::new(u, period, j, limit); h.test(&h.witness(), &ci) };
            let agree = traces.iter().filter(|(u, v, _)| (on(u) == (0, [true; 2])) == *v).count();
            println!("  other proofs, advice recomputed: verdict equals the verifier's in {} of {} ({} accepted)", agree, traces.len(), traces.iter().filter(|u| u.1).count());
            println!("  proof for other matrices: nonzero checks and claims {:?}", on(&forged.0));
            let words = g.words();
            let mut flips = vec![];
            for k in parts.keys() {
                let of: Vec<_> = words.iter().filter(|v| v.1 == *k).collect();
                let n = (0..12).filter(|_| { let (v, mut u) = (of[rng.next() as usize % of.len()], w.clone()); u.val[v.0 as usize] ^= 1 << (rng.next() % v.2 as u64); g.consistent(&u, &ci) }).count();
                flips.push(format!("{:?} {}", k, n));
            }
            let n = (0..12).filter(|_| { let mut u = w.clone(); u.adv[rng.next() as usize % calls][rng.next() as usize % g.call.advice] ^= 1; g.consistent(&u, &ci) }).count();
            println!("  one bit of w flipped, consistent of 12: {}, call advice {}", flips.join(", "), n);
        }
    }
}

fn main() {
    let time = std::env::args().len() > 1;
    std::thread::Builder::new().stack_size(1 << 28).spawn(move || run(time)).unwrap().join().unwrap();
}
