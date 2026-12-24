//! baseline RUN -- the base system's prover on the merge circuits (Sections J and K). Times are medians of warm runs.
//! Runs: small14, small56, large44, large148-36 (three tiers but for the first), four (four children above 56 small proofs), two.
use base::circuit::{Cx, Shape}; use base::recursion::*; use base::{prove::prove, verify::verify_in}; use wide::merge::*;
// the output of baseline_shapes.py
const S256: &str = "14,52,2,0,0,0,256,6,9,242,18,4,9,71,18,4,9,37,14";
const S704: &str = "16,52,2,0,0,0,704,6,11,194,18,4,11,63,18,4,11,35,14";
const S1024: &str = "16,52,2,0,0,0,1024,6,11,242,18,4,11,71,18,4,11,37,14";
const S720: &str = "16,52,2,0,0,0,720,6,11,197,18,4,11,64,18,4,11,35,14";
const S936: &str = "16,52,2,0,0,0,936,6,11,246,18,4,11,77,18,4,11,42,14";
const S800: &str = "16,52,2,0,0,0,800,6,11,225,18,4,11,74,18,4,11,41,14";
// the higher-rate merge of two, from Section H of the base system's page
const TWO: &str = "12,52,1,0,0,0,512,6,11,70,19,5,11,32,17";
fn calls(r: &Registry, a: &Agg) -> usize { let mut c = Cx::native(); let key = c.cd(&r.key); let mut h = header(a.acc.len()); h.fresh(&mut c, &[&r.key[..], &a.stmt, &a.acc].concat());
    let x = std::array::from_fn(|i| if i < 4 { h.st[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) }); verify_in(&mut c, r.c[a.id].as_ref().unwrap(), key, &x, &a.proof); c.n.hash }
fn main() { keep_memory(); let run = std::env::args().nth(1).expect("usage: baseline RUN");
    // nodes 2, 3, ...: (children, takes proofs of two circuits, bits of the circuit number in the accumulated claim, shape)
    let (kind, nodes): (_, Vec<(usize, bool, usize, &str)>) = match &run[..] {
        "small14" => ("small", vec![(14, false, 1, S256)]),
        "small56" => ("small", vec![(56, false, 1, S1024), (8, false, 2, S704), (8, false, 2, S704)]),
        "large44" => ("large", vec![(44, false, 1, S1024), (8, false, 2, S720), (8, false, 2, S720)]),
        "large148-36" => ("large148", vec![(36, false, 1, S936), (8, false, 2, S800), (8, false, 2, S800)]),
        "four" => ("small", vec![(56, false, 1, S1024), (4, false, 2, S704), (4, false, 2, S704)]),
        "two" => ("large", vec![(2, false, 2, TWO), (2, true, 2, TWO)]),
        _ => panic!("unknown run") };
    let nd = nodes.iter().enumerate().map(|(i, n)| (i + 2, Node { sh: Shape::parse(n.3), k: n.0, child: i + 1, two: n.1, ib: n.2 })).collect();
    let r = registry(vec![(1, wallet_circuit(&wallet_shape(kind)))], nd); let mut have = wallet_proofs(r.c[1].as_ref().unwrap(), 1, 3);
    for (i, n) in nodes.iter().enumerate() { let id = i + 2; let ci = r.c[id].as_ref().unwrap(); let ch: Vec<&Agg> = (0..n.0).map(|j| &have[j % have.len()]).collect(); reset_peak();
        let all = median(5, || { aggregate(&r, id, &ch, false).unwrap(); }); let mem = peak(); let wit = median(5, || { witness(&r, id, &ch).unwrap(); });
        let (w, mut a) = witness(&r, id, &ch).unwrap(); let used = w.used; a.proof = prove(ci, &r.key, w, &[0; 4], false).unwrap(); let v = median(9, || assert!(verify_agg(&r, &a, 8)));
        println!("{run} tier {} children {} bits {:.2} calls {} blocks {used} of {} entries {} total {all:.3} s witness {wit:.3} s verify {:.1} ms verifier calls {} bytes {} memory {mem} MB",
            i + 1, n.0, ci.sh.bits(), r.n[id].hash, ci.sh.cap(), ci.nnz(), v * 1e3, calls(&r, &a), 8 * a.proof.len()); have = vec![a]; } }
