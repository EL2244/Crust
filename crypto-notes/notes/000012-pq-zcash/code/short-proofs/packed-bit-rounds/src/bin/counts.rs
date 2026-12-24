//! Proof sizes and circuit sizes of Section G. Every proof is made, verified and compared with the computed size.
use prover::{circuit::*, recursion::*};
use skew::demo::*;

fn main() {
    let w = wallet_shape();
    let mut rows: Vec<(&str, Vec<[usize; 6]>)> = [
        "wallet proof and its verifier", "2-to-1 of wallet proofs", "2-to-1", "16-to-1", "8-to-1", "first wrap",
        "block proof",
    ]
    .map(|n| (n, vec![]))
    .into();
    for s in 0..3 {
        let sh: Vec<Shape> = (0..4).map(|m| shape(m, FIT[s][m])).collect();
        let mut row = 0;
        for nodes in [binary_tree(&sh[0]), wide_tree(&sh[1..])] {
            let a = Any::new(s, wallet_circuit(&w), nodes.clone());
            let mut have: Vec<Agg> = (0..3).map(|i| a.wallet(i, false)).collect();
            let mut put = |p: &Agg, sh: &Shape, n: &Count, c: &Circuit| {
                let (max, pairs) = size(s, sh);
                let d = max - 8 * p.proof.len();
                assert!(a.verify(p) && d % 32 == 0 && d <= 32 * pairs);
                rows[row].1.push([
                    max - 8 * pairs + 8 * p.acc.len(),
                    8 * p.acc.len(),
                    n.hash,
                    n.mul + n.dot,
                    n.mul + dot_products(c),
                    c.nnz(),
                ]);
                row += 1;
            };
            if nodes.len() == 2 {
                let (n, c) = a.wallet_verifier();
                put(&have[0], &w, &n, &c);
            }
            for (id, nd) in &nodes {
                let p = a.merge(*id, &a.children(*id, &have), false).unwrap();
                put(&p, &nd.sh, &a.reg().n[*id], a.reg().c[*id].as_ref().unwrap());
                have.push(p);
            }
        }
    }
    println!("The wallet circuit has {} hash calls. Figures are base / control / skew.", w.cap() - w.zb() - 1);
    println!("Field elements before the rows are combined: {:?}", [0, 1, 2].map(|s| front_elements(s, &w)));
    for (name, r) in &rows {
        println!("{name}");
        for (i, q) in [
            "mean bytes, with accumulator", "accumulator bytes", "hash calls", "gates", "products",
            "stored matrix entries",
        ]
        .iter()
        .enumerate()
        {
            if r[1][i] > 0 {
                println!(
                    "  {:30}{} / {} / {}   skew against control {:+.1}%",
                    q,
                    r[0][i],
                    r[1][i],
                    r[2][i],
                    100. * (r[2][i] as f64 / r[1][i] as f64 - 1.)
                );
            }
        }
    }
}
