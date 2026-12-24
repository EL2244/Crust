//! Measures the unit costs of the linear model of proving time, on one core:
//! a nonce directly, and the others by least squares over shapes with longer and shorter codes.
use prover::{hash::*, prove::*, shape::*};
use std::time::Instant;

#[path = "../../../recursive-proof/prover/tests/common/sample.rs"]
mod sample;

/// The median time of a proof, in ms.
fn proving_ms(sh: &Shape) -> f64 {
    let (circuit, table) = sample::sample(sh);
    let prover = Prover::new(circuit);
    let mut times: Vec<f64> = (0..7)
        .map(|_| {
            let (table, start) = (table.clone(), Instant::now());
            prove(&prover, &[7, 8, 9, 10], table, sh.zk.then(|| Coins::from_key(sh, &[3; 8])), 0).unwrap();
            start.elapsed().as_secs_f64() * 1e3
        })
        .collect();
    times.sort_by(f64::total_cmp);
    times[times.len() / 2]
}
fn nonce_ms() -> f64 {
    let (mut tried, start) = (0, Instant::now());
    for i in 0..64 {
        tried += Transcript::new(i, &[1, 2, 3, 4]).grind(&[i], 20, 0).unwrap();
    }
    start.elapsed().as_secs_f64() * 1e3 / tried as f64
}
/// What the model counts: coded words with 16 more for each column, blocks, and masked columns.
fn counts(sh: &Shape) -> [f64; 3] {
    let columns = |l: usize| sh.lv[l].t << sh.lv[l].d;
    let words: usize = (0..sh.lv.len()).map(|l| columns(l) * (sh.leaf(l) + 16)).sum();
    [words as f64, sh.cap() as f64, (sh.zk as usize * columns(0)) as f64]
}
/// Minimizes the sum of squared relative errors.
fn fit(rows: &[([f64; 3], f64)]) -> [f64; 3] {
    let mut m = [[0.0; 4]; 3];
    for (x, t) in rows {
        for i in 0..3 {
            (0..3).for_each(|j| m[i][j] += x[i] * x[j] / (t * t));
            m[i][3] += x[i] / t;
        }
    }
    for i in 0..3 {
        let pivot = m[i].map(|v| v / m[i][i]);
        for j in 0..3 {
            m[j] = if j == i { pivot } else { std::array::from_fn(|k| m[j][k] - m[j][i] * pivot[k]) };
        }
    }
    m.map(|r| r[3])
}
fn main() {
    let mut rows = vec![];
    for v in [Variant::Seeded, Variant::Johnson, Variant::CubeRoot, Variant::Unique] {
        for (sh, name) in Shape::variant(v).iter().zip(["mergeable", "block"]) {
            for longer in [0, 1, 2] {
                let mut sh = Shape { gf: 0, ..sh.clone() };
                for l in &mut sh.lv {
                    (l.g, l.d) = (1, l.d.min(14) - 1 + longer);
                }
                if (0..sh.lv.len()).all(|l| sh.lv[l].t << sh.lv[l].d > sh.dim(l) + 256) {
                    rows.push((format!("{v:?} {name}, codes times {}", 0.5 * (1 << longer) as f64), counts(&sh), proving_ms(&sh)));
                }
            }
        }
    }
    let [word, block, mask] = fit(&rows.iter().map(|r| (r.1, r.2)).collect::<Vec<_>>());
    println!("shape without grinding: coded words, blocks, ms measured, ms by the fit");
    for (name, x, t) in &rows {
        println!("{name}: {} {} {t:.0} {:.0}", x[0], x[1], word * x[0] + block * x[1] + mask * x[2]);
    }
    println!("word {:.2} ns, nonce {:.2} ns, block {:.1} us", word * 1e6, nonce_ms() * 1e6, block * 1e3);
    println!("a masked column costs {:.0} words more than its width", mask / word);
}
