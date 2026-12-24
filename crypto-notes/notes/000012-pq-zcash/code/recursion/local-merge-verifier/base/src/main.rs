//! Times the base proof alone, on a sample circuit that fills the table, at each shape on standard input.
use prover::{block::*, cx::Cx, field::*, matrix::*, prove::*, shape::Shape, verify::*};
use std::time::Instant;
#[path = "../../../../shared/recursive-proof/prover/tests/common/sample.rs"]
mod sample;

/// The hint on the bit matrices is computed. The hint on the glue is computed once and then repeated,
/// since cost.py prices that pass from the number of entries.
struct Known<'a>(&'a Circuit, Option<F>);
impl Hints for Known<'_> {
    fn bits(&mut self, _: bool, rows: &[F], z: F, alpha: F, ell: &[F], s: &[F]) -> F {
        let (n, e) =
            (left_mul([alpha, alpha * alpha, F::ONE], &lagrange(z, 6), &eq_table(rows, F::ONE)), eq_table(ell, F::ONE));
        (0..1 << 14).fold(F::ZERO, |t, i| t + n[i] * s[i >> 8] * e[i & 255])
    }
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F {
        let c = self.0;
        *self.1.get_or_insert_with(|| {
            let (er, ec, mut t) = (eq_table(rows, F::ONE), eq_table(cols, F::ONE), F::ZERO);
            (0..NS).for_each(|s| c.entries(s, |r, j, v| t += coef[s] * er[r] * *v * ec[j as usize]));
            t
        })
    }
}
fn median(mut f: impl FnMut(u64)) -> f64 {
    let mut t: Vec<f64> = (0..5).map(|i| (Instant::now(), f(i)).0.elapsed().as_secs_f64()).collect();
    t.sort_by(f64::total_cmp);
    t[2]
}
fn main() {
    prover::keep_memory();
    for line in std::io::stdin().lines().map(Result::unwrap) {
        let sh = Shape::from_words(&line.split(',').map(|w| w.parse().unwrap()).collect::<Vec<u64>>());
        let (c, t) = sample::sample(&sh);
        let (pr, x, mut proof) = (Prover::new(c), t.statement(&sh), vec![]);
        let proving = median(|i| {
            proof = prove(&pr, &[7; 4], t.clone(), sh.zk.then(|| Coins::from_key(&sh, &[i; 8])), i).unwrap()
        });
        let mut hints = Known(&pr.circuit, None);
        let checking = median(|_| {
            let mut cx = Cx::native();
            let (k, x) = (cx.cd(&[7; 4]), x.map(|w| cx.ck(w)));
            verify(&mut cx, &sh, &k, &x, &proof, &mut hints);
            assert!(cx.ok);
        });
        println!("{line} {} words, prove {proving:.3} s, verify {checking:.4} s", proof.len());
    }
}
