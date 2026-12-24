//! One proof of a circuit of hash calls and glue, against the verifier, with hints from plain sums.
use prover::{block::*, cx::Cx, field::*, hash::*, matrix::*, node::Frames, prove::*, shape::*, verify::*};

/// Hints by the definitions.
struct Plain<'a>(&'a Circuit);
impl Hints for Plain<'_> {
    fn bits(&mut self, _: bool, rows: &[F], z: F, alpha: F, ell: &[F], s: &[F]) -> F {
        let (n, e) = (left_mul([alpha, alpha * alpha, F::ONE], &lagrange(z, 6), &eq_table(rows, F::ONE)), eq_table(ell, F::ONE));
        (0..1 << 14).fold(F::ZERO, |t, i| t + n[i] * s[i >> 8] * e[i & 255])
    }
    fn glue(&mut self, coef: &[F], rows: &[F], cols: &[F]) -> F {
        let (er, ec, mut t) = (eq_table(rows, F::ONE), eq_table(cols, F::ONE), F::ZERO);
        (0..NS).for_each(|s| self.0.entries(s, |r, c, v| t += coef[s] * er[r] * *v * ec[c as usize]));
        t
    }
}
#[path = "common/sample.rs"]
mod sample;
use sample::sample;

fn accepts(c: &Circuit, key: &Dg, x: &[u64; 8], p: &[u64]) -> bool {
    let mut cx = Cx::native();
    let (k, x) = (cx.cd(key), x.map(|w| cx.ck(w)));
    verify(&mut cx, &c.sh, &k, &x, p, &mut Plain(c));
    cx.ok
}
#[test]
fn pool_and_seal() {
    for (sh, words) in [(Shape::pool(), 9943), (Shape::seal(), 7315)] {
        let ((c, t), key) = (sample(&sh), [7, 8, 9, 10]);
        let (mut pr, x) = (Prover::new(c), t.statement(&sh));
        let coins = || sh.zk.then(|| Coins::from_key(&sh, &[3; 8]));
        let p = prove(&pr, &key, t.clone(), coins(), 0).unwrap();
        assert_eq!(p.len(), words);
        let mut salted = t.clone();
        assert!(pr.salt(&mut salted, &[1, 2, 3, 4]));
        let q = prove(&pr, &key, salted, coins(), 1).unwrap();
        assert!(q[..4] != p[..4] && accepts(&pr.circuit, &key, &x, &q));
        let mut stored = vec![];
        pr.packed.write(&mut stored);
        assert!(prove(&Prover::stored(5, &sh, &stored), &key, t.clone(), coins(), 0).unwrap() == p);
        assert!(accepts(&pr.circuit, &key, &x, &p));
        for i in (0..words).step_by(97) {
            let mut q = p.clone();
            q[i] ^= 1 << (i % 64);
            assert!(!accepts(&pr.circuit, &key, &x, &q), "word {i}");
        }
        let mut y = x;
        y[2] ^= 1;
        assert!(!accepts(&pr.circuit, &key, &y, &p));
        for j in [167, 177, 181, 195, 197] {
            let mut u = t.clone();
            u.block_mut(1001)[j] ^= 1 << 60;
            assert_eq!(prove(&pr, &key, u.clone(), coins(), 0), Err(Stop::Invalid));
            pr.force = true;
            assert!(!accepts(&pr.circuit, &key, &x, &prove(&pr, &key, u, coins(), 0).unwrap()));
            pr.force = false;
        }
    }
}
#[test]
fn other_last_levels() {
    for v in [Variant::CubeRoot, Variant::Johnson, Variant::Unique] {
        for sh in &Shape::variant(v)[..2] {
            let ((c, t), key) = (sample(sh), [7, 8, 9, 10]);
            let (pr, x) = (Prover::new(c), t.statement(sh));
            let mut p = prove(&pr, &key, t, sh.zk.then(|| Coins::from_key(sh, &[3; 8])), 0).unwrap();
            assert_eq!(p.len(), Frames::proof_words(sh));
            assert!(accepts(&pr.circuit, &key, &x, &p), "{v:?}");
            let n = p.len() - 1;
            p[n] ^= 1;
            assert!(!accepts(&pr.circuit, &key, &x, &p));
        }
    }
}
