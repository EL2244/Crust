// With all challenges fixed, the K-affine hull of the verifier's view must have full dimension minus the public
// relations.
use native_seal::{circuit::*, field::*, oracle::*, leaf::*, leaf_prove::*, seal::*};
use rayon::prelude::*;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 2 {
        eprintln!("usage: view_rank SHAPE");
        std::process::exit(2)
    }
    let sh = shape(&a[1]);
    let pa = Par { g: [0; R] };
    FIXED.store(true, std::sync::atomic::Ordering::Relaxed);
    let n = (1 << sh.nb) - sh.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &sh);
    demo(&mut c, n, 1);
    let ci = c.finish().1.unwrap();
    let np: usize = 3 * lens(&sh).iter().sum::<usize>();
    let nf = 3 << sh.m(1);
    let view = |i: u64| {
        let mut c = Cx::new(Mode::Witness, &sh);
        demo(&mut c, n, 7);
        let w = c.finish().0;
        let x = w.x;
        let (s, b) = prove_leaf(&ci, &pa, w, &[i, 1, 2, 3], 0, false);
        let r = derive(&ci, &pa, &x, &s).unwrap();
        let e: Vec<u64> = check(&mut Cx::native(), &sh, &r.co.q0, &r.co.q1, &b).iter().map(|k| k.v()).collect();
        let l = weights(&sh, &r, &point(&sh, &mut G::new(&[]))).0.len();
        [&e[..np], &e[np + 3 + 3 * sh.lanes..l], &b[b.len() - 2 * nf..b.len() - nf]].concat()
    };
    let v0 = view(0);
    let n = v0.len();
    let mut m: Vec<Vec<u64>> =
        (1..n as u64 + 1).into_par_iter().map(|i| view(i).iter().zip(&v0).map(|(a, b)| a ^ b).collect()).collect();
    let mut r = 0;
    for c in 0..n {
        let Some(p) = (r..n).find(|&i| m[i][c] != 0) else { continue };
        m.swap(r, p);
        let (top, rest) = m.split_at_mut(r + 1);
        let q = &top[r];
        let iv = kinv(q[c]);
        rest.par_iter_mut().for_each(|w| {
            let s = kmul(w[c], iv);
            if s != 0 {
                for j in c..n {
                    w[j] ^= kmul(s, q[j]);
                }
            }
        });
        r += 1;
    }
    println!("words {} rank {} expected {}", n, r, n - 15 - 3 * sh.lv[1].t);
}
