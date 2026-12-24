//! Checks that altered proofs and cheating provers are rejected, both directly and as inputs to a recursive step.
use pin::{cx::*, field::*, prove::*, rec::*, verify::*};
use rayon::prelude::*;
use std::collections::BTreeMap;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let s = Shape::parse(&a[1]);
    let ell: usize = a[2].parse().unwrap();
    let y = Sys::new(&s, ell, 0);
    let l0 = y.leaf(&[1], &[2], &[1; 4]);
    let l1 = y.leaf(&[5], &[3], &[2; 4]);
    macro_rules! ch {
        ($a:expr,$b:expr) => {
            vec![$a, $b][..ell].to_vec()
        };
    }
    let mut o = y.rerand(&ch!(&l0, &l1), &[3; 4]).unwrap();
    for i in 0..5 {
        let p = y.rerand(&ch!(&o, &l1), &[4 + i; 4]).unwrap();
        assert!(y.check(&p).0);
        if ell == 1 {
            assert!(p.x == l0.x);
        }
        let c = p.pf.chunks(2).filter(|w| w.len() == 2 && w[0] > 65535 && o.pf.windows(2).any(|v| v == *w)).count();
        println!("hop {} ok, 8-byte strings shared with child: {}", i + 2, c);
        o = p;
    }
    let r: Vec<_> = (0..o.pf.len())
        .into_par_iter()
        .map(|i| {
            let mut p = Obj { c: o.c, x: o.x, pf: o.pf.clone() };
            p.pf[i] ^= 1 << (i * 7 % 32);
            let r = y.check(&p);
            (r.0, r.1)
        })
        .collect();
    let mut m = BTreeMap::new();
    for x in &r {
        *m.entry(*x).or_insert(0) += 1;
    }
    println!("one bit flipped in each of {} words: {:?}", r.len(), m);
    for (name, c, x) in [("type 0", 0, o.x), ("type 2", 2, o.x), ("another statement", 1, [9; 8])] {
        println!("checked as {name}: check {}", y.check(&Obj { c, x, pf: o.pf.clone() }).0);
    }
    for n in [0, o.pf.len() - 1, o.pf.len() + 1] {
        let mut p = Obj { c: o.c, x: o.x, pf: o.pf.clone() };
        p.pf.resize(n, 0);
        assert!(!y.check(&p).0 && y.rerand(&ch!(&p, &l1), &[3; 4]).is_none());
    }
    let co = Coins::new(&s, &[77; 4]);
    for (c, n) in [
        (1, "advice bit flipped after trace"),
        (2, "triple product cell wrong"),
        (3, "tree commits another word"),
        (4, "hints false but final equation true"),
    ] {
        let w = y.recw(&ch!(&o, &l1), &co).0;
        let p = y.fin(1, w, &co, &Opt { cheat: c, ..Default::default() }).0;
        let r = y.check(&p);
        let again = y.recw(&ch!(&p, &l1), &co).0;
        let ok = again.ok;
        let q = y.fin(1, again, &co, &Opt::default()).0;
        let r2 = y.check(&q);
        println!("{}: check {} ({}); Rerand accepts {}; forced wrap check {} ({})", n, r.0, r.1, ok, r2.0, r2.1);
    }
    // a forced wrap runs the recursive prover on a bad input anyway: the circuit must reject whatever the verifier
    // rejects
    let n = o.pf.len();
    let ix: Vec<usize> = (0..40).map(|i| (i * n / 40 + i * i) % n).collect();
    let bad = ix
        .par_iter()
        .filter(|&&i| {
            let mut p = Obj { c: o.c, x: o.x, pf: o.pf.clone() };
            p.pf[i] ^= 2;
            let w = y.recw(&vec![&p, &l1][..ell], &co).0;
            assert!(!w.ok);
            y.check(&y.fin(1, w, &co, &Opt::default()).0).0
        })
        .count();
    println!("forced wraps of 40 tampered children accepted: {}", bad);
    // inputs that fail only the check of g or of g2 at the queries (cheats 5 and 6)
    for (c, n) in [(5, "g altered (pin fails only)"), (6, "g2 altered off the zeta positions")] {
        let w = y.recw(&ch!(&o, &l1), &co).0;
        let p = y.fin(1, w, &co, &Opt { cheat: c, ..Default::default() }).0;
        let r = y.check(&p);
        let q = y.fin(1, y.recw(&vec![&p, &l1][..ell], &co).0, &co, &Opt::default()).0;
        let r2 = y.check(&q);
        println!("{}: check {} ({}); forced wrap {} ({})", n, r.0, r.1, r2.0, r2.1);
    }
    // hash-input words of the recursive circuit with a bit that no atom reads
    let w = y.recw(&ch!(&o, &l1), &co).0;
    let c = &y.pk.ci[1];
    let mut used = vec![0u32; w.w.len()];
    for at in &c.atoms {
        for u in at {
            let m = if (u.1 as usize) < c.types.len() {
                (0..32).fold(0, |m, v| if c.types[u.1 as usize][v] != F::O { m | 1 << v } else { m })
            } else {
                !0
            };
            used[u.0 as usize] |= m;
        }
    }
    let free: Vec<usize> =
        (0..c.used).flat_map(|b| (0..26).map(move |o| HB + 113 * b + o)).filter(|u| used[*u] != !0).collect();
    println!(
        "hash-input words not fully wired: {} (nonces expected: {})",
        free.len(),
        ell * (4 * (s.nir() + 8) + s.ry().len() + s.rw().len() + 11)
    );
}
