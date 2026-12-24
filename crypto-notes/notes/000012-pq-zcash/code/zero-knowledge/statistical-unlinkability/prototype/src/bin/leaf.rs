use reproof::{circuit::*, hash::*, prove::*, verify::*};
use std::time::Instant;
pub fn demo(c: &mut Cx, n: usize, s: u64) {
    // Merkle paths with private positions, comparisons and sums
    let mut acc = c.digest(&[s, 2, 3, 4]);
    let mut tot = c.word(5);
    let z = c.ck(0);
    for i in 0..n {
        let p = (acc[0].v() % 3) as usize;
        let e1 = c.bit(p == 1);
        let e2 = c.bit(p == 2);
        c.enforce(e1.f(), e2.f(), z.f());
        let t = c.ck(tweak(T_APP, 0, 0, i as u64));
        let nx = c.node(&t, &acc, &e1, &e2, [&[i as u64, s, 1, 2], &[9, 9, s, i as u64]]);
        if i % 24 == 0 {
            let l = c.less(&acc, &nx);
            tot = c.alu(&tot, &nx[1], &l).0;
        }
        acc = nx;
    }
    acc[0] = acc[0].xor(&tot);
    c.publish_or_preimage(&std::array::from_fn(|i| acc[i].v()), &acc, [0; 12], &[0; 4]);
}
/// leaf SHAPE  -- proves and checks a leaf circuit that fills the shape; medians of 21 runs, and the time of each phase on standard error
fn main() {
    let sh = Shape::parse(&std::env::args().nth(1).unwrap());
    let n = sh.cap() - sh.zb() - 2;
    let mut c = Cx::new(Mode::Setup, &sh);
    demo(&mut c, n, 1);
    eprintln!("circuit {:?} ok {}", c.n, c.ok);
    let ci = c.finish().1.unwrap();
    let (mut tp, mut tv, mut mx) = (vec![], vec![], 0);
    let median = |v: &mut Vec<f64>| {
        v.sort_by(f64::total_cmp);
        v[v.len() / 2] * 1e3
    };
    for it in 0..21 {
        let t = Instant::now();
        let mut c = Cx::new(Mode::Witness, &sh);
        demo(&mut c, n, 7 + it);
        let w = c.finish().0;
        let x = w.x;
        let p = prove(&ci, &ci.vk, w, &[it, 2, 3, 4], true).unwrap();
        tp.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        let (ok, cn) = verify(&ci, &x, &p);
        tv.push(t.elapsed().as_secs_f64());
        mx = mx.max(p.len());
        assert!(ok);
        if it == 20 {
            println!(
                "bits {:.2} n {} ok {} prove {:.0} ms verify {:.1} ms bytes {} verifier {:?}",
                sh.bits(),
                n + 1,
                ok,
                median(&mut tp),
                median(&mut tv),
                mx * 8,
                cn
            );
        }
    }
}
