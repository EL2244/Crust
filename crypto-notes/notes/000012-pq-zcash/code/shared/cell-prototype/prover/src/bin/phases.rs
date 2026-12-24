//! phases SHAPE [RUNS]: time of each phase of a proof that fills the shape, with the plain and the tuned kernels,
//! and a test that both give the same bytes.
use prover::{circuit::*, hash::*, prove::*, tuned, verify::*};
use std::time::Instant;

/// Merkle paths with hidden positions, with the products, sums of products and comparisons of a recursive step.
/// Wide shapes have no adder, so they leave the comparisons out.
fn load(c: &mut Cx, wide: bool, n: usize, s: u64) {
    let (mut x, k, z) = (c.digest(&[s, 2, 3, 4]), c.cd(&[5, 6, 7, 8]), Kv::default());
    let mut e = Fv::pack(&x[..3]);
    for i in 0..n {
        let b = c.bit(x[0].v() & 1 == 1);
        let y = c.node2k(&z, &k, &x, &b, &[i as u64, s, 1, 2]);
        let f = Fv::pack(&y[..3]);
        let g = c.mul_add(&e, &f, &e);
        e = c.mul(&g, &f);
        if i % 3 == 0 {
            e = c.dot((0..8).map(|j| (if j % 2 == 0 { &e } else { &g }, &f)), &g);
        }
        if i % 64 == 0 && !wide {
            c.less(&x, &y);
        }
        x = y;
    }
    let t = c.word(s);
    c.enforce(&e, &Fv::default(), &Fv::default());
    for i in 0..4 {
        c.public(1 + i, &x[i].xor(&t));
    }
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (sh, runs) = (Shape::parse(&a[1]), a.get(2).map_or(15, |x| x.parse().unwrap()));
    let n = sh.cap() - sh.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &sh);
    load(&mut c, sh.wide(), n, 1);
    println!("shape {} bits {:.2} circuit {:?}", a[1], sh.bits(), c.n);
    let ci = c.finish().1.unwrap();
    let only = std::env::var("ONLY").ok();
    let mut digests = vec![];
    for on in [false, true] {
        if only.as_deref().is_some_and(|o| (o == "tuned") != on) {
            continue;
        }
        tuned::set(on);
        let (mut all, mut total, mut check, mut d) = (vec![], vec![], vec![], vec![]);
        for it in 0..runs + 1 {
            tuned::laps();
            let t = Instant::now();
            let mut c = Cx::new(Mode::Witness, &sh);
            load(&mut c, sh.wide(), n, 7 + it);
            let w = c.finish().0;
            let x = w.x;
            tuned::lap("witness", t.elapsed().as_secs_f64() * 1e3);
            let p = prove_dbg(&ci, &ci.vk, w, &[it, 2, 3, 4], false, &mut Dbg::default()).unwrap();
            let tp = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            assert!(verify(&ci, &x, &p).0);
            d.push(plain(&p));
            if it > 0 {
                check.push(t.elapsed().as_secs_f64() * 1e3);
                total.push(tp);
                all.push(tuned::laps());
            }
        }
        let least = |v: &[f64]| v.iter().cloned().fold(f64::MAX, f64::min);
        let mean = total.iter().sum::<f64>() / total.len() as f64;
        print!("{}: least {:.1} mean {mean:.1} median {:.1} verify {:.2}; by phase:", ["plain", "tuned"][on as usize], least(&total), median(total), median(check));
        for i in 0..all[0].len() {
            let v: Vec<f64> = all.iter().map(|l| l[i].1).collect();
            print!(" {} {:.1}", all[0][i].0, if all[0][i].0 == "grind" { v.iter().sum::<f64>() / v.len() as f64 } else { least(&v) });
        }
        println!();
        digests.push(d);
    }
    if digests.len() == 2 {
        assert!(digests[0] == digests[1], "the kernels changed a proof");
        println!("same bytes");
    }
}
