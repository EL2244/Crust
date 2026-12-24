use native_seal::{block::*, circuit::*, field::*, leaf::*, leaf_prove::*, seal::*};
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 5 && a.len() != 6 {
        eprintln!("usage: aggregate SHAPE GRIND SEAL k [negative]");
        std::process::exit(2)
    }
    let (ls, pa, sh) = (shape(&a[1]), par(&a[2]), shape(&a[3]));
    let k: usize = a[4].parse().unwrap();
    let n = (1 << ls.nb) - ls.zb() - 1;
    let mut c = Cx::new(Mode::Setup, &ls);
    demo(&mut c, n, 1);
    let s = sealer(c.finish().1.unwrap(), &sh, 11, k);
    println!("seal circuit {:?} exposed/leaf {}", s.n, s.pos.len());
    let wit = |i: u64| {
        let mut c = Cx::new(Mode::Witness, &ls);
        demo(&mut c, n, 9 + i);
        c.finish().0
    };
    let lv: Vec<_> = (0..k as u64)
        .map(|i| {
            let w = wit(i);
            let x = w.x;
            let (st, b) = prove_leaf(&s.leaf, &pa, w, &[i; 4], 0, false);
            (x, st, b)
        })
        .collect();
    let recs = || lv.iter().map(|l| derive(&s.leaf, &pa, &l.0, &l.1).unwrap()).collect::<Vec<_>>();
    let r = recs();
    let b: Vec<&[u64]> = lv.iter().map(|l| &l.2[..]).collect();
    let t = Instant::now();
    let p = seal(&s, &r, &b, false, true).unwrap();
    let tp = t.elapsed().as_secs_f64();
    let (mut tm, mut tv, mut td) = ([1e9f64; 2], 1e9f64, 1e9f64);
    for _ in 0..5 {
        let t = Instant::now();
        let r = recs();
        td = td.min(t.elapsed().as_secs_f64());
        let mut m = [0.; 2];
        assert!(verify_seal(&s, &r, &p, &mut m));
        tv = tv.min(t.elapsed().as_secs_f64());
        tm = [tm[0].min(m[0]), tm[1].min(m[1])];
    }
    println!("k {} bytes {} + {}", k, p.proof.len() * 8, p.def.len() * 24);
    eprintln!(
        "\ntime: prove {:.0} ms, verify {:.1} ms, of which per leaf {:.0} us (derive {:.0}) and the rest {:.1} ms; peak {:.0} MB, {:.1} per leaf",
        tp * 1e3,
        tv * 1e3,
        (td + tm[1]) * 1e6 / k as f64,
        td * 1e6 / k as f64,
        (tv - td - tm[1]) * 1e3,
        peak_mb(),
        peak_mb() / k as f64
    );
    if a.len() < 6 {
        return;
    }
    let v = |r: &[Rec], p: &Seal| verify_seal(&s, r, p, &mut [0.; 2]);
    let mut r2 = r.clone();
    r2[1] = derive_raw(&s.leaf, &pa, &xdig(&lv[1].0), &lv[1].1, r[1].y).unwrap();
    assert!(v(&r2, &p));
    r2[1].y += F::ONE;
    assert!(!v(&r2, &p));
    println!("inactive record ok");
    let mut r2 = r.clone();
    r2.swap(0, 1);
    assert!(!v(&r2, &p));
    for i in (0..p.def.len()).step_by(7) {
        let mut q = p.clone();
        q.def[i] += F::ONE;
        assert!(!v(&r, &q));
    }
    for i in (0..p.proof.len()).step_by(997) {
        let mut q = p.clone();
        q.proof[i] ^= 2;
        assert!(!v(&r, &q));
    }
    let (x, st, _) = &lv[0];
    let z = Par { g: [0; R] };
    let w = wit(0);
    let (s0, mut b0) = prove_leaf(&s.leaf, &z, w, &[5; 4], 0, false);
    assert!(relay(&s.leaf, &z, x, &s0, &b0, &[1]).0);
    for i in (0..b0.len()).step_by(53) {
        b0[i] ^= 1 << (i % 64);
        assert!(!relay(&s.leaf, &z, x, &s0, &b0, &[1]).0, "{i}");
        b0[i] ^= 1 << (i % 64);
    }
    for i in 1..8 {
        let mut y = *x;
        y[i] ^= 1;
        assert!(!relay(&s.leaf, &z, &y, &s0, &b0, &[1]).0);
    }
    for i in 0..R {
        let mut q = s0.clone();
        q.d[i][0] ^= 1;
        assert!(!relay(&s.leaf, &z, x, &q, &b0, &[1]).0);
        let mut q = s0.clone();
        q.n[i] ^= 1;
        assert!(!relay(&s.leaf, &z, x, &q, &b0, &[1]).0);
    }
    let mut q = st.clone();
    q.n[0] += 1;
    assert!(derive(&s.leaf, &pa, x, &q).is_none());
    for ch in 0..6 {
        let (s1, b1) = prove_leaf(&s.leaf, &z, wit(0), &[6; 4], ch, false);
        assert!(relay(&s.leaf, &z, x, &s1, &b1, &[2]).0); // cheat edits are no-ops on a true witness
        for kind in 0..5 {
            let mut w = wit(0);
            let o = (ls.zb() + 7) * ls.stride();
            match kind {
                1 => w.w[o + J_K] ^= 1,
                2 => w.w[o + J_T] ^= 1,
                3 => w.x[2] ^= 4,
                4 => w.w[o + J_CTL] ^= 1,
                _ => {}
            }
            let y = w.x;
            let (s1, b1) = prove_leaf(&s.leaf, &z, w, &[7; 4], ch + if kind == 0 { 100 } else { 0 }, false);
            assert!(!relay(&s.leaf, &z, &y, &s1, &b1, &[3]).0, "{ch} {kind}");
            if ch > 0 {
                for off in 1..5 {
                    assert_eq!(
                        relay_without(&s.leaf, &z, &y, &s1, &b1, &[3], off).0,
                        off == [0, 1, 2, 3, 3, 4][ch],
                        "{ch} {kind} {off}"
                    );
                }
            }
        }
    }
    for ch in [103, 104, 105] {
        let (s1, b1) = prove_leaf(&s.leaf, &pa, wit(0), &[8; 4], ch, false);
        let mut r2 = r.clone();
        r2[0] = derive(&s.leaf, &pa, x, &s1).unwrap();
        let mut b2 = b.clone();
        b2[0] = &b1;
        assert!(!v(&r2, &seal(&s, &r2, &b2, true, false).unwrap()));
    }
    println!("negative tests ok");
}
