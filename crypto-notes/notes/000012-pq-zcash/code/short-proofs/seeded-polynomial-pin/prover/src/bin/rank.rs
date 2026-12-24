//! Tests witness indistinguishability at one fixed sequence of challenges, by an exact rank computation.
//! The difference between the views of two witnesses must lie in the span of the prover's linear randomness.
use pin::{b3::comp, cx::*, field::*, matrix::*, prove::*, rec::*, verify::tw};
use rayon::prelude::*;
fn bv(v: &[u64]) -> Vec<u64> {
    let mut o: Vec<u64> = v.iter().flat_map(|x| comps(*x)).collect();
    o.resize((o.len() + 3) & !3, 0);
    o
}
struct Bas {
    p: Vec<(usize, Vec<u64>)>,
}
impl Bas {
    fn red(&self, v: &mut [u64], from: usize) {
        for (i, b) in &self.p[from..] {
            let c = v[*i];
            if c != 0 {
                axpy(v, b, c);
            }
        }
    }
    fn add(&mut self, mut vs: Vec<Vec<u64>>) {
        while !vs.is_empty() {
            let n0 = self.p.len();
            let mut bl = vs.split_off(vs.len().saturating_sub(96));
            bl.par_iter_mut().for_each(|v| self.red(v, 0));
            for mut v in bl {
                self.red(&mut v, n0);
                if let Some(i) = v.iter().position(|x| *x != 0) {
                    let c = kinv(v[i]);
                    for x in v.iter_mut() {
                        *x = kmul(*x, c);
                    }
                    self.p.push((i, v));
                }
            }
        }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    assert!(a.len() >= 4, "usage: rank SHAPE INPUTS SEED");
    let s = Shape::parse(&a[1]);
    let ell: usize = a[2].parse().unwrap();
    let fx: u64 = a[3].parse().unwrap();
    let y = Sys::new(&s, ell, 0);
    let cb = (ell > 0) as u32;
    let op = Opt { fixed: Some(fx), extra: 1, ..Default::default() };
    let c0 = Coins::new(&s, &[fx, 1, 0, 0]);
    let (l0, l1) = (y.leaf(&[1], &[2], &[1; 4]), y.leaf(&[1], &[3], &[2; 4]));
    let r1 = if ell == 1 { y.rerand(&[&l1], &[5; 4]).unwrap() } else { l1 };
    let mk = |b: usize, c: &Coins| {
        if ell == 0 { (y.appw(&[1], &[2 + b as u64], c), vec![]) } else { y.recw(&vec![[&l0, &r1][b]; ell], c) }
    };
    let run = |w: &Wit, c: &Coins| {
        let mut w = w.clone();
        w.w[81..HB].copy_from_slice(&c.y);
        prove(&y.pk, cb, w.clone(), &w.x, c, &op).unwrap()
    };
    let (w0, p0) = mk(0, &c0);
    let v0 = run(&w0, &c0);
    let xl = 2 * s.nk();
    let df = |a: &Out, b: &Out| bv(&a.view.iter().zip(&b.view).map(|(x, y)| x ^ y).collect::<Vec<_>>());
    let full = 2 * v0.view.len();
    // matched nonlinear coins for witness 1
    let mut c1 = Coins::new(&s, &[fx, 2, 0, 0]);
    c1.rho0 = c0.rho0.clone();
    let mut ds = vec![];
    let (w, p1) = mk(1, &c1);
    assert!(w.x == w0.x && w.ok);
    if ell > 0 {
        let mut v = [0u32; 26];
        v[0] = fx as u32;
        for i in 0..(s.kk() + 7) / 8 {
            v[25] = tw(1, 0, i);
            let o = comp(&v);
            v[..8].copy_from_slice(&o[..8]);
        }
        let e = F::w(&v);
        let l = lag(p0.len(), &[F::I, e, e.sq(), e.sq() * e, e.frob(2)]);
        let n = l.len() - 1;
        for j in 0..s.nc() {
            c1.rho0[j] += l[n].inv() * (0..n).fold(F::O, |m, i| m + l[i] * (p0[i][j] + p1[i][j]));
        }
    }
    let fix = |c: &mut Coins, skip: usize| {
        for st in [&[0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15][..], &[6, 7]] {
            let o = run(&mk(1, c).0, c);
            for &i in st {
                if i != skip {
                    let d = o.ends[i] + v0.ends[i];
                    c.pi[i] += if st.len() == 2 { d * (F::I + o.ee[i - 4]).inv() } else { d };
                }
            }
        }
        let w = mk(1, c).0;
        let o = run(&w, c);
        (w, o)
    };
    let mut c = c1.clone();
    let (w1, v1) = fix(&mut c, 99);
    assert!(v1.ends == v0.ends);
    ds.push(("honest", df(&v0, &v1)));
    let cm = c.clone();
    let mut c = c1.clone();
    ds.push(("one triple pad not matched", df(&v0, &fix(&mut c, 9).1)));
    if ell > 0 {
        let mut c = c1.clone();
        c.rho0[20] = c0.rho0[20];
        ds.push(("one deferral mask not matched", df(&v0, &fix(&mut c, 99).1)));
    }
    // linear coin columns; group ids
    let (k, t, w_) = (s.k(), s.t, s.w);
    let np = (t + 1) * w_ + 4 * s.npad();
    let mut ids = vec![];
    for i in 0..np {
        ids.push((0, i, 0));
    }
    for i in 0..4 * k {
        ids.push((1, i, 0));
        ids.push((1, i, 1));
    }
    for i in 0..s.kk() {
        ids.push((2, i, 0));
        ids.push((2, i, 1));
    }
    let bump = |c: &mut Coins, id: (usize, usize, usize), l: u64| {
        let e = if id.2 == 1 { kmul(l, tb().c[32]) } else { l };
        match id.0 {
            0 => c.off[id.1] ^= dec(l) as u32,
            1 => c.pm[id.1] ^= e,
            _ => c.u0[id.1] ^= e,
        }
    };
    let cols: Vec<Vec<u64>> = ids
        .par_iter()
        .map(|id| {
            let mut c = c0.clone();
            bump(&mut c, *id, 1);
            df(&v0, &run(&w0, &c))
        })
        .collect();
    let ny = if a.len() > 4 { a[4].parse().unwrap() } else { 136 };
    let ys: Vec<Vec<u64>> = (0..32 * ny)
        .into_par_iter()
        .map(|i| {
            let mut c = c0.clone();
            c.y[i / 32] ^= 1 << (i % 32);
            df(&v0, &run(&w0, &c))
        })
        .collect();
    // affine, B-linear, and the same map for witness 1 with other triples
    {
        let mut c = cm.clone();
        let mut e = vec![0; cols[0].len()];
        let r = pin::hash::prg(&[3; 4], 0, ids.len() + ys.len());
        for (i, id) in ids.iter().enumerate() {
            let l = enc(r[i] & 0xffffffff);
            bump(&mut c, *id, l);
            axpy(&mut e, &cols[i], l);
        }
        for i in 0..ys.len() {
            if r[ids.len() + i] & 1 == 1 {
                c.y[i / 32] ^= 1 << (i % 32);
                axpy(&mut e, &ys[i], 1);
            }
        }
        println!(
            "view words {} coins {}+{} bits; coin map identical and linear at (w1,pi1): {}",
            full - xl,
            ids.len(),
            ys.len(),
            e == df(&v1, &run(&w1, &c))
        );
    }
    let pad =
        |q: usize| move |i: &(usize, usize, usize)| i.0 == 0 && i.1 >= (t + 1) * w_ && (i.1 - (t + 1) * w_) / 4 == q;
    let n = s.nir();
    let jl = t + roww(&s, &vec![F::I; 9]).len();
    let gs: Vec<(&str, Box<dyn Fn(&(usize, usize, usize)) -> bool>)> = vec![
        ("instance-round pad", Box::new(pad(5))),
        ("state-round pad pass0", Box::new(pad(4 * n + 2))),
        ("state-round pad pass3", Box::new(pad(16 * (n + 7) - 3))),
        ("lincheck pad", Box::new(pad(16 * (n + 7) + 20))),
        ("filler", Box::new(move |i| i.0 == 0 && i.1 / w_ == t)),
        ("one tail column", Box::new(move |i| i.0 == 0 && i.1 < w_)),
        ("p off J", Box::new(move |i| i.0 == 1 && i.1 % 4 < 2 && i.1 / 4 >= jl)),
        ("m", Box::new(|i| i.0 == 1 && i.1 % 4 >= 2)),
        ("all of U0", Box::new(move |i| i.0 == 2)),
    ];
    let gi: Vec<usize> = ids.iter().map(|i| gs.iter().position(|g| g.1(i)).unwrap_or(99)).collect();
    for (len, nm) in [(full - xl, "t openings"), (full, "t+1 openings")] {
        let cut = |v: &Vec<u64>| {
            let mut v = v.clone();
            for x in &mut v[len..] {
                *x = 0;
            }
            v
        };
        let mut b = Bas { p: vec![] };
        b.add(cols.iter().zip(&gi).filter(|x| *x.1 == 99).map(|x| cut(x.0)).collect());
        let sq = |b: &Bas, v: Vec<Vec<u64>>| -> Vec<Vec<u64>> {
            let mut m = vec![true; v[0].len()];
            for p in &b.p {
                m[p.0] = false;
            }
            v.into_par_iter()
                .map(|mut v| {
                    b.red(&mut v, 0);
                    let mut o: Vec<u64> = v.iter().zip(&m).filter(|x| *x.1).map(|x| *x.0).collect();
                    o.resize((o.len() + 3) & !3, 0);
                    o
                })
                .collect()
        };
        let og: Vec<usize> = gi.iter().cloned().filter(|g| *g != 99).collect();
        let oc = sq(&b, cols.iter().zip(&gi).filter(|x| *x.1 != 99).map(|x| cut(x.0)).collect());
        let rest = sq(&b, ds.iter().map(|x| &x.1).chain(&ys).map(cut).collect());
        for drop in std::iter::once(99).chain(0..if len < full { gs.len() } else { 0 }) {
            let mut b2 = Bas { p: vec![] };
            b2.add(oc.iter().zip(&og).filter(|x| *x.1 != drop).map(|x| x.0.clone()).collect());
            let r = sq(&b2, rest.clone());
            let nz: Vec<usize> = (0..r[0].len()).filter(|&i| r.iter().any(|v| v[i] != 0)).collect();
            let r: Vec<Vec<u64>> = r
                .iter()
                .map(|v| {
                    let d: Vec<u64> = nz.iter().map(|&i| dec(v[i])).collect();
                    d.chunks(2).map(|c| c[0] | c.get(1).unwrap_or(&0) << 32).collect()
                })
                .collect();
            let mut pv: Vec<(usize, u64, Vec<u64>)> = vec![];
            let rd = |pv: &Vec<(usize, u64, Vec<u64>)>, v: &mut Vec<u64>| {
                for p in pv {
                    if v[p.0] & p.1 != 0 {
                        for (x, y) in v.iter_mut().zip(&p.2) {
                            *x ^= y;
                        }
                    }
                }
            };
            for v in &r[ds.len()..] {
                let mut v = v.clone();
                rd(&pv, &mut v);
                if let Some(i) = v.iter().position(|x| *x != 0) {
                    pv.push((i, 1 << v[i].trailing_zeros(), v));
                }
            }
            let res: Vec<_> = ds
                .iter()
                .zip(&r)
                .take(if drop == 99 { 9 } else { 1 })
                .map(|(d, v)| {
                    let noy = v.iter().any(|x| *x != 0);
                    let mut v = v.clone();
                    rd(&pv, &mut v);
                    format!("{}: leak={} (without Y: {})", d.0, v.iter().any(|x| *x != 0), noy)
                })
                .collect();
            println!(
                "{} | dropped {} | B-rank {} Y-rank {} | {}",
                nm,
                if drop == 99 { "nothing" } else { gs[drop].0 },
                b.p.len() + b2.p.len(),
                pv.len(),
                res.join("; ")
            );
        }
    }
}
