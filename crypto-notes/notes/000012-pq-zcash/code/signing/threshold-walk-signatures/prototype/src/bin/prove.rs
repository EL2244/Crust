//! One joint, two separate and three separate walk signatures in the BLAKE3 wallet proof. Usage: prove SHAPE.
//! The statement is a hash of the message and the keys.
use auth::walk_in;
use prover::{circuit::*, prove::*, verify::verify};
use std::time::Instant;
use walk::{hash::*, host::*, threshold::*, walk::*};
const T_ST: u64 = tw(T_POL, 6, 1);
fn stmt(m: &Dg, k: &[(Desc, Sig)]) -> Dg {
    k.chunks(2).fold(*m, |a, c| h3(T_ST, &a, &c[0].0, c.get(1).map_or(&Z, |x| &x.0)))
}
fn rel(c: &mut Cx, m: &Dg, k: &[(Desc, Sig)]) {
    let (mv, z, ty) = (c.digest(m), c.cd(&Z), c.ck(TY_DIRECT));
    let ak: Vec<Dv> = k.iter().map(|x| c.digest(&x.0)).collect();
    for (a, x) in ak.iter().zip(k) {
        walk_in(c, x.1.rows.len(), &ty, a, &mv, &x.1, None);
    }
    let mut st = mv;
    for p in ak.chunks(2) {
        st = c.hw(T_ST, &[&st[..], &p[0][..], &p.get(1).unwrap_or(&z)[..]].concat());
    }
    c.publish(&st);
}
fn main() {
    let a = std::env::args().nth(1).expect("usage: prove SHAPE");
    let sh = Shape::parse(&a);
    println!("shape {a}: room for {} hash calls", sh.cap() - sh.zb() - 1);
    let r = &mut Rng::new(1);
    let mut g = Group::new(&MAIN, &Ctx::one([0; 3]), r, |_, _, _, _| {}).unwrap();
    let ak = g.ak();
    let own = |n: usize, l: usize, r: &mut Rng| -> Vec<Wallet> {
        (0..n).map(|_| Wallet::new(&r.dg(), 0, &Params { l, h: 4, w: 4, g: 12, ty: TY_DIRECT }, false)).collect()
    };
    let (two, three) = (own(2, 74, r), own(3, 68, r));
    for (name, ws) in
        [("one joint, L = 96", &[][..]), ("two separate, L = 74", &two[..]), ("three separate, L = 68", &three[..])]
    {
        let mut wit = |m: &Dg| -> Vec<(Desc, Sig)> {
            if ws.is_empty() {
                vec![(ak, g.sign(0, 1, m).unwrap().0)]
            } else {
                ws.iter().map(|w| (w.ak, w.sign(m))).collect()
            }
        };
        let (m0, mut c) = (r.dg(), Cx::new(Mode::Setup, &sh));
        let k0 = wit(&m0);
        rel(&mut c, &m0, &k0);
        assert!(c.ok);
        let n = c.n.hash;
        let ci = c.finish().1.unwrap();
        let run = |m: &Dg, k: &[(Desc, Sig)], s: u64| {
            let t = Instant::now();
            let mut c = Cx::new(Mode::Witness, &sh);
            rel(&mut c, m, k);
            let p = prove(&ci, &ci.vk, c.finish().0, &[s, 2, 3, 4], false)?;
            let tp = t.elapsed().as_secs_f64();
            let s = stmt(m, k);
            let (ok, n) = verify(&ci, &[1, s[0], s[1], s[2], s[3], 0, 0, 0], &p);
            ok.then_some((tp, 8 * p.len(), n.hash))
        };
        let mut v: Vec<_> = (0..21)
            .map(|i| {
                let m = r.dg();
                run(&m, &wit(&m), i).unwrap()
            })
            .collect();
        let (bytes, vh) = (v.iter().map(|x| x.1).max().unwrap(), v[0].2);
        v.sort_by(|a, b| a.0.total_cmp(&b.0));
        let bad = (0..k0.len())
            .filter(|&i| {
                let mut k = k0.clone();
                k[i].1.rows[40].x[1] ^= 1;
                run(&m0, &k, 50).is_none()
            })
            .count()
            + run(&r.dg(), &k0, 51).is_none() as usize;
        println!(
            "{name}: circuit {n} calls, verifier {vh} calls, altered witnesses rejected {bad}/{}, longest proof {} kB, median proving time {:.2} s",
            k0.len() + 1,
            (bytes + 500) / 1000,
            v[10].0
        );
    }
}
