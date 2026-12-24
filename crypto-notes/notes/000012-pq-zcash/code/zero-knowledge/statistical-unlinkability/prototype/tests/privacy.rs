use reproof::{field::*, hash::*, pcs::*, prove::*, recursion::*, reprove::*, verify::*, circuit::*};
pub mod common;
use common::*;
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> {
    let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop {
        let t = top(x)?;
        match &piv[t] {
            Some((y, d)) => {
                *x += *y;
                for (a, b) in c.iter_mut().zip(d) {
                    *a ^= b;
                }
            }
            None => return Some(t),
        }
    };
    for (k, e) in v.iter().enumerate() {
        let (mut x, mut c) = (*e, vec![false; v.len()]);
        c[k] = true;
        if let Some(t) = red(&piv, &mut x, &mut c) {
            piv[t] = Some((x, c));
        }
    }
    ts.iter()
        .map(|t| {
            let (mut x, mut c) = (*t, vec![false; v.len()]);
            assert!(red(&piv, &mut x, &mut c).is_none());
            c
        })
        .collect()
}
type R = (Vec<u64>, Vec<F>);
type Src<'a> = (Vec<&'a Obj>, App);
fn rnd(s: &Shape, k: u64) -> R {
    (
        prg(&[k; 4], 0, s.zb() * s.stride()),
        prg(&[k; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(),
    )
}
fn run<'a>(s: &Sys, id: usize, w: &Src, co: &[u64], r: &R, rp: &[u64]) -> (Obj, Hook<'a>) {
    let mut h = Hook {
        coins: co.to_vec(),
        dbg: Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() },
        ..Default::default()
    };
    (step_hook(s, id, &w.0, &w.1, &[8; 4], &mut h, false).unwrap(), h)
}
/// Given the object made from source a, find coins under which source b yields the same object (level-0 digests aside).
/// The coset digest is truncated to 14 bits so that it can be inverted.
fn explain(s: &Sys, id: usize, a: &Src, b: &Src) {
    let sh = &s.ty[id].as_ref().unwrap().sh;
    let (st, lo, wd) = (sh.stride(), sh.lo(), sh.words());
    let n = ncoins(s) - 25;
    let ca = prg(&[2; 4], 3, n + 25);
    let mut r = rnd(sh, 1);
    let (oa, ha) = run(s, id, a, &ca, &r, &[]);
    assert!(check(s, &oa));
    let (p, d) = (&oa.proof, &ha.dbg);
    let mut cb = ca.clone();
    // layer 1: the pads are determined uniquely, each differs (so none can be dropped); then a salt with the same C
    let dry = |co: &[u64], c: Option<Dg>, rp: &[F]| {
        let mut h = Hook {
            coins: co.to_vec(),
            c,
            pd: Pads { replay: rp.to_vec(), ..Default::default() },
            ..Default::default()
        };
        let o = build(&mut Cx::new(Mode::Witness, sh), s, true, id, &b.0, &b.1, &mut h);
        (o, h)
    };
    let (o, hb) = dry(&ca, ha.c, &ha.pd.sent);
    assert_eq!(o.acc, oa.acc);
    for i in 0..n / 3 {
        assert_ne!(hb.pd.real[i], ha.pd.real[i], "pad {i}");
        cb[3 * i..3 * i + 3].copy_from_slice(&(hb.pd.real[i] + ha.pd.sent[i]).0);
    }
    let (o, hb) = dry(&cb, None, &[]);
    assert_ne!(o.acc, oa.acc); // control: salt frozen
    loop {
        cb[n + 20] += 1;
        let mut c = Cx::native();
        let dv = c.cd(&hb.d);
        if coset(&mut c, &dv, &cb[n..], s.par.cbits).1[0].v() == ha.c.unwrap()[0] {
            break;
        }
    }
    let go = |r: &R| {
        let (o, h) = run(s, id, b, &cb, r, p);
        assert_eq!((o.x, &o.acc), (oa.x, &oa.acc));
        (o.proof, h.dbg)
    };
    let el = |q: &[u64], o: usize| F([q[o], q[o + 1], q[o + 2]]);
    let df = |q: &[u64], o: usize| el(p, o) + el(q, o);
    let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
    // controls: freeze one mask class, resample all other coins; a public functional stays fixed per source and differs
    // between sources
    let row = reproof::block::J_M >> lo;
    let dat = 256 + (40 << lo);
    let (o1, p1, _) = d.pads[70];
    let cs: Vec<(&str, Box<dyn Fn(&mut R)>, Box<dyn Fn(&[u64], &Dbg) -> F>)> = vec![
        (
            "bit mask",
            Box::new(|r| {
                for q in 0..sh.rows {
                    for x in 64..96 {
                        r.0[at(q, x)] = 0;
                    }
                }
            }),
            Box::new(|q, e| el(q, e.s_off + 9)),
        ),
        ("one pad", Box::new(|r| r.1[p1] = F::ZERO), Box::new(|q, _| el(q, o1))),
        (
            "pad cover",
            Box::new(|r| {
                for q in 0..sh.rows {
                    r.0[at(q, p1)] = 0;
                }
            }),
            Box::new(|q, e| el(q, o1) * e.l3 + e.f[p1]),
        ),
        (
            "row padding",
            Box::new(|r| {
                for x in 0..256 {
                    r.0[at(row, x)] = 0;
                }
            }),
            Box::new(|_, e| F::k(e.cols[3][row])),
        ),
        ("mask row", Box::new(|r| r.1[dat] = F::ZERO), Box::new(|_, e| e.f[dat])),
    ];
    for (nm, fr, f) in &cs {
        for frozen in [true, false] {
            let v: Vec<F> = (0..3)
                .map(|k| {
                    let mut r = rnd(sh, 10 + k);
                    if frozen {
                        fr(&mut r);
                    }
                    if k == 2 {
                        let (o, h) = run(s, id, a, &ca, &r, p);
                        f(&o.proof, &h.dbg)
                    } else {
                        let (q, e) = go(&r);
                        f(&q, &e)
                    }
                })
                .collect();
            assert!((v[0] == v[1]) == frozen && v[0] != v[2], "{nm} {frozen}");
        }
    }
    // layer 2: solve for the masks in triangular order
    let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let (q, _) = go(&r);
    for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() {
        for (k, &b) in c.iter().enumerate() {
            r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i;
        }
    }
    let (_, e) = go(&r);
    for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() {
        r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64);
    }
    for _ in 0..2 {
        let (q, _) = go(&r);
        for &(o, pos, c) in &d.pads {
            r.1[pos] += df(&q, o) * c.inv();
        }
    }
    let (_, e) = go(&r);
    for (i, c) in solve2(&span, &(97..256).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() {
        for (k, &b) in c.iter().enumerate() {
            r.0[at(k / 64, 97 + i)] ^= (b as u64) << (k % 64);
        }
    }
    let (_, e) = go(&r);
    let t = d.xs.len();
    let mut m: Vec<Vec<u64>> = (0..t)
        .map(|j| {
            tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..sh.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()
        })
        .collect();
    for i in 0..t {
        let k = (i..t).find(|&k| m[k][i] != 0).unwrap();
        m.swap(i, k);
        let v = kinv(m[i][i]);
        for x in m[i].iter_mut() {
            *x = kmul(*x, v);
        }
        for k in 0..t {
            if k != i {
                let (u, mi) = (m[k][i], m[i].clone());
                for (x, y) in m[k].iter_mut().zip(mi) {
                    *x ^= kmul(u, y);
                }
            }
        }
    }
    for i in 0..t {
        for q in 0..sh.rows {
            r.0[at(q, i)] ^= m[i][t + q];
        }
    }
    let (_, e) = go(&r);
    for i in 0..r.1.len() {
        r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv();
    }
    let (q, e) = go(&r);
    assert_eq!((&e.f, &e.cols, q.len()), (&d.f, &d.cols, p.len()));
    let diff: Vec<usize> = (0..p.len()).filter(|&i| p[i] != q[i]).collect();
    assert!(diff.iter().all(|&i| (4..8).contains(&i) || (d.open0.0..d.open0.1).contains(&i)));
    assert_eq!(diff.len(), 4 + d.open0.1 - d.open0.0 - t * (sh.rows + 3 + sh.ns)); // exactly the root and the sibling digests
    assert!(check(s, &run(s, id, b, &cb, &r, &[]).0));
}
fn all(cfg: &[&str]) {
    let s = sys(cfg, Par { cbits: 14, ..planted() });
    let no = App::default;
    let (o0, o1) = (prove_base(&s, 1, &app(1)).unwrap(), prove_base(&s, 1, &app(2)).unwrap());
    let o2 = rerand(&s, 1, &rerand(&s, 1, &o0).unwrap()).unwrap();
    explain(&s, 1, &(vec![&o0], no()), &(vec![&o2], no())); // two children, one statement
    explain(&s, 1, &(vec![&o2], no()), &(vec![], app(1))); // Rerand against Prove
    let (r, pa, pb) = tree(&s, 1, o0.x, o1.x);
    let a = (vec![&o0], App { path: Some(pa), ..no() });
    explain(&s, 1, &a, &(vec![&o1], App { path: Some(pb), ..no() })); // hidden child statements
    explain(&s, 1, &a, &(vec![], App { sim: Some((TAU, r)), ..no() })); // simulator
    if let Some(m) = merge(&s, 1, &o0, &o1) {
        explain(&s, 1, &(vec![&o2, &o1], no()), &(vec![&m], no()));
    }
}
#[test]
fn explained_small_two_slot() {
    all(TWO_SLOT);
}
#[test]
fn explained_p1_one_slot() {
    all(ONE_SLOT);
}
#[test]
fn explained_child_type() {
    let s = sys(TYPES, Par { cbits: 14, ..planted() });
    let o = prove_base(&s, 2, &app(1)).unwrap();
    let c = rerand(&s, 3, &merge(&s, 1, &o, &o).unwrap()).unwrap();
    let w = rerand(&s, 2, &c).unwrap();
    explain(&s, 2, &(vec![&c], App::default()), &(vec![&w], App::default()));
}
/// Coset leaves against F2-linear digests of 256 bits, including ones that read only the data part: rank over the salt
/// is full; controls T = 0 and short salts.
#[test]
fn coset_leaf_rank() {
    for (ns, zero, full) in [(9, false, true), (9, true, false), (3, false, false)] {
        for tr in 0..20u64 {
            let f = Fmt { level: 0, w: 54, salt: false, ns, bin: false, zero: 4, sid: 0 };
            let mut a = prg(&[tr; 4], 0, 68);
            if zero {
                a[..64].fill(0);
            }
            let pj = prg(&[tr; 4], 1, 256 * 54);
            let mut piv = vec![[0u64; 4]; 256];
            let mut rank = 0;
            for b in 0..64 * ns {
                let (mut s, mut o) = ([0u64; 10], vec![0; f.total()]);
                s[b / 64] = 1 << (b % 64);
                unsafe {
                    dress(f, &a, &s, [0u64; 54].as_ptr(), o.as_mut_ptr());
                }
                let y = &o[4 + ns..];
                let mut v = [0u64; 4];
                for i in 0..256 {
                    v[i / 64] |= (if tr % 2 == 0 {
                        y[tr as usize + i / 64] >> (i % 64) & 1
                    } else {
                        (0..54).fold(0, |u, j| u ^ (y[j] & pj[54 * i + j])).count_ones() as u64 & 1
                    }) << (i % 64);
                }
                while let Some(t) = (0..256).find(|&i| v[i / 64] >> (i % 64) & 1 == 1) {
                    if piv[t] == [0; 4] {
                        piv[t] = v;
                        rank += 1;
                        break;
                    }
                    for i in 0..4 {
                        v[i] ^= piv[t][i];
                    }
                }
            }
            assert_eq!(rank == 256, full);
        }
    }
    let all: std::collections::HashSet<u64> = (0..4096).flat_map(|x| salts(&[1; 4], x)[..9].to_vec()).collect();
    assert_eq!(all.len(), 9 * 4096);
}
