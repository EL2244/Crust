// arguments: t height column-bytes v vb logr mu hash-rounds levels [any: negative tests]; levels = k,lr,g,quad,...; env
// G (groups of 128 leaves). The constant 103 below is the target for bits per round.
#![allow(static_mut_refs)]
use demo_seal::{base::*, pcs::*, keccak::*};
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n = |i: usize| a[i].parse::<usize>().unwrap();
    let (t, h1, cl, v, vb, logr, mu, hr) = (n(1), n(2), n(3), n(4), n(5), n(6), n(7), n(8));
    unsafe { HR = hr }
    let s: Vec<usize> = a[9].split(',').map(|x| x.parse().unwrap()).collect();
    let p = Par::new(logr, &s.chunks(4).map(|c| (c[0], c[1], c[2] as u32, c[3])).collect::<Vec<_>>(), mu as f64, 103.);
    let neg = a.len() > 10;
    let mut m = logr;
    for (l, x) in p.lv.iter().enumerate() {
        if l > 0 {
            m -= x.k
        }
        println!("{:?} m={} (bits/q,L,logE)={:.3?}", x, m, p.jo(m, x.lr))
    }
    println!("gf {}", p.gf);
    let cx = Ctx::new();
    let mut r = Rng::new(b"x");
    let dirs: Vec<Vec<u8>> = (0..t).map(|_| (0..h1).map(|_| (r.f() % AR as u128) as u8).collect()).collect();
    let tm: Vec<[u8; ND]> = (0..8 * SLT)
        .map(|_| {
            let mut x = [0; ND];
            r.fill(&mut x);
            x
        })
        .collect();
    let mut g = graph2(t, cl, &dirs, 170, tm.clone());
    let gn: usize = std::env::var("G").map_or(1, |x| x.parse().unwrap());
    g.gn = gn;
    let nl = 128 * gn;
    let ls: Vec<LeafIn> = (0..nl)
        .map(|_| {
            let mut l = LeafIn {
                cols: vec![vec![0; cl + SLT]; t],
                sibs: vec![vec![[0; (AR - 1) * ND]; h1]; t],
                nu: [0; 8],
                rec: vec![0; 170],
            };
            r.fill(&mut l.nu);
            r.fill(&mut l.rec);
            let mut lv = vec![];
            for j in 0..t {
                r.fill(&mut l.cols[j]);
                let mut c = [0u8; ND];
                ts(&l.cols[j][SLT..], D_COL, &mut c);
                for b in 0..8 * SLT {
                    if l.cols[j][b / 8] >> b % 8 & 1 == 1 {
                        for x in 0..ND {
                            c[x] ^= tm[b][x]
                        }
                    }
                }
                let m = [&l.cols[j][..SLT], &c[..]].concat();
                ts(&m, 7, &mut c);
                for h in 0..h1 {
                    r.fill(&mut l.sibs[j][h]);
                    let e = ND * dirs[j][h] as usize;
                    let s = &l.sibs[j][h];
                    let m = [&s[..e], &c[..], &s[e..]].concat();
                    ts(&m, D_NODE, &mut c)
                }
                lv.push(c)
            }
            while lv.len() > 1 {
                lv = lv
                    .chunks(AR)
                    .map(|c| {
                        let mut m = c.concat();
                        m.resize(AR * ND, 0);
                        let mut o = [0; ND];
                        ts(&m, D_NODE, &mut o);
                        o
                    })
                    .collect()
            }
            ts(&[&lv[0][..], &l.nu[..]].concat(), D_D1, &mut l.rec[..24]);
            l
        })
        .collect();
    let mut rv = |n: usize| (0..n).map(|_| r.f()).collect::<Vec<F>>();
    let d1 = rv(nl * v);
    let d1b = rv(64 * vb * gn);
    let mut e = Ext::default();
    for (o, l) in [(0, v * 4 / 5), (v * 4 / 5, v / 10), (v * 9 / 10, v / 50), (v - 9, 9)] {
        let al: [F; 128] = rv(128).try_into().unwrap();
        let w = rv(l);
        let gs = rv(gn);
        for j in 0..gn {
            for x in 0..l {
                e.value ^= mul(mul(gs[j], w[x]), dot(&al, &d1[128 * (j * v + o + x)..]))
            }
        }
        e.t1.push((al, gs, o, w))
    }
    for q in 0..3 {
        let al: [F; 128] = rv(128).try_into().unwrap();
        let len = if q < 2 { cl } else { 170 };
        let mut w = rv(8 * len);
        if q == 2 {
            w[..192].fill(0)
        }
        let sc = rv(t);
        let nb = len / 136 + 1;
        let mut tb = vec![0u128; 256 * len];
        for b in 0..len {
            for x in 1..256usize {
                tb[256 * b + x] = tb[256 * b + (x & x - 1)] ^ w[8 * b + x.trailing_zeros() as usize]
            }
        }
        let gs = rv(gn);
        for i in 0..nl {
            for j in 0..if q < 2 { t } else { 1 } {
                let d = if q < 2 { &ls[i].cols[j][SLT..] } else { &ls[i].rec[..] };
                e.value ^= mul(
                    mul(mul(gs[i / 128], al[i % 128]), sc[j]),
                    (0..len).fold(0, |a, b| a ^ tb[256 * b + d[b] as usize]),
                )
            }
        }
        w.resize(1088 * nb, 0);
        let parts = if q < 2 {
            (0..t * nb).map(|x| (g.col[x / nb][x % nb], sc[x / nb], x % nb)).collect()
        } else {
            (0..nb).map(|b| (g.rec[b], sc[0], b)).collect()
        };
        e.t2.push(Term2 { alpha: al, gs, tabs: w.chunks(1088).map(|c| c.to_vec()).collect(), parts })
    }
    if vb > 0 {
        for _ in 0..2 {
            let al: [F; 128] = rv(128).try_into().unwrap();
            let (hi, tb) = (rv(vb), rv(64));
            let l = Lt::new(&al);
            let gs = rv(gn);
            for x in 0..64 * vb * gn {
                e.value ^= mul(mul(mul(gs[x / 64 / vb], hi[x / 64 % vb]), tb[x % 64]), l.ap(&d1b[x]))
            }
            e.t3.push((al, gs, hi, tb.try_into().unwrap()))
        }
    }
    let run = |name: &str, tm: (u32, usize), e: &Ext, show: bool| {
        unsafe {
            TAMPER = tm;
            LOG.clear()
        }
        let (mut a, mut b, mut ls) = (d1.clone(), d1b.clone(), ls.clone());
        if tm.0 == 4 {
            a[tm.1] ^= 1
        }
        if tm.0 == 5 {
            b[tm.1] ^= 1
        }
        if tm.0 == 1 {
            trace(&g, &ls);
            ls[nl - 119].rec[..24].copy_from_slice(unsafe { &FIXD1 })
        }
        let good: Vec<_> = (ls
            .iter()
            .map(|l| {
                let mut o = [0; 32];
                ts(&l.rec, D_REC, &mut o);
                o
            })
            .collect::<Vec<_>>())
        .chunks(128)
        .map(rec_root)
        .collect();
        if tm.0 == 6 {
            ls[5].sibs[1][2][7] ^= 1
        }
        if tm.0 == 7 {
            ls.swap(3, 4)
        }
        let t0 = Instant::now();
        let mut tr = Tr::new(vec![]);
        let c1 = commit_d1(&cx, &mut tr, &p, a, b);
        tr.ch();
        let (tc, ok, mut root) = trace(&g, &ls);
        if tm.0 == 0 {
            assert!(ok.iter().all(|&x| x) && root == good)
        }
        root = good;
        if tm.0 == 8 {
            root[gn - 1][3] ^= 1
        }
        if tm.0 == 10 {
            root.swap(0, gn - 1)
        }
        let c2 = commit_d2(&cx, &mut tr, &p, &g, tc, &root);
        finish(&cx, &mut tr, &p, &g, &c1, &c2, e);
        let tp = t0.elapsed().as_secs_f64();
        let pf = tr.pf;
        drop((c1, c2));
        let ver = |pf: Vec<u8>| {
            let mut tr = Tr::new(pf);
            let r1 = vcommit(&mut tr, &p);
            tr.ch();
            let r2 = vcommit_d2(&mut tr, &p, &root);
            vfinish(&cx, &mut tr, &p, &g, (d1.len(), d1b.len()), &r1, &r2, &root, e)
        };
        let mut tv = 9.;
        let mut ok = false;
        for _ in 0..5 {
            let t0 = Instant::now();
            ok = ver(pf.clone());
            tv = t0.elapsed().as_secs_f64().min(tv)
        }
        println!(
            "{name}: accept={ok} nc={} prove {:.3}s = {:.2} ms/leaf, proof {} B, verify {:.2} ms",
            g.nc,
            tp,
            tp * 1e3 / nl as f64,
            pf.len(),
            tv * 1e3
        );
        if show {
            for (s, x) in unsafe { LOG.iter() } {
                println!(
                    "  {s:22} {x:8.1} ms {:6.3} ms/leaf {:6.2} us/call",
                    x / nl as f64,
                    x * 1e3 / nl as f64 / g.nc as f64
                )
            }
            if neg {
                let mut bad = 0;
                for i in 0..400 {
                    let mut q = pf.clone();
                    let o = if i < 200 { i * 97 } else { (i - 200) * q.len() / 200 };
                    q[o] ^= 1;
                    bad += ver(q) as u32
                }
                println!("flipped proof bytes accepted {bad}/400")
            }
        }
    };
    run("cold", (0, 0), &e, false);
    run("honest", (0, 0), &e, true);
    if neg {
        let (c, pa) = (g.col[1][1], g.path[2][1]);
        for (s, x) in [
            ("capacity", (1, 200 * c + 150)),
            ("first cap", (1, 200 * g.col[1][0] + 199)),
            ("salt bit vs T", (1, 200 * g.lf[1] + 79)),
            ("masked e", (1, 200 * g.lf[1] + 100)),
            ("masked e, last byte", (1, 200 * (g.lf[1] + (SLT + ND) / 136) + (SLT + ND - 1) % 136)),
            ("pad", (1, 200 * pa + 135)),
            ("digest copy", (1, 200 * pa + ND * dirs[2][1] as usize + 44)),
            ("column byte vs ext", (1, 200 * c + 3)),
            ("rt child", (1, 200 * g.rt + 100)),
            ("rt1 in d1", (1, 200 * g.d1 + 1)),
            ("gate r0", (2, 0)),
            ("gate r5", (2, 5)),
            ("gate r11", (2, 11)),
            ("d2 word only", (3, CW * 7 + 1500)),
            ("state 3 only", (9, 3)),
            ("state 6 only", (9, 6)),
            ("unused out bit", (9, 12)),
            ("CONTROL free sibling byte (accept)", (1, 200 * pa + (ND * dirs[2][1] as usize + ND + 5) % (AR * ND))),
            ("d1 word", (4, nl * v - 1)),
            ("d1b", (5, 77)),
            ("sibling", (6, 0)),
            ("swap leaves", (7, 0)),
            ("swap roots", (10, 0)),
            ("root", (8, 0)),
            ("false pin D1", (11, 0)),
            ("false pin D2", (12, 0)),
            ("false level pin 0", (13, 0)),
            ("false level pin 1", (13, 1)),
        ] {
            run(s, x, &e, false)
        }
        e.value ^= 1;
        run("ext value", (0, 0), &e, false)
    }
}
