#![allow(static_mut_refs)]
use demo_seal::{
    base::*,
    leaf::*,
    seal::*,
    registration, keccak,
    keccak::{LOG, TAMPER},
    pcs::{Par, GLOG},
};
// arguments: m a b nf kr xw n bits wallets classes neg logr mu par mode G ; env LAM (target bits a round) WB (wallet
// zeros) SL (bad slot) ; neg 0 honest, 1 cheats, 2 Vis
fn main() {
    let ar: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<usize> = ar[..13].iter().map(|s| s.parse().unwrap()).collect();
    let ev = |s: &str, d: usize| std::env::var(s).map_or(d, |s| s.parse().unwrap());
    let (nd, nc, neg) = (a[8], a[9], a[10]);
    let n = 128 * ar[15].parse::<usize>().unwrap();
    let sl = ev("SL", 5);
    let ms = |net: &[u8], c: usize, td: bool| {
        Sh::newc(
            a[0],
            a[1],
            a[2],
            a[3],
            a[4],
            a[5],
            a[6],
            a[7] as f64,
            ev("WB", 8) as u32,
            ar[14].parse().unwrap(),
            net,
            c as u8,
            td,
        )
    };
    let s: Vec<usize> = ar[13].split(',').map(|x| x.parse().unwrap()).collect();
    let p = Par::new(
        a[11],
        &s.chunks(4).map(|c| (c[0], c[1], c[2] as u32, c[3])).collect::<Vec<_>>(),
        a[12] as f64,
        ev("LAM", 103) as f64,
    );
    let mut se = Seal::new((0..nc).map(|c| ms(b"net", c, false)).collect(), p.clone());
    let rs: Vec<_> = (0..nd).map(|i| registration::prove(&mut Rng::new(&[i as u8, 7]), b"reg", 8, &[])).collect();
    let k32 = |k: &[u64; 8]| k.iter().flat_map(|&x| [x as u32, (x >> 32) as u32]).collect::<Vec<u32>>();
    let mk = |se: &Seal, i: usize, bad: usize| {
        let lab = i % nc;
        let ot = match bad {
            16 => Some(ms(b"ten", lab, false)),
            17 => Some(ms(b"net", lab, true)),
            _ => None,
        };
        let sh = ot.as_ref().unwrap_or(&se.cs[(lab + (bad == 18) as usize) % nc]);
        let mut rg = Rng::new(&[i as u8, 9]);
        let (mut w, mut x) = sh.witk(&mut rg, None, Some(&k32(&rs[i % nd].2[i % registration::RU])));
        if bad == 10 {
            x[3] ^= 1
        }
        if bad == 12 || bad == 17 {
            x[3] ^= 1;
            x[200] ^= 7;
            let w0 = w.clone();
            w = sh.wit(&mut rg, Some((&x, &w0))).0
        }
        if bad == 11 {
            let nt = sh.l.nt;
            let (i, s) = sh.seq[0];
            w[i * nt + sh.l.ch[s]] ^= 1;
            w[i * nt + sh.l.ch[s] + 8] ^= 1;
            w[i * nt + sh.l.ch[s] + 16] ^= 1;
            {
                let mut c = demo_seal::circuit::Sc { w: &mut w[i * nt..(i + 1) * nt], acc: 0, gen: true, bad: 0 };
                demo_seal::circuit::app(&mut c, &sh.l, s)
            }
            {
                let h = unsafe { std::slice::from_raw_parts_mut(w.as_mut_ptr() as *mut u16, w.len() * 2) };
                for v in &sh.late {
                    h[v[0].0 * 2 * nt + v[0].1] = v[1..].iter().fold(0, |s, e| s ^ h[e.0 * 2 * nt + e.1])
                }
            }
            for i in 1..=sh.nd {
                let mut c = demo_seal::circuit::Sc { w: &mut w[i * nt..(i + 1) * nt], acc: 0, gen: true, bad: 0 };
                demo_seal::circuit::app(&mut c, &sh.l, 0);
                demo_seal::circuit::prg(&mut c, &sh.l, 0)
            }
            println!("violations under x: {:?}", sh.check(&mut w, &x));
            let mut e = vec![0u16; 256];
            for &(r, l, p) in &sh.gl {
                if r < 256 {
                    e[r as usize] ^= (w[l as usize * nt + p as usize / 2] >> (16 * (p % 2))) as u16
                }
            }
            x = e
        }
        let nt = sh.l.nt;
        if bad == 1 {
            w[77 * nt + sh.l.ca[0] + 300] ^= 1 << 31
        }
        if bad == 2 {
            w[3 * nt + sh.l.x] ^= 1
        }
        if bad == 3 {
            w[77 * nt + sh.l.pv] ^= 1
        }
        let (mut u, mut wl) = wallet(sh, &mut w, &x, b"ctx", &[i as u8]);
        if bad >= 16 {
            wl.done = false;
            let t = &se.cs[lab];
            u = wl.answer(t, &x, b"ctx").unwrap();
            u.m = respond(sh, &wl.c, &Tab::new(sh, &record(sh, &admit(t, &x, b"ctx", &u).unwrap(), &x)))
        }
        (x, u, wl, lab as u8, w)
    };
    let mut ws: Vec<_> = (0..nd).map(|i| mk(&se, i, 0)).collect();
    {
        let (sh, al) = (&se.cs[0], &se.al[0]);
        println!("{:?} gf {}", p.lv, p.gf);
        println!(
            "m {} t {} col {} V {} vb {} E {} seg {:?} classes {nc} n {n}",
            sh.m,
            sh.t,
            sh.cl,
            al.o[13],
            sh.nv * sh.d / 8,
            al.e[8],
            al.nseg()
        );
        let e = se.errs(n);
        for x in &e {
            println!("err | {} | {:.1} |", x.0, x.1)
        }
        println!("err | min | {:.1} |", e.iter().fold(999., |a, x| x.1.min(a)))
    }
    // case: (name, bad wallet kind in slot SL, D1 word to flip, force live)
    let (o, dd) = (se.al[0].o, se.cs[0].d);
    let mut cs = vec![("honest", 0, 0, false); 2 - neg.min(1)];
    if neg == 2 {
        cs.push(("9 junk leaves in coset 0", 34, 0, false))
    }
    if neg == 1 {
        cs.extend([
            ("false gate", 1, 0, true),
            ("false copy", 2, 0, true),
            ("wrong x", 10, 0, true),
            ("false gate->dead", 1, 0, false),
            ("junk rt1->dead", 13, 0, false),
            ("bad path->dead", 14, 0, false),
            ("no answer->dead", 15, 0, false),
            ("short msg->dead", 19, 0, false),
            ("junk rt1", 13, 0, true),
            ("bad path", 14, 0, true),
            ("long x", 11, 0, true),
            ("constant trapdoor", 12, 0, true),
            ("tree under other network's key", 16, 0, true),
            ("trapdoor of the test class", 17, 0, true),
            ("false pin D1", 31, 0, true),
            ("false pin D2", 32, 0, true),
            ("false level pin", 33, 0, true),
            ("wrong committed ct", 3, 0, true),
            ("ct changed in msg", 4, 0, true),
            ("w^", 0, o[0] + 9, true),
            ("w^ tail", 0, o[1] - 1, true),
            ("q tail", 0, o[1] + 1, true),
            ("g1", 0, o[3] + 7, true),
            ("lam", 0, o[4] + 3, true),
            ("lq", 0, o[5] + 3, true),
            ("c1 M", 0, o[8] - 1, true),
            ("B", 0, o[9] + 200, true),
            ("lamb", 0, o[10] + 9, true),
            ("rec id", 0, o[11] + 2, true),
            ("rt", 0, o[12] + 3, true),
            ("other y", 5, 0, true),
            ("V1+d,V2+d", 6, 0, true),
            ("V1+d,V5+d", 7, 0, true),
            ("V1,2,5,6+d", 8, 0, true),
            ("g0,g1+d", 9, 0, true),
        ]);
        if nc > 1 {
            cs.extend([
                ("proof for class c+1 under label c", 18, 0, true),
                ("same, seal label c+1", 20, 0, true),
                ("same, label c sent, proved as c+1", 21, 0, true),
            ])
        }
    }
    for (name, b0, fl, force) in cs {
        let bad = if b0 > 30 {
            0
        } else if b0 > 19 {
            18
        } else {
            b0
        };
        if bad > 0 {
            let mut z = mk(&se, 200, if bad == 19 { 0 } else { bad });
            if bad == 4 {
                z.1.m.v[9] ^= 1
            }
            for r in match bad {
                6 => vec![1, 2],
                7 => vec![1, 5],
                8 => vec![1, 2, 5, 6],
                _ => vec![],
            } {
                z.1.m.v[r * dd - 1] ^= 1
            }
            if bad == 9 {
                z.1.m.g[0][5] ^= 1;
                z.1.m.g[1][5] ^= 1
            }
            if bad == 13 {
                z.1.rt[3] ^= 1
            }
            if bad == 19 {
                z.1.m.q.pop();
            }
            ws.push(z)
        }
        let ix = |i: usize| if bad > 0 && i == sl { nd } else { i % nd };
        unsafe {
            LOG.clear();
            TAMPER = (b0.max(20) as u32 - 20, 1);
            if b0 < 30 {
                TAMPER.0 = 0
            }
            if neg == 2 {
                GLOG = Some(Default::default())
            }
        }
        let (mut tx, mut wl) = (vec![], vec![]);
        for w in &mut ws {
            w.2.used = 0;
            tx.push((Tx { lab: w.3, x: &w.0, ctx: b"ctx" }, &w.1, &w.4));
            wl.push(&mut w.2)
        }
        let l1 = (tx[ix(sl)].0.lab + 1) % nc as u8;
        let sh = &se.cs[0];
        let ad = Adv { sl, force, fl, oy: bad == 5, lab: (b0 == 20 || b0 == 21).then_some(l1), own: b0 == 21 };
        let r = se
            .prove(
                &(0..n).map(|i| (tx[ix(i)].0, tx[ix(i)].1)).collect::<Vec<_>>(),
                &mut |pos, ask| {
                    let mut op: Vec<_> = wl.iter_mut().map(|w| w.open(sh, pos)).collect();
                    if bad == 14 {
                        op[nd].as_mut().unwrap().sib[2][7] ^= 1
                    }
                    if bad == 15 {
                        op[nd] = None
                    }
                    (0..n).map(|i| op[ix(i)].clone().filter(|_| ask[i])).collect()
                },
                b"private",
                &ad,
            )
            .unwrap();
        let lg = unsafe { GLOG.take() };
        let view = |act: &dyn Fn(usize) -> bool| {
            (0..n)
                .map(|i| if act(i) { It::Tx(tx[ix(i)].0, tx[ix(i)].1.d1) } else { It::Cut(r.dg[i]) })
                .collect::<Vec<_>>()
        };
        let mut tm = [0.; 3];
        let vl = view(&|i| r.live[i] && (bad != 5 || i != sl));
        let ok = se.verify(r.pf.clone(), &vl, &[], &mut tm);
        println!("{name}: dead by checks {:?} accept={ok} {}", r.det, if ok == !force { "OK" } else { "UNEXPECTED" });
        if neg == 2 {
            unsafe { GLOG = lg }
            let t = std::time::Instant::now();
            let (c, v) = se.vis(r.pf.clone(), n).unwrap();
            let (mut g, mut o) = (0, 0);
            for i in 0..n {
                let (t, q) = (&tx[ix(i)], &rs[i % nd]);
                let sh = &se.cs[t.0.lab as usize];
                assert!(registration::verify(&q.0, b"reg", 8));
                let ks = registration::extract(
                    &q.0,
                    8,
                    &q.3.chunks(4).map(|c| c.try_into().unwrap()).enumerate().collect::<Vec<_>>(),
                );
                let z: Vec<_> = ks.iter().filter_map(|k| decrypt(sh, t.0.x, &v[i], &k32(&k.1))).collect();
                g += (z.len() == 1
                    && z[0]
                        == sh
                            .seq
                            .iter()
                            .flat_map(|&(i, s)| t.2[i * sh.l.nt + sh.l.ch[s]..][..24].to_vec())
                            .collect::<Vec<_>>()) as usize;
                o += rs[(i + 1) % nd].2.iter().filter(|k| decrypt(sh, t.0.x, &v[i], &k32(k)).is_some()).count()
            }
            println!(
                "Vis: log {} queries, coset {c} fits the pin, witness rebuilt and equal {g}/{n}, foreign keys {o}, {:.1} s",
                unsafe { GLOG.take() }.unwrap().len(),
                t.elapsed().as_secs_f64()
            )
        }
        if !force && ok {
            let mut b = [9e9; 3];
            for _ in 0..5 {
                se.verify(r.pf.clone(), &vl, &[], &mut tm);
                for i in 0..3 {
                    b[i] = tm[i].min(b[i])
                }
            }
            println!(
                "nc {} ms/leaf [admit+tables d1 grind open(untimed) paths coins pre precheck trace+d2 alg finish] {:.2?} total {:.2} | seal {} B (alg {}) verify ms rec {:.2} alg {:.2} back {:.2}",
                r.nc,
                r.tm,
                r.tm.iter().sum::<f64>(),
                r.pf.len(),
                r.alg,
                b[0],
                b[1],
                b[2]
            );
            if bad == 0 {
                for (s, x) in unsafe { LOG.iter() } {
                    print!("{s} {:.2}; ", x / n as f64)
                }
                println!()
            }
            let q = n - 128;
            let nt = keccak::rec_tree(&r.dg[q..]);
            let mut z = view(&|i| r.live[i] && i > 1);
            for i in q + 16..q + 32 {
                z[i] = It::Cut([0; 32])
            }
            let mut f = |se: &Seal, it: &[It], s: &[(usize, usize, [u8; 32])]| se.verify(r.pf.clone(), it, s, &mut tm);
            let (c0, c1) = (f(&se, &z, &[(q / 128, 33, nt[161])]), f(&se, &z, &[(q / 128, 33, nt[128])]));
            let mut y = vl.clone();
            y.swap(1, 2);
            let c2 = f(&se, &y, &[]);
            let c3 = f(&se, &view(&|_| true), &[]);
            let cut = view(&|_| false);
            let c4 = f(&se, &cut, &[]);
            se.cs[0].pid[0] ^= 1;
            let c5 = f(&se, &cut, &[]);
            se.cs[0].pid[0] ^= 1;
            se.p.lv[1].g -= 1;
            let c6 = f(&se, &cut, &[]);
            se.p.lv[1].g += 1;
            println!(
                "cut 2 leaves+subtree(16, last group) {c0}; wrong cut digest {c1}; swapped tx {c2}; all active {c3}; all cut {c4}, under other class id {c5}, other Par {c6}"
            );
        }
        if bad > 0 {
            ws.pop();
        }
    }
}
