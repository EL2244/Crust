// leaf and registration tests
use demo_seal::{base::*, field16::*, circuit::*, leaf::*, registration};
use std::time::Instant;
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{:02x}", x)).collect()
}
fn wb(a: &[u32]) -> Vec<u8> {
    a.iter().flat_map(|x| x.to_le_bytes()).collect()
}
fn rank(v: &[F]) -> usize {
    let mut b: Vec<F> = vec![];
    for &a in v {
        let mut a = a;
        for &x in &b {
            a = a.min(a ^ x)
        }
        if a != 0 {
            b.push(a)
        }
    }
    b.len()
}
/// nonempty subset of v (<=256) summing to tg
fn subset(v: &[F], tg: F) -> Vec<usize> {
    let mut b: Vec<(F, [u128; 2])> = vec![];
    let rd = |b: &Vec<(F, [u128; 2])>, mut a: F, mut t: [u128; 2]| {
        for x in b {
            if a ^ x.0 < a {
                a ^= x.0;
                t[0] ^= x.1[0];
                t[1] ^= x.1[1]
            }
        }
        (a, t)
    };
    let ls = |t: [u128; 2]| (0..256).filter(|&i| t[i / 128] >> (i % 128) & 1 == 1).collect();
    for (i, &a) in v.iter().enumerate() {
        let mut t = [0; 2];
        t[i / 128] = 1 << (i % 128);
        let e = rd(&b, a, t);
        if e.0 != 0 {
            b.push(e)
        } else if tg == 0 {
            return ls(e.1);
        }
    }
    let e = rd(&b, tg, [0; 2]);
    assert!(e.0 == 0);
    ls(e.1)
}
fn col(sh: &Sh, c: &Mat, x: u16) -> Vec<u16> {
    let mut o = Mat::new(1, sh.rows);
    c.horner(x, &mut o.d);
    (0..sh.rows).map(|r| o.get(0, r)).collect()
}
fn rch(g: &mut Rng) -> Ch {
    Ch { r: g.f(), t: [g.f(), g.f()], g: [g.f(), g.f()] }
}
fn rpos(sh: &Sh, g: &mut Rng) -> Vec<usize> {
    (0..sh.t).map(|_| g.f() as usize % sh.ns).collect()
}
fn ses(sh: &Sh, p: &[usize], g: &mut Rng) -> Ses {
    let z: Vec<F> = (0..sh.t + 16).map(|_| g.f()).collect();
    Ses::new(sh, p, &z[16..], &z[..16], true)
}
fn kpw(x: u16, e: usize) -> u16 {
    let k = kt();
    k.ex[k.lg[x as usize] as usize * e % 65535]
}
fn kinv(mut a: Vec<Vec<u16>>) -> Option<Vec<Vec<u16>>> {
    let n = a.len();
    for i in 0..n {
        a[i].extend((0..n).map(|j| (i == j) as u16))
    }
    for i in 0..n {
        let p = (i..n).find(|&j| a[j][i] != 0)?;
        a.swap(i, p);
        let z = ki(a[i][i]);
        for e in a[i].iter_mut() {
            *e = km(*e, z)
        }
        let r = a[i].clone();
        for j in 0..n {
            let z = a[j][i];
            if j != i && z != 0 {
                for (e, y) in a[j].iter_mut().zip(&r) {
                    *e ^= km(z, *y)
                }
            }
        }
    }
    Some(a.iter().map(|r| r[n..].to_vec()).collect())
}
fn main() {
    let mut o = [0u8; 32];
    ts(b"", 0x1f, &mut o);
    println!(
        "TurboSHAKE256 of the empty string matches RFC 9861 {}",
        hex(&o) == "367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db"
    );
    {
        let mut r = Rng::key(&[5; 32]);
        r.seek(8 * 77);
        let (mut a, mut b) = ([0u8; 128], [0u8; 128]);
        r.fill(&mut a);
        gt(G_RNG, &[&[5; 32], &77u64.to_le_bytes()], &mut b);
        println!("coin block = SHAKE256(key,ctr,tag) {}", a == b)
    }
    let g = &mut Rng::new(b"t");
    {
        let mut b = [9e9f64; 2];
        let mut sz = 0;
        for _ in 0..50 {
            let t = Instant::now();
            let (r, s, k, z) = registration::prove(g, b"c", 0, &[]);
            b[0] = b[0].min(t.elapsed().as_secs_f64());
            let t = Instant::now();
            assert!(registration::verify(&r, b"c", 0));
            b[1] = b[1].min(t.elapsed().as_secs_f64());
            sz += r.bytes();
            assert!(!registration::verify(&r, b"d", 0));
            // the digest has the two levels that Lean's regGood_prototype describes
            let ca = registration::leaves(&r.salt, 0, &z).1;
            let h: Vec<u8> = ca[..12 * registration::M].chunks(12 * 512).flat_map(|c| g32(G_RH, &[b8(c)])).collect();
            assert!(h.len() == 8 * 32 && r.d == g32(G_RD, &[b8(&r.salt), &h, b"c"]));
            let lg: Vec<_> = z.chunks(4).map(|c| c.try_into().unwrap()).enumerate().collect();
            let e = registration::extract(&r, 0, &lg);
            assert!(e.iter().map(|x| x.0).collect::<Vec<_>>() == s && e.iter().map(|x| x.1).collect::<Vec<_>>() == k);
            let mut q = r.clone();
            q.co[3][0] ^= 1;
            assert!(!registration::verify(&q, b"c", 0));
            let mut q = r.clone();
            q.ca[3][5] ^= 1;
            assert!(!registration::verify(&q, b"c", 0))
        }
        let ps = (0..1500).filter(|_| registration::verify(&registration::prove(g, b"c", 0, &[5]).0, b"c", 0)).count();
        let t = Instant::now();
        let mut n = 0;
        for _ in 0..4 {
            let r = registration::prove(g, b"c", 22, &[]).0;
            n += r.nu;
            assert!(registration::verify(&r, b"c", 22))
        }
        println!(
            "ms registration prove {:.2} verify {:.2} | grind ns/try {:.0}",
            b[0] * 1e3,
            b[1] * 1e3,
            t.elapsed().as_secs_f64() * 1e9 / n as f64
        );
        println!("registration bytes {}; one bad index passes {}/1500 (expect 4.0)", sz / 50, ps)
    }
    let sh = &Sh::new(484, 3, 3, 1, 1, 4, 65535, 99., 8, 1 + (ND == 64) as u8);
    let (l, m) = (&sh.l, sh.m);
    let nt = l.nt;
    let (mut w, x) = sh.wit(g, None);
    assert!(sh.check(&mut w, &x) == (0, 0));
    {
        let (mut a, mut p) = (0, 0);
        let key: [u8; 32] = wb(&w[l.key..l.key + 8]).try_into().unwrap();
        for i in 0..m {
            for s in 0..3 {
                let r = &w[i * nt..];
                let mut h = blake3::Hasher::new_keyed(&wb(&r[l.ch[s]..l.ch[s] + 8]).try_into().unwrap());
                h.update(&wb(&r[l.ch[s] + 8..l.ch[s] + 24]));
                let mut f = h.finalize_xof();
                f.set_position(64 * (3 * i + s) as u64);
                f.fill(&mut o);
                a += (o[..] == wb(&r[l.out[s]..l.out[s] + 8])[..]) as usize;
                let mut f = blake3::Hasher::new_keyed(&key).finalize_xof();
                f.set_position(64 * (3 * i + s) as u64);
                let mut q = [0u8; 64];
                f.fill(&mut q);
                let d: Vec<u32> =
                    (0..16).map(|j| r[l.pv + 1 + 16 * s + j] ^ r[l.ch[s] + j % 8] ^ r[l.ch[s] + 8 + j]).collect();
                p += (q[..] == wb(&d)[..]) as usize
            }
        }
        let kw = (0..35)
            .filter(|c| {
                let mut q = [0u8; 64];
                let a = c * 12 * nt + l.ks[0];
                ts(&wb(&w[a..a + 32]), [D_TD, D_A, D_W][*c.min(&2)], &mut q);
                let b = (c * 12 + 11) * nt + l.ks[1];
                q[..] == wb(&w[b..b + 16])[..]
            })
            .count();
        println!(
            "blake3 crate: app {}/1452, decrypt(v,k)=witness {}/1449 (lane 0 undisclosed), W lanes = TS256 {}/35, zero key check {}",
            a,
            p,
            kw,
            w[nt + l.ch[0] + 8..nt + l.ch[0] + 16] == [0; 8]
        )
    }
    let lastp = *sh.seq.last().unwrap();
    let xi = 16 * (NP - 1);
    let xq = (1 + xi / 2) * nt + l.d + 1;
    let names = [
        "honest",
        "false AND gate",
        "false out gate + matching x",
        "false copy",
        "wrong x",
        "ct changed after commit",
        "kernel vector",
        "committed wrong ct",
        "X nonzero in lane>=8",
        "e1=e2=1",
        "b=0 no trapdoor",
        "b=0, TD port set (glue)",
        "global key",
        "chosen key",
        "false gate, tails fitted to other 3t pts",
    ];
    for (n, nm) in names.iter().enumerate() {
        if ND == 64 && (n == 12 || n == 13) {
            continue;
        }
        let mut cnt = [0; 6];
        for _ in 0..10 {
            let (mut w, mut x) = sh.wit(g, None);
            let z = g.f() as usize;
            let ln = 100 + z % 300;
            let gen = |w: &mut [u32], i: usize, s: usize| {
                let mut c = Sc { w: &mut w[i * nt..(i + 1) * nt], acc: 0, gen: true, bad: 0 };
                app(&mut c, l, s);
                prg(&mut c, l, s)
            };
            match n {
                1 => w[ln * nt + l.ca[1] + (z >> 16) % 336] ^= 1 << ((z >> 32) % 32),
                2 | 12 | 13 | 14 => {
                    w[lastp.0 * nt + l.out[lastp.1]] ^= 1;
                    w[xq] ^= 1;
                    w[xq + 1] ^= 1;
                    x[xi] ^= 1;
                    assert!(sh.check(&mut w, &x) == (1, 0))
                }
                3 => {
                    w[ln * nt + l.ch[1] + (z >> 16) % 24] ^= 4;
                    gen(&mut w, ln, 1);
                    assert!(sh.check(&mut w, &x).0 == 0)
                }
                4 => x[z % sh.nx] ^= 1,
                7 => w[ln * nt + l.pv + 1 + (z >> 16) % 48] ^= 1 << ((z >> 32) % 32),
                8 => w[ln * nt + l.x + z % 4] ^= 8,
                9 => {
                    let i = lastp.0;
                    let e = (w[i * nt + l.sel] >> 4 & 3) as usize;
                    let (a, b) = ((e + 1) % 3, (e + 2) % 3);
                    let q = i * nt + l.ch[2];
                    w.copy_within(q + 8 * a..q + 8 * a + 8, q + 8 * b);
                    w[i * nt + l.sel] |= 0x30;
                    gen(&mut w, i, 2);
                    assert!(sh.check(&mut w, &x).0 == 1)
                }
                10 | 11 => {
                    for i in 0..m {
                        w[i * nt + l.sel] &= 0xffff;
                        if n == 11 {
                            w[i * nt + l.d + 3] = w[i * nt + l.pin + 2]
                        }
                    }
                }
                _ => {}
            }
            let mut c = sh.rowsm(&w, g);
            let ch = rch(g);
            let f = record(sh, &ch, &x);
            let tb = Tab::new(sh, &f);
            let mut ms = respond(sh, &c, &tb);
            let se = ses(sh, &rpos(sh, g), g);
            let mut cols: Vec<_> = se.xs.iter().map(|&x| col(sh, &c, x)).collect();
            if n == 5 {
                ms.v[sh.vpos(ln, z % 90)] ^= 1
            }
            if n == 6 {
                for i in subset(&tb.lam[1..200], 0) {
                    ms.v[sh.vpos(i + 1, 7)] ^= 1
                }
            }
            if n >= 12 {
                let p = 2 * l.out[lastp.1];
                let ww = wires(sh, &tb, &ms, true);
                let mut fx = Fx { w: &ww, acc: [0; 32], phi: vec![0; sh.k0], ab: None };
                circ(&mut fx, l);
                let er = fx.phi[p] ^ dot(&tb.lq, &(0..sh.mq).map(|i| emb(c.get(p, i))).collect::<Vec<_>>());
                assert!(er != 0);
                if n == 14 {
                    let u = 3 * sh.t;
                    let xs: Vec<u16> = (0..u).map(|j| kt().om[1 + j / 3 * sh.ns + j % 3]).collect();
                    let iv = kinv(xs.iter().map(|&x| (0..u).map(|i| kpw(x, sh.k0 + i)).collect()).collect()).unwrap();
                    for i in 0..u {
                        ms.q[i] ^= mul(er, emb((0..u).fold(0, |s, j| s ^ km(iv[i][j], kpw(xs[j], p)))))
                    }
                    let s2 = ses(sh, &vec![1; sh.t], g);
                    assert!(
                        checks(sh, &f, &ms, &s2, &s2.xs.iter().map(|&x| col(sh, &c, x)).collect::<Vec<_>>())
                            == [true; 5]
                    )
                } else {
                    let ys: Vec<Vec<u8>> = cols
                        .iter()
                        .zip(&se.xs)
                        .map(|(c, &x)| {
                            let mut y = vec![0u8; sh.cl + 64];
                            let e = kpw(x, p);
                            y[0] = e as u8;
                            y[64] = (e >> 8) as u8;
                            for r in 0..sh.rows {
                                let (a, b) = sh.bpos(r);
                                y[a] = c[r] as u8;
                                y[b] = (c[r] >> 8) as u8
                            }
                            unsafe { sh.toep(&sh.key, y.as_mut_ptr(), (2 * sh.rows).div_ceil(8)) };
                            y.truncate(sh.cl);
                            y
                        })
                        .collect();
                    let mut key = sh.key.clone();
                    for i in subset(&tb.lq[..200], er) {
                        let v = c.get(p, i);
                        c.set(p, i, v ^ 1);
                        let b = sh.bpos(i).0 - sh.sl;
                        key[b / 8 + 12] ^= 1 << (8 * (b % 8))
                    }
                    ms = respond(sh, &c, &tb);
                    cols = ys.iter().map(|y| sh.decode(y, if n == 13 { &key } else { &sh.key })).collect()
                }
            }
            let r = checks(sh, &f, &ms, &se, &cols);
            for i in 0..5 {
                cnt[i] += r[i] as usize
            }
            cnt[5] += (r == [true; 5]) as usize
        }
        println!("{:40} pass C0..C4 {:?} accepted {}/10", nm, &cnt[..5], cnt[5])
    }
    {
        let mut x2 = x.clone();
        x2[0] ^= 1;
        let c = sh.rowsm(&w, g);
        let f = record(sh, &rch(g), &x2);
        let mut ms = respond(sh, &c, &Tab::new(sh, &f));
        let mut v = vec![1u16];
        for q in 0..sh.d - 1 {
            let y = kt().om[1 + q % sh.t * sh.ns + q / sh.t];
            v.push(0);
            for i in (0..v.len()).rev() {
                v[i] = km(v[i], y) ^ if i > 0 { v[i - 1] } else { 0 }
            }
        }
        let dl = mul(ms.g[0][sh.p - 1] ^ f[5], emb(ki(v[sh.p - 1])));
        for p in 0..sh.d {
            ms.g[0][p] ^= mul(dl, emb(v[p]))
        }
        let se = ses(sh, &vec![9; sh.t], g);
        let a = checks(sh, &f, &ms, &se, &se.xs.iter().map(|&x| col(sh, &c, x)).collect::<Vec<_>>());
        let (mut ps, mut al) = (0, 0);
        for _ in 0..8 {
            let p = rpos(sh, g);
            let se = ses(sh, &p, g);
            let cs: Vec<_> = se.xs.iter().map(|&x| col(sh, &c, x)).collect();
            al += (checks(sh, &f, &ms, &se, &cs) == [true; 5]) as usize;
            let eb: Vec<F> = (0..16).map(|_| g.f()).collect();
            for j in 0..sh.t {
                let mut z = vec![0; sh.t];
                z[j] = 1;
                ps += (checks(sh, &f, &ms, &Ses::new(sh, &p, &z, &eb, true), &cs) == [true; 5]) as usize
            }
        }
        println!(
            "D-1 cheater (false x): known positions {:?}; random sessions {}/8; per query {}/{} expect {:.1}",
            a,
            al,
            ps,
            8 * sh.t,
            (8 * (sh.d - 1)) as f64 / sh.ns as f64
        )
    }
    for mode in 0..3 {
        if ND == 64 && mode == 1 {
            continue;
        }
        let sh = &Sh::new(484, 3, 3, 1, 1, 4, 65535, 99., 8, mode);
        let c = sh.rowsm(&w, g);
        let mut wl = commit(sh, c, Rng::new(b"s"), &mut [0.; 3]);
        let id = sh.id(&x, b"c");
        let nu = grind(8, &wl.rt, &id, 0);
        let nu2 = grind(8, &wl.rt, &id, nu + 1);
        let mk = |nu| {
            let d1 = d1of(&wl.rt, nu);
            let tb = Tab::new(sh, &record(sh, &Ch::derive(8, &id, &d1).unwrap(), &x));
            let m = respond(sh, &wl.c, &tb);
            (tb, Up { d1, rt: wl.rt, nu, m })
        };
        let ((t1, mut u), (t2, u2)) = (mk(nu), mk(nu2));
        let xt: Vec<u16> =
            (0..64).map(|n| (w[n / 32 * 12 * nt + l.ks[0] + n % 32 / 2] >> (16 * (n % 2))) as u16).collect();
        let ex = extract(sh, [&t1, &t2], [&u.m, &u2.m]) == Some(xt);
        let mut cc = Ch::derive(8, &id, &u.d1).unwrap();
        cc.r = pw(cc.r, 65536);
        let t3 = Tab::new(sh, &record(sh, &cc, &x));
        let e2 = extract(sh, [&t1, &t3], [&u.m, &respond(sh, &wl.c, &t3)]).is_none();
        let oor = wl.open(sh, &vec![sh.ns; sh.t]).is_none();
        let mut r = vec![];
        for e in 0..3 {
            let p = if e == 2 { vec![sh.ns - 1; sh.t] } else { rpos(sh, g) };
            let se = ses(sh, &p, g);
            let o = wl.open(sh, &p).unwrap();
            r.push(verify(sh, &x, b"c", &u, &se, &o));
            {
                let b = (p[0]) * DG;
                assert!(sh.leafh(&o.y[0])[..] == wl.lv[0][b..b + DG])
            }
            if e == 0 {
                let mut x2 = x.clone();
                let mut rp = 0;
                for i in 0..2000 {
                    x2[0] = x[0] ^ (i + 1);
                    rp += verify(sh, &x2, b"c", &u, &se, &o) as usize
                        + verify(sh, &x, &i.to_le_bytes(), &u, &se, &o) as usize
                }
                let mut p2 = p.clone();
                p2[3] ^= 1;
                let mut n = vec![verify(sh, &x, b"c", &u, &ses(sh, &p2, g), &o)];
                for q in [0, sh.sl + 5, sh.cl - 1] {
                    let mut o2 = o.clone();
                    o2.y[5][q] ^= 1;
                    n.push(verify(sh, &x, b"c", &u, &se, &o2))
                }
                let mut o2 = o.clone();
                o2.sib[1][100] ^= 1;
                n.push(verify(sh, &x, b"c", &u, &se, &o2));
                u.nu ^= 1;
                n.push(verify(sh, &x, b"c", &u, &se, &o));
                u.nu ^= 1;
                n.push(verify(sh, &x, b"c", &Up { d1: u.d1, rt: u.rt, nu: u.nu, m: u2.m.clone() }, &se, &o));
                for q in 0..4 {
                    let mut m2 = u.m.clone();
                    match q {
                        0 => m2.w[16 * sh.k - 1] ^= 1,
                        1 => m2.q[0] ^= 1,
                        2 => m2.g[1][sh.d - 1] ^= 1,
                        _ => m2.v[sh.d - 1] ^= 1,
                    }
                    n.push(verify(sh, &x, b"c", &Up { d1: u.d1, rt: u.rt, nu: u.nu, m: m2 }, &se, &o))
                }
                println!(
                    "mode {} replay x/ctx accepted {}/4000; tamper accepted {}/{}",
                    mode,
                    rp,
                    n.iter().filter(|&&b| b).count(),
                    n.len()
                )
            }
        }
        println!(
            "mode {} 3 sessions {:?} 4th refused {} out of range refused {} extract {} conj fails {}",
            mode,
            r,
            wl.open(sh, &rpos(sh, g)).is_none(),
            oor,
            ex,
            e2
        )
    }
    {
        let mut c = rch(g);
        let rk = |c: &Ch| {
            let t = Tab::new(sh, &record(sh, c, &x));
            let v: Vec<F> = (0..m + 128).map(|i| t.lrow(sh, i)).collect();
            (rank(&v[m..]), rank(&v))
        };
        let full = (0..200).filter(|_| rk(&rch(g)).0 == 128).count();
        let r0 = c.r;
        c.r = mul(r0, pw(r0, 1 << 64));
        let a = (c.ok(), rk(&c));
        c.r = emb(40000);
        let b = (c.ok(), rk(&c));
        c.r = emb(5);
        let h = (c.ok(), zpre(c.r, m));
        c.r = r0;
        c.t[1] = emb(3);
        let d = c.ok();
        c.t[1] = r0;
        c.g[1] = 0;
        println!(
            "mask rank 128: {}/200; r in GF(2^64): ok,(mask rank, mask+lane rank) {:?}; r in K\\H {:?}; r in H ok,Z {:?}; theta in K {}; g1=0 {}",
            full,
            a,
            b,
            h,
            d,
            c.ok()
        )
    }
    {
        let bit = |k: &[u64], i: usize| (k[i / 64] >> (i % 64) & 1) as u8;
        let mut ok = 0;
        for mode in 1 + (ND == 64) as u8..3 {
            let sh = &Sh::new(484, 3, 3, 1, 1, 4, 65535, 99., 8, mode);
            for _ in 0..20 {
                let mut b = [0u8; 256];
                g.fill(&mut b[..sh.sl]);
                unsafe { sh.toep(&sh.key, b.as_mut_ptr(), 8) };
                let k2 = &sh.key[sh.key.len() / 2..];
                ok += (0..512).all(|i| {
                    b[sh.sl + i / 8] >> (i % 8) & 1
                        == (0..8 * sh.sl).fold(0, |a, j| {
                            a ^ b[j / 8] >> (j % 8) & (bit(&sh.key, 768 + i - j) ^ bit(k2, 768 + 8 * sh.sl + i - 2 * j))
                        })
                }) as usize
            }
        }
        println!("T s = T1 s + T2 s^2 bit by bit {}/{}", ok, if ND == 64 { 20 } else { 40 });
        let u0 = |w: &[u32]| w[l.ch[0] + 8..l.ch[0] + 16].to_vec();
        let k = [7u32; 16];
        let s1 = &Sh::newc(484, 3, 3, 1, 1, 4, 65535, 99., 8, sh.mode, b"net", 2, false);
        let s2 = &Sh::newc(484, 3, 3, 1, 1, 4, 65535, 99., 8, sh.mode, b"ten", 0, false);
        let s3 = &Sh::new(484, 3, 3, 1, 1, 4, 65535, 99., 9, sh.mode);
        let z: Vec<_> = [sh, s1, s2, s3]
            .iter()
            .map(|s| {
                let (mut w, x) = s.witk(&mut Rng::new(b"same"), None, Some(&k));
                assert!(s.check(&mut w, &x) == (0, 0));
                let c = coins(s, &mut w, &x, b"c", b"seed");
                (u0(&w), s.id(&x, b"c"), { c.0 }.f(), { c.1 }.f(), w[m * nt], s.key[0])
            })
            .collect();
        let df = (1..4).all(|i| {
            z[i].0 != z[0].0
                && z[i].1 != z[0].1
                && z[i].2 != z[0].2
                && z[i].3 != z[0].3
                && z[i].4 != z[0].4
                && (z[i].5 != z[0].5) == (i > 1)
        });
        let mut w2 = w.clone();
        let cf = |w: &mut [u32], x: &[u16], c: &[u8]| {
            let c = coins(sh, w, x, c, b"seed");
            ({ c.0 }.f(), { c.1 }.f())
        };
        let c0 = cf(&mut w2, &x, b"c");
        let c1 = cf(&mut w2, &x, b"d");
        let mut x2 = x.clone();
        x2[1] ^= 1;
        let c2 = cf(&mut w2, &x2, b"c");
        w2[(m - 1) * nt + l.nw - 1] ^= 1;
        let c3 = cf(&mut w2, &x, b"c");
        let mut k2 = k;
        k2[0] ^= 1;
        let ua = u0(&sh.witk(&mut Rng::new(b"same"), None, Some(&k2)).0);
        let (_, mut wl) = wallet(sh, &mut w.clone(), &x, b"c", b"s");
        let (mut wt, _) = sh.wit(g, Some((&x, &w)));
        println!(
            "one seed, other class/network/b: u0, id, coins, salts, masks differ {}; other ctx/x/w: coins differ {}; u0 depends on the key {}; second challenge refused {}; constant s_td violates {:?}",
            df,
            [c1, c2, c3].iter().all(|c| c.0 != c0.0 && c.1 != c0.1),
            ua != z[0].0,
            wl.answer(sh, &x, b"d").is_none(),
            sh.check(&mut wt, &x)
        )
    }
    let sh = &Sh::newc(484, 3, 3, 1, 1, 4, 65535, 99., 8, sh.mode, b"net", 0, true);
    let mut same = 0;
    for it in 0..3 {
        let (w, x) = sh.wit(g, None);
        let c = sh.rowsm(&w, g);
        let ch = rch(g);
        let f = record(sh, &ch, &x);
        let tb = Tab::new(sh, &f);
        let ms = respond(sh, &c, &tb);
        let u = 3 * sh.t;
        let xs: Vec<u16> = (0..u + 1).map(|j| kt().om[1 + j * 400 + g.f() as usize % 400]).collect();
        let (mut w2, x2) = sh.wit(g, Some((&x, &w)));
        assert!(x == x2 && sh.check(&mut w2, &x) == (0, 0));
        let iv = btab(&minv(&(0..128).map(|j| tb.lrow(sh, m + j)).collect::<Vec<_>>()).unwrap());
        let mut tg = ms.w.clone();
        for i in 0..m {
            for j in 0..l.nw {
                let mut y = w2[i * nt + j];
                while y != 0 {
                    tg[32 * j + y.trailing_zeros() as usize] ^= tb.lam[i];
                    y &= y - 1
                }
            }
        }
        w2[m * nt..].fill(0);
        for v in 0..32 * l.nw {
            let z = ap(&iv, tg[v]);
            for i in 0..128 {
                w2[(m + i) * nt + v / 32] |= ((z >> i & 1) as u32) << (v % 32)
            }
        }
        let mut c2 = sh.rowsm(&w2, g);
        for r in sh.rn + 16..sh.rows {
            c2.set(sh.d - 1, r, c.get(sh.d - 1, r))
        }
        let vi =
            kinv(xs[..u].iter().map(|&x| (0..u).map(|i| kpw(x, sh.k0 + i)).collect()).collect()).expect("tail rank");
        let a: Vec<_> = xs.iter().map(|&x| col(sh, &c, x)).collect();
        let b: Vec<_> = xs.iter().map(|&x| col(sh, &c2, x)).collect();
        for r in 0..sh.rn {
            for i in 0..u {
                let z = (0..u).fold(c2.get(sh.k0 + i, r), |s, j| s ^ km(vi[i][j], a[j][r] ^ b[j][r]));
                c2.set(sh.k0 + i, r, z)
            }
        }
        let m2 = respond(sh, &c2, &tb);
        let (p0, p1) = (ch.g[0] ^ emb(sh.rn as u16), ch.g[1]);
        for p in 0..sh.d {
            let (d0, d1) = (m2.g[0][p] ^ ms.g[0][p], m2.g[1][p] ^ ms.g[1][p]);
            let t = mul(p1, d1);
            for (q, z) in [mul(p0, d0) ^ mul(t, kt().delta), mul(p0, d1) ^ mul(p1, d0) ^ t].iter().enumerate() {
                let z = ap(&kt().co, *z);
                for e in 0..8 {
                    let r = sh.rn + 8 * q + e;
                    let y = c2.get(p, r) ^ (z >> (16 * e)) as u16;
                    c2.set(p, r, y)
                }
            }
        }
        let b2: Vec<_> = xs.iter().map(|&x| col(sh, &c2, x)).collect();
        same += (respond(sh, &c2, &tb) == ms && a[..u] == b2[..u] && (0..16).all(|r| c2.get(sh.p - 1, sh.rn + r) == 0))
            as usize;
        if it == 0 {
            let ka: Vec<u16> = (0..=u)
                .map(|j| ki((0..=u).filter(|&i| i != j).fold(kpw(xs[j], sh.k0), |s, i| km(s, xs[i] ^ xs[j]))))
                .collect();
            let c3 = sh.rowsm(&w, g);
            let a3: Vec<_> = xs.iter().map(|&x| col(sh, &c3, x)).collect();
            let rel = |a: &Vec<Vec<u16>>, r: usize| (0..=u).fold(0, |s, j| s ^ km(ka[j], a[j][sh.mq + r]));
            println!(
                "3t+1 points: relation equal for same witness/fresh tails {}/{}, equal for trapdoor witness {}/{}",
                (0..m).filter(|&r| rel(&a, r) == rel(&a3, r)).count(),
                m,
                (0..m).filter(|&r| rel(&a, r) == rel(&b2, r)).count(),
                m
            )
        }
    }
    println!("identical (msg, 3t columns) from the trapdoor witness {}/3", same)
}
