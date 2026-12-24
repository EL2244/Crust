// The reduction's decoder, run on the log of an honest proof with noise on unopened leaves. Products in K are counted by formula at the call sites.
pub static CNT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn cnt(n: usize) {
    CNT.fetch_add(n as u64, std::sync::atomic::Ordering::Relaxed);
}
unsafe fn inw(v: *mut u64, w: usize, m: usize, x0: u64) {
    if m == 0 {
        return;
    }
    let h = w << (m - 1);
    inw(v, w, m - 1, x0);
    inw(v.add(h), w, m - 1, x0 + (1 << (m - 1)));
    let tw = omega_fast(x0 >> (m - 1));
    let (t, y, mut i) = (_mm_cvtsi64_si128(tw as i64), v.add(h), 0);
    while i + 4 <= h {
        let a = _mm256_loadu_si256(v.add(i) as _);
        _mm256_storeu_si256(y.add(i) as _, _mm256_xor_si256(a, _mm256_loadu_si256(y.add(i) as _)));
        _mm256_storeu_si256(v.add(i) as _, _mm256_xor_si256(a, mul4(y.add(i), t)));
        i += 4;
    }
    while i < h {
        *y.add(i) ^= *v.add(i);
        *v.add(i) ^= kmul(*y.add(i), tw);
        i += 1;
    }
}
fn inv(v: &mut [u64], w: usize, m: usize, x0: u64) {
    assert!(v.len() == w << m);
    cnt((w << m) * m / 2);
    unsafe { inw(v.as_mut_ptr(), w, m, x0) }
}
fn fwd(src: &[u64], w: usize, m: usize, x0: u64, o: &mut [u64]) {
    assert!(src.len() == w << m && o.len() == w << m);
    cnt((w << m) * m / 2);
    unsafe { ntt(o.as_mut_ptr(), src.as_ptr(), w, m, x0, !0, w << m) }
}
fn binv(v: &mut [u64]) {
    let mut p = vec![1u64; v.len() + 1];
    for i in 0..v.len() {
        p[i + 1] = kmul(p[i], v[i]);
    }
    let mut r = kinv(p[v.len()]);
    for i in (0..v.len()).rev() {
        let x = kmul(r, p[i]);
        r = kmul(r, v[i]);
        v[i] = x;
    }
    cnt(3 * v.len() + 126);
}
fn lg2(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}
/// prod (Z + a), coefficients on X_p
fn vanp(a: &[u64]) -> Vec<u64> {
    let m = lg2(a.len() + 1);
    let mut v: Vec<u64>;
    if a.len() < 16 {
        v = (0..1u64 << m).map(|x| a.iter().fold(1, |s, e| kmul(s, omega_fast(x) ^ e))).collect();
        cnt(a.len() << m);
    } else {
        let (mut p, mut q) = (vanp(&a[..a.len() / 2]), vanp(&a[a.len() / 2..]));
        p.resize(1 << m, 0);
        q.resize(1 << m, 0);
        let mut u = vec![0; 1 << m];
        v = vec![0; 1 << m];
        fwd(&p, 1, m, 0, &mut u);
        fwd(&q, 1, m, 0, &mut v);
        for (x, y) in v.iter_mut().zip(&u) {
            *x = kmul(*x, *y);
        }
        cnt(1 << m);
    }
    inv(&mut v, 1, m, 0);
    v.truncate(a.len() + 1);
    v
}
/// w polynomials of d <= 2^m coefficients from their values row(x) on d of the points s (densest cosets first)
fn interp(s: &[u32], d: usize, w: usize, m: usize, n: usize, row: &mut dyn FnMut(u32, &mut [u64])) -> (Vec<u64>, usize) {
    let nc = n.div_ceil(1 << m);
    let mut by = vec![vec![]; nc];
    for x in s {
        by[*x as usize >> m].push(*x);
    }
    by.sort_by_key(|c: &Vec<u32>| usize::MAX - c.len());
    let mut left = d;
    for c in by.iter_mut() {
        c.truncate(left);
        left -= c.len();
    }
    assert!(left == 0, "too few points");
    by.retain(|c| !c.is_empty());
    let mut p = vanp(&by.iter().flatten().map(|x| omega_fast(*x as u64)).collect::<Vec<_>>());
    p.resize(2 << m, 0);
    let dp: Vec<u64> = (0..1usize << m).map(|q| (0..=m).filter(|b| q >> b & 1 == 0).fold(0, |s, b| s ^ p[q | 1 << b])).collect();
    let (j0, mut e, mut g, mut buf) = (nc.next_multiple_of(2) as u64, vec![0; 1 << m], vec![0u64; w << m], vec![0u64; w << m]);
    for c in &by {
        let j = c[0] as u64 >> m;
        fwd(&dp, 1, m, j << m, &mut e);
        let k = omega_fast(j) ^ omega_fast(j0);
        let mut v: Vec<u64> = c.iter().map(|x| kmul(e[*x as usize & ((1 << m) - 1)], k)).collect();
        binv(&mut v);
        buf.fill(0);
        for (x, v) in c.iter().zip(&v) {
            let o = &mut buf[(*x as usize & ((1 << m) - 1)) * w..][..w];
            row(*x, o);
            for y in o {
                *y = kmul(*y, *v);
            }
        }
        cnt(c.len() * (w + 1));
        inv(&mut buf, w, m, j << m);
        for (a, b) in g.iter_mut().zip(&buf) {
            *a ^= b;
        }
    }
    let mut pe = vec![0; 2 << m];
    fwd(&p, 1, m + 1, j0 << m, &mut pe);
    fwd(&g, w, m, j0 << m, &mut buf);
    for (o, k) in buf.chunks_mut(w).zip(&pe) {
        for y in o {
            *y = kmul(*y, *k);
        }
    }
    cnt(w << m);
    inv(&mut buf, w, m, j0 << m);
    (buf, by.len())
}
/// positions among s (k + 2r points) where y leaves the nearest polynomial of k coefficients
fn errs(s: &[u32], y: &[u64], r: usize) -> Vec<usize> {
    let a: Vec<u64> = s.iter().map(|x| omega_fast(*x as u64) ^ omega(1 << 40)).collect();
    let n = a.len();
    let mut v: Vec<u64> = (0..n).map(|i| (0..n).filter(|j| *j != i).fold(1, |p, j| kmul(p, a[i] ^ a[j]))).collect();
    binv(&mut v);
    for i in 0..n {
        v[i] = kmul(v[i], y[i]);
    }
    let sy: Vec<u64> = (0..2 * r)
        .map(|_| {
            let t = v.iter().fold(0, |s, e| s ^ e);
            for i in 0..n {
                v[i] = kmul(v[i], a[i]);
            }
            t
        })
        .collect();
    cnt(n * n + n * (2 * r + 1));
    let (mut c, mut b, mut l, mut m, mut bi) = (vec![1u64], vec![1u64], 0, 1, 1u64);
    for i in 0..2 * r {
        let d = (0..=l.min(c.len() - 1)).fold(0, |s, j| s ^ kmul(c[j], sy[i - j]));
        cnt(l + 1);
        if d == 0 {
            m += 1;
            continue;
        }
        let (t, k) = (c.clone(), kmul(d, bi));
        c.resize(c.len().max(b.len() + m), 0);
        for j in 0..b.len() {
            c[j + m] ^= kmul(k, b[j]);
        }
        cnt(b.len() + 1);
        if 2 * l <= i {
            l = i + 1 - l;
            b = t;
            bi = kinv(d);
            m = 1;
            cnt(126);
        } else {
            m += 1;
        }
    }
    c.resize(l + 1, 0);
    cnt(n * l);
    (0..n).filter(|i| c.iter().fold(0, |s, e| kmul(s, a[*i]) ^ e) == 0).collect()
}
#[derive(Default, Clone)]
pub struct Seen {
    pub ha: Vec<u64>,
    pub comb: Vec<F>,
    pub sd: Vec<u64>,
    pub g: Vec<u64>,
    pub op: Vec<(usize, u64, Vec<u64>)>,
    pub rt: Vec<Dg>,
}
pub static SEEN: std::sync::Mutex<Option<Seen>> = std::sync::Mutex::new(None);
pub fn table(msg: &[u64], w: usize, m: usize, n: usize) -> Vec<u64> {
    let mut s = msg[..msg.len().min(w << m)].to_vec();
    s.resize(w << m, 0);
    let mut t = vec![0; n.next_multiple_of(1 << m) * w];
    for (j, o) in t.chunks_mut(w << m).enumerate() {
        unsafe { ntt(o.as_mut_ptr(), s.as_ptr(), w, m, (j as u64) << m, !0, w << m) }
    }
    t.truncate(n * w);
    t
}
fn zs(v: &Seen, w: usize, rho: usize) -> Vec<u64> {
    let mut z = vec![0; w << lg2(rho)];
    for (o, s) in z.chunks_mut(w).zip(v.sd.chunks(2)).take(rho) {
        o[0] = s[0];
        for i in 1..w {
            o[i] = kmul(o[i - 1], s[1]);
        }
    }
    z
}
/// the decoder: proof's words (v) and the two logged tables give the rows' coefficients
pub fn decode(sh: &crate::circuit::Shape, f0: Fmt, v: &Seen, u0: &[u64], u1: &[u64]) -> Vec<u64> {
    let (p, w, k, m0, m1) = (sh.pin.unwrap(), sh.pw(), sh.nfin, sh.m(0), sh.m(1));
    let (n0, n1, r, tw) = (u0.len() / f0.total(), u1.len() / w, p.rho - 1, f0.total());
    let mut c0 = CNT.load(std::sync::atomic::Ordering::Relaxed);
    let cs = c0;
    let mut lap = |s: String| {
        let c = CNT.load(std::sync::atomic::Ordering::Relaxed);
        print!("{s} {:.1}M; ", (c - c0) as f64 / 1e6);
        c0 = c;
    };
    let (z, lz, lgg) = (zs(v, w, p.rho), lg2(p.rho), lg2(v.g.len()));
    cnt(w * p.rho);
    let mut g = v.g.clone();
    g.resize(1 << lgg, 0);
    let (mut eg, mut ez, mut s1) = (vec![0; 1 << lgg], vec![0; w << lz], vec![]);
    for x0 in (0..n1).step_by(1 << lz) {
        if x0 % (1 << lgg) == 0 {
            fwd(&g, 1, lgg, x0 as u64, &mut eg);
        }
        fwd(&z, w, lz, x0 as u64, &mut ez);
        for (i, a) in ez.chunks(w).enumerate() {
            let y = unsafe {
                kred(
                    a.iter().zip(&u1[(x0 + i) * w..][..w]).fold(_mm_setzero_si128(), |s, (x, y)| _mm_xor_si128(s, kwide(*x, *y))),
                )
            };
            if y == eg[(x0 + i) % (1 << lgg)] {
                s1.push((x0 + i) as u32);
            }
        }
    }
    cnt(n1 * w);
    lap(format!("points1 {}", s1.len()));
    s1.truncate(k + 2 * r);
    let co = prg(&[7; 4], 9, w);
    let y: Vec<u64> =
        s1.iter().map(|x| u1[*x as usize * w..][..w].iter().zip(&co).fold(0, |s, (a, b)| s ^ kmul(*a, *b))).collect();
    cnt(s1.len() * w);
    let e = errs(&s1, &y, r);
    for i in e.iter().rev() {
        s1.remove(*i);
    }
    lap(format!("errors {}", e.len()));
    let (f, q) = interp(&s1, k, w, m1, n1, &mut |x, o| o.copy_from_slice(&u1[x as usize * w..][..w]));
    lap(format!("rows1 ({q} cosets)"));
    let (mut ef, mut s0, nk) = (vec![0; 3 << m0], vec![], tw - 3 * sh.zk as usize);
    for x0 in (0..n0).step_by(1 << m0) {
        fwd(&f, 3, m0, x0 as u64, &mut ef);
        for (i, u) in u0[x0 * tw..].chunks(tw).take(1 << m0).enumerate() {
            let mut s = Wide::zero();
            for (c, y) in v.comb.iter().zip(&u[..nk]) {
                s.acc(c.widek(*y));
            }
            if sh.zk {
                s.acc(v.comb[nk].wide(&F([u[nk], u[nk + 1], u[nk + 2]])));
            }
            if s.red().0 == ef[3 * i..3 * i + 3] {
                s0.push((x0 + i) as u32);
            }
        }
    }
    cnt(n0 * (3 * nk + 6 * sh.zk as usize));
    lap(format!("points0 {}", s0.len()));
    if s0.len() < sh.dim(0) {
        print!("FAIL too few points; ");
        return vec![1; f0.w << m0];
    }
    let (mut ha, mut tmp) = (v.ha.clone(), vec![0; tw + 8]);
    ha.resize(f0.w + 16, 0);
    cnt(sh.dim(0) * f0.w * f0.ns);
    let (o, q) = interp(&s0, sh.dim(0), f0.w, m0, n0, &mut |x, o| {
        let u = &u0[x as usize * tw..][..tw];
        unsafe {
            dress(f0, &ha, &std::array::from_fn(|i| if i < f0.ns { u[i] } else { 0 }), u[f0.ns..].as_ptr(), tmp.as_mut_ptr());
        }
        o.copy_from_slice(&tmp[f0.ns..tw])
    });
    lap(format!("rows0 ({q} cosets)"));
    let c = CNT.load(std::sync::atomic::Ordering::Relaxed) - cs;
    print!("ALL 2^{:.2} products, look-ups 2^{:.2}; ", (c as f64).log2(), ((n0 * (tw / 8 + 2) + n1 * (w / 8 + 2)) as f64).log2());
    o
}
/// builds the log, spoils it, decodes, compares
pub fn trial(sh: &crate::circuit::Shape, f0: Fmt, v: &Seen, msg: &[u64], fw: &[u64], salt: &[u64], id: u64, x: &[u64]) {
    let (p, w, tw) = (sh.pin.unwrap(), sh.pw(), f0.total());
    let (n0, n1, d0) = (sh.lv[0].t << sh.lv[0].d, sh.lv[1].t << sh.lv[1].d, sh.dim(0));
    let mut ha = v.ha.clone();
    ha.resize(f0.w + 16, 0);
    let mut u0 = vec![0; n0 * tw + 8];
    {
        let t = table(&msg[..f0.w * d0], f0.w, sh.m(0), n0);
        for i in 0..n0 {
            unsafe {
                dress(
                    f0,
                    &ha,
                    &std::array::from_fn(|j| if f0.ns > 0 { salt[8 * i + j] } else { 0 }),
                    t[i * f0.w..].as_ptr(),
                    u0.as_mut_ptr().add(i * tw),
                );
            }
        }
    }
    u0.truncate(n0 * tw);
    let mut u1 = table(&fw[..3 * d0], w, sh.m(1), n1);
    let same =
        v.op.iter()
            .all(|(l, x, d)| if *l == 0 { u0[*x as usize * tw..][..tw] == d[..] } else { u1[*x as usize * w..][..w] == d[..] });
    let md = std::env::var("DECODE").unwrap();
    if md.contains("l") {
        let mut f1 = f0;
        (f1.level, f1.w, f1.ns) = (1, w, 0);
        for (l, f, u) in [(0, f0, &u0), (1, f1, &u1)] {
            logged(f, sh.lv[l].d, sh.lv[l].t, u, &v.rt[l], id);
        }
    }
    for bad in [false, true] {
        if !md.contains(["h", "w"][bad as usize]) {
            continue;
        }
        let ev = |k: &str| std::env::var(k).map_or(0usize, |x| x.parse().unwrap());
        let (xe, a0) = (
            ev("MORE_ERRORS"),
            if ev("KEPT") > 0 { d0 + ev("KEPT") - 2 } else { (n0 as f64 * (d0 - 1) as f64).sqrt().ceil() as usize },
        );
        if bad {
            let mut st = 0x9e3779b97f4a7c15u64 ^ id;
            let mut rn = || {
                st ^= st << 13;
                st ^= st >> 7;
                st ^= st << 17;
                st.wrapping_mul(0x2545f4914f6cdd1d)
            };
            let z = table(&zs(v, w, p.rho), w, lg2(p.rho), n1);
            for (l, n, a, ww) in [(0, n0, a0, tw), (1, n1, p.a, w)] {
                let mut keep = vec![0u8; n];
                let mut c = 0;
                for o in v.op.iter().filter(|o| o.0 == l) {
                    keep[o.1 as usize] = 2;
                    c += 1;
                }
                while c < a {
                    let i = rn() as usize % n;
                    if keep[i] == 0 {
                        keep[i] = 1;
                        c += 1;
                    }
                }
                let u = if l == 0 { &mut u0 } else { &mut u1 };
                let mut e = 0;
                for i in 0..n {
                    if keep[i] == 0 {
                        for y in &mut u[i * ww..][..ww] {
                            *y = rn();
                        }
                    } else if l == 1 && keep[i] == 1 && e < p.rho - 1 + xe && rn() % 4 == 0 {
                        e += 1;
                        let (d, j) = (rn() | 1, rn() as usize % (w - 1));
                        u[i * w + j] ^= kmul(d, z[i * w + j + 1]);
                        u[i * w + j + 1] ^= kmul(d, z[i * w + j]);
                    }
                }
            }
        }
        print!(
            "DEC id {id} rank {} nb {} {} (n {n0}, {n1}; kept {}, {}; r {}; opened = log {same}): ",
            x[6],
            sh.nb,
            ["whole", "worst"][bad as usize],
            if bad { a0 } else { n0 },
            if bad { p.a } else { n1 },
            p.rho - 1
        );
        let o = decode(sh, f0, v, &u0, &u1);
        println!("equal {}", o[..f0.w * d0] == msg[..f0.w * d0] && o[f0.w * d0..].iter().all(|y| *y == 0));
    }
}

/// all calls of a tree as a log indexed by output; the table is read down from the root that the proof shows
fn logged(f: Fmt, d: usize, t: usize, u: &[u64], root: &Dg, id: u64) {
    let (tw, k) = (f.total(), f.key());
    let n = t << d;
    let mut lg: Vec<[u64; 17]> = Vec::with_capacity(n * (f.blocks() + 1) + 99);
    let mut put = |cv: &Dg, m: &[u64; 8], ct: u64, lf: u64| {
        let o = compress(cv, m, ct, lf);
        let mut e = [0; 17];
        e[..4].copy_from_slice(cv);
        e[4..12].copy_from_slice(m);
        e[12..16].copy_from_slice(&o);
        e[16] = ct;
        lg.push(e);
        o
    };
    let cat = |a: &Dg, b: &Dg| -> [u64; 8] { std::array::from_fn(|i| if i < 4 { a[i] } else { b[i - 4] }) };
    let mut v: Vec<Dg> = (0..n)
        .map(|x| {
            (0..f.blocks()).fold(kx(&k, 0), |s, c| {
                put(
                    &s,
                    &std::array::from_fn(|i| {
                        if 8 * c + i < tw {
                            u[x * tw + 8 * c + i]
                        } else if 8 * c + i == tw {
                            f.level << 40 | x as u64
                        } else {
                            0
                        }
                    }),
                    f.ct(2, 0, c as u64),
                    lfk(c, tw + 1),
                )
            })
        })
        .collect();
    for h in 1..d {
        let q = kn(&k, h);
        v = v
            .chunks(2)
            .enumerate()
            .map(|(i, p)| put(&[q[0] | i as u64 & 1, q[1], q[2], q[3]], &cat(&p[0], &p[1]), f.ct(3, h as u64, 0), LF))
            .collect();
    }
    let q = kx(&k, 31);
    let (mut s, mut cv) = (q, vec![]);
    for j in 0..t {
        s = put(&s, &cat(&v[2 * j], &v[2 * j + 1]), f.ct(4, 0, j as u64), lfk(j, 8 * t));
        if j % 16 == 15 || j + 1 == t {
            cv.push(std::mem::replace(&mut s, q));
        }
    }
    fn up(f: &Fmt, at: usize, k: &Dg, cv: &[Dg], root: bool, put: &mut dyn FnMut(&Dg, &[u64; 8], u64, u64) -> Dg) -> Dg {
        if cv.len() == 1 {
            return cv[0];
        }
        let h = cv.len().next_power_of_two() / 2;
        let (a, b) = (up(f, at, k, &cv[..h], false, put), up(f, at + h, k, &cv[h..], false, put));
        put(k, &[a, b].concat().try_into().unwrap(), f.ct(5, h as u64, at as u64), 64 | (20 | 8 * root as u64) << 32)
    }
    up(&f, 0, &q, &cv, true, &mut put);
    let mut st = 88172645463325252u64;
    for i in (1..lg.len()).rev() {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        lg.swap(i, st as usize % (i + 1));
    }
    let mk = (4 * lg.len()).next_power_of_two() / 2 - 1;
    let mut ix = vec![!0u32; mk + 1];
    for (i, e) in lg.iter().enumerate() {
        let mut a = e[12] as usize & mk;
        while ix[a] != !0 {
            a = (a + 1) & mk;
        }
        ix[a] = i as u32;
    }
    let (mut o, mut c, mut sk) = (vec![0u64; n * tw + 8], 0usize, vec![(*root, 0usize)]);
    while let Some((y, x)) = sk.pop() {
        c += 1;
        let mut a = y[0] as usize & mk;
        let e = loop {
            if ix[a] == !0 {
                break None;
            }
            let e = &lg[ix[a] as usize];
            if e[12..16] == y {
                break Some(e);
            }
            a = (a + 1) & mk;
        };
        let Some(e) = e else { continue };
        let (b, w) = ((e[16] >> 16 & 255) as usize, |i: usize| -> Dg { e[i..i + 4].try_into().unwrap() });
        match e[16] >> 44 & 7 {
            5 => sk.extend([(w(4), 0), (w(8), 0)]),
            4 => {
                if b % 16 > 0 {
                    sk.push((w(0), 0));
                }
                sk.extend([(w(4), 2 * b), (w(8), 2 * b + 1)])
            }
            3 => sk.extend([(w(4), 2 * x), (w(8), 2 * x + 1)]),
            _ => {
                let m = 8.min(tw - 8 * b);
                o[x * tw + 8 * b..][..m].copy_from_slice(&e[4..4 + m]);
                if b > 0 {
                    sk.push((w(0), x));
                }
            }
        }
    }
    println!(
        "LOG id {id} level {}: {} calls, {c} look-ups, table read from the proof's root equal {}",
        f.level,
        lg.len(),
        o[..n * tw] == *u
    );
}
