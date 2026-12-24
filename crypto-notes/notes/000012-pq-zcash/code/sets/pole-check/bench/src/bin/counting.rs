// counting variant; args: LOG_H LOG_V0 LOG(V0/V1) KEYS TABLES PROBES
#![allow(dead_code)]
include!("../field.rs");
fn rhs(c: &[u64], w: &[E]) -> E {
    let (mut a, mut b) = (0u64, 0u64);
    for ch in 0..(c.len() + 31) / 32 {
        let (mut x, mut y) = (0u128, 0u128);
        for i in ch * 32..c.len().min(ch * 32 + 32) {
            x += c[i] as u128 * w[i].0 as u128;
            y += c[i] as u128 * w[i].1 as u128
        }
        a = red(a + r128(x));
        b = red(b + r128(y))
    }
    E(a, b)
}
#[inline(always)]
fn rd(b: &[u8], bit: usize, w: u32) -> u64 {
    unsafe { (std::ptr::read_unaligned(b.as_ptr().add(bit >> 3) as *const u64) >> (bit & 7)) & ((1u64 << w) - 1) }
}
#[inline(always)]
fn wr(b: &mut [u8], bit: usize, v: u64) {
    unsafe {
        let p = b.as_mut_ptr().add(bit >> 3) as *mut u64;
        std::ptr::write_unaligned(p, std::ptr::read_unaligned(p) | (v << (bit & 7)))
    }
}
struct Lv {
    lo: Vec<u8>,
    hi: Vec<u64>,
    off: Vec<u32>,
    lb: u32,
    nb: usize,
    s: Vec<E>,
}
impl Lv {
    fn build(mut k: Vec<u64>, lh: u32, v: usize, w: &[E]) -> (Lv, f64) {
        k.sort_unstable();
        let n = k.len();
        let h = 1usize << lh;
        let lb = (h * v / n).max(1).ilog2();
        let nb = h >> lb;
        let mut e = Lv {
            lo: huge(n * lb as usize / 8 + 64),
            hi: huge((n + v * nb) / 64 + 2),
            off: vec![0; v + 1],
            lb,
            nb,
            s: huge(v),
        };
        for (i, &q) in k.iter().enumerate() {
            let (y, x) = ((q >> lh) as usize, q & (h as u64 - 1));
            wr(&mut e.lo, i * lb as usize, x & ((1 << lb) - 1));
            let p = i + y * nb + (x >> lb) as usize;
            e.hi[p >> 6] |= 1 << (p & 63);
            e.off[y + 1] += 1
        }
        for y in 0..v {
            e.off[y + 1] += e.off[y]
        }
        let t = Instant::now();
        let mut b = vec![0u32; 64 * n / v + 256];
        for y in 0..v {
            let l = e.col(y, &mut b);
            let (mut a, mut c) = (0u128, 0u128);
            for i in 0..l {
                pf(w.as_ptr().wrapping_add(b[i + 12] as usize));
                let q = w[b[i] as usize];
                a += q.0 as u128;
                c += q.1 as u128
            }
            e.s[y] = E(r128(a), r128(c))
        }
        let d = t.elapsed().as_secs_f64() * 1e9 / n as f64;
        (e, d)
    }
    #[inline(always)]
    fn col(&self, y: usize, b: &mut [u32]) -> usize {
        let (o, l) = (self.off[y] as usize, (self.off[y + 1] - self.off[y]) as usize);
        let base = o + y * self.nb;
        let mut wi = base >> 6;
        let mut w = self.hi[wi] & (!0u64 << (base & 63));
        for i in 0..l {
            while w == 0 {
                wi += 1;
                w = self.hi[wi]
            }
            let p = wi * 64 + w.trailing_zeros() as usize;
            w &= w - 1;
            b[i] = (((p - base - i) as u64) << self.lb | rd(&self.lo, (o + i) * self.lb as usize, self.lb)) as u32
        }
        l
    }
    fn bits(&self) -> f64 {
        (self.lo.len() * 8 + self.hi.len() * 64 + self.off.len() * 32) as f64 / *self.off.last().unwrap() as f64
    }
}
// T tables of n keys (a shard: v0 columns), two levels; alpha = y | x0 | x1
fn run(lh: u32, lv: u32, d1: u32, n: usize, tt: usize, np: usize) {
    let (h, v) = (1usize << lh, 1usize << lv);
    let mut g = R(7);
    let w = wtab(E(g.n() % P, g.n() % P), h);
    let inv = itab(h);
    let c0 = |a: u64| a >> (64 - lv - lh);
    let c1 = |a: u64| (a >> (64 - lv + d1)) << lh | (a & (h as u64 - 1));
    let mut tb = vec![];
    let mut keep = vec![];
    let mut tj = 0.0;
    for _ in 0..tt {
        let k: Vec<u64> = (0..n).map(|_| g.n()).collect();
        keep.push(k[..200].to_vec());
        let (a, x) = Lv::build(k.iter().map(|&a| c0(a)).collect(), lh, v, &w);
        let (b, y) = Lv::build(k.iter().map(|&a| c1(a)).collect(), lh, v >> d1, &w);
        tj += x + y;
        tb.push([a, b])
    }
    println!(
        "h 2^{} column {:.0}/{:.0} holder bits/entry {:.2}+{:.2} join {:.1} ns/entry",
        lh,
        n as f64 / v as f64,
        n as f64 / (v >> d1) as f64,
        tb[0][0].bits(),
        tb[0][1].bits(),
        tj / tt as f64
    );
    let mut pr: Vec<(u32, u64)> = (0..np).map(|_| ((g.n() % tt as u64) as u32, g.n())).collect();
    let hold = |pr: &[(u32, u64)], force: bool| {
        let mut c = huge::<u64>(h);
        let mut hint = vec![0u8; pr.len()];
        let mut b = vec![0u32; (64 * n / v << d1) + 256];
        let mut pairs = 0;
        for (i, &(z, a)) in pr.iter().enumerate() {
            if i + 2 < pr.len() {
                let q = &tb[pr[i + 2].0 as usize][0];
                let y = (c0(pr[i + 2].1) >> lh) as usize;
                let o = q.off[y] as usize;
                for j in 0..3 {
                    pf(q.lo.as_ptr().wrapping_add(o * q.lb as usize / 8 + 64 * j));
                    pf(q.hi.as_ptr().wrapping_add((o + y * q.nb) / 64 + 8 * j))
                }
            }
            if i + 6 < pr.len() {
                pf(&tb[pr[i + 6].0 as usize][0].off[(c0(pr[i + 6].1) >> lh) as usize])
            }
            hint[i] = 2;
            for l in 0..2 {
                let q = if l == 0 { c0(a) } else { c1(a) };
                let (y, x) = ((q >> lh) as usize, q as usize & (h - 1));
                let m = tb[z as usize][l].col(y, &mut b);
                if !force && b[..m].binary_search(&(x as u32)).is_ok() {
                    continue;
                }
                hint[i] = l as u8;
                let mut acc = 0u128;
                for k in 0..m {
                    unsafe {
                        let e2 = *b.get_unchecked(k + 16) as usize;
                        pf(inv.as_ptr().wrapping_add(h + x - e2));
                        pf(c.as_ptr().wrapping_add(e2));
                        let xp = *b.get_unchecked(k) as usize;
                        let t = *inv.get_unchecked(h + x - xp);
                        acc += t as u128;
                        let q = c.get_unchecked_mut(xp);
                        *q = lazy(*q + P - t)
                    }
                }
                c[x] = lazy(c[x] + r128(acc));
                pairs += m;
                break;
            }
        }
        for q in c.iter_mut() {
            *q = red(*q)
        }
        (c, hint, pairs)
    };
    let chk = |pr: &[(u32, u64)], hint: &[u8], c: &[u64]| {
        let mut l = E(0, 0);
        for (i, &(z, a)) in pr.iter().enumerate() {
            if hint[i] < 2 {
                let q = if hint[i] == 0 { c0(a) } else { c1(a) };
                l = eadd(l, emul(tb[z as usize][hint[i] as usize].s[(q >> lh) as usize], w[q as usize & (h - 1)]))
            }
        }
        l == rhs(c, &w)
    };
    for mode in 0..2 {
        if mode == 1 {
            pr.sort_unstable_by_key(|p| c0(p.1) & (h as u64 - 1))
        }
        let t = Instant::now();
        let (c, hint, pairs) = hold(&pr, false);
        let dt = t.elapsed().as_secs_f64();
        let f = |k| hint.iter().filter(|&&x| x == k).count() as f64 / np as f64;
        println!(
            "mode {} holder {:.2} ns/pair {:.2} us/probe; level1 2^{:.2} slow 2^{:.2} identity {}",
            mode,
            dt * 1e9 / pairs as f64,
            dt * 1e6 / np as f64,
            f(1).log2(),
            f(2).log2(),
            chk(&pr, &hint, &c)
        );
        assert!(chk(&pr, &hint, &c));
    }
    let (mut slow, mut forged) = (0, 0);
    for z in 0..tt {
        for &a in &keep[z][..200 / tt] {
            let p = [(z as u32, a), pr[5], pr[9]];
            let (c, mut hi, _) = hold(&p, false);
            if hi[0] == 2 {
                slow += 1
            }
            for l in 0..2 {
                hi[0] = l;
                if chk(&p, &hi, &c) {
                    forged += 1
                }
            }
            let (c, hi, _) = hold(&p, true);
            if chk(&p, &hi, &c) {
                forged += 1
            }
        }
    }
    println!("members sent to slow path {} forged accepted {}", slow, forged);
    assert_eq!(forged, 0);
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 7 {
        eprintln!("usage: counting LOG_H LOG_V0 LOG(V0/V1) KEYS TABLES PROBES");
        std::process::exit(2)
    }
    let p = |i: usize| a[i].parse::<usize>().unwrap();
    run(p(1) as u32, p(2) as u32, p(3) as u32, p(4), p(5), p(6))
}
