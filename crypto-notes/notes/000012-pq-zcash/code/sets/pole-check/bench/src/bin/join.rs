// args: LOG_H LOG_V0 LOG_COLUMNS LENGTH B_U. Times the two joins of Section 6 at d = 3, on dated columns of one epoch
// of 4,096 blocks (all of its level-0 columns, or a shard of them): a holder's pass over its columns with two vectors
// for the shared join, and the validator's additions and running trees for the streaming join. Prints the fastest of
// three passes.
#![allow(dead_code)]
include!("../field.rs");
include!("../tree.rs");
const L: usize = 4096;
#[inline(always)]
fn rd(b: &[u8], bit: usize, w: usize) -> u64 {
    unsafe { (std::ptr::read_unaligned(b.as_ptr().add(bit >> 3) as *const u64) >> (bit & 7)) & ((1u64 << w) - 1) }
}
#[inline(always)]
fn wr(b: &mut [u8], bit: usize, v: u64) {
    unsafe {
        let p = b.as_mut_ptr().add(bit >> 3) as *mut u64;
        std::ptr::write_unaligned(p, std::ptr::read_unaligned(p) | (v << (bit & 7)))
    }
}
// Elias-Fano columns; an occupant is row | fingerprint | height, with the high bits of the row in unary
struct Cols {
    lo: Vec<u8>,
    hi: Vec<u64>,
    off: Vec<usize>,
    wd: usize,
    nb: usize,
}
impl Cols {
    #[inline(always)]
    fn get(&self, y: usize, b: &mut [u64]) -> usize {
        let (o, l) = (self.off[y], self.off[y + 1] - self.off[y]);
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
            b[i] = ((p - base - i) as u64) << self.wd | rd(&self.lo, (o + i) * self.wd, self.wd);
        }
        l
    }
}
// out[y] = sum over the occupants of column y of payload * w[row]; each(y, occupant) is called on the way
fn pass<const M: usize>(c: &Cols, bu: usize, w: &[[u64; M]], out: &mut [[u64; M]], mut each: impl FnMut(usize, u64)) {
    let mut b = vec![0u64; 1 << 13];
    for y in 0..out.len() {
        let l = c.get(y, &mut b);
        let py = 1u64 << (11 + bu) | (y as u64 & 2047) << bu;
        let mut acc = [0u128; M];
        for i in 0..l {
            let q = &w[(b[i + 16] >> (bu + 12)) as usize];
            pf(&q[0]);
            pf(&q[M - 1]);
            let (x, p) = ((b[i] >> (bu + 12)) as usize, py | (b[i] >> 12) & ((1 << bu) - 1));
            for k in 0..M {
                acc[k] += w[x][k] as u128 * p as u128
            }
            each(y, b[i]);
        }
        for k in 0..M {
            out[y][k] = r128(acc[k])
        }
    }
}
// a block's running tree: the chunk being filled, and one node for each level
#[derive(Clone)]
struct Run {
    n: usize,
    chunk: [u8; 200],
    stack: Vec<Node>,
}
impl Run {
    #[inline(always)]
    fn add(&mut self, rec: u128, rb: usize, cb: usize) {
        let o = self.n % 16 * rb;
        self.chunk[o..o + 16].copy_from_slice(&rec.to_le_bytes());
        self.n += 1;
        if self.n % 16 == 0 {
            let mut x = one(0, &self.chunk[..cb]);
            for _ in 0..(self.n / 16).trailing_zeros() {
                let mut s = [0u8; 64];
                s[..32].copy_from_slice(&self.stack.pop().unwrap());
                s[32..].copy_from_slice(&x);
                x = one(1, &s)
            }
            self.stack.push(x);
        }
    }
}
fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    let (lh, l0, lc, len, bu) = (a[0], a[1], a[2], a[3], a[4]);
    let (h, v, mut g) = (1usize << lh, 1usize << lc, R(4));
    let lb = (h / len).ilog2() as usize;
    let (wd, nb, cap) = (lb + bu + 12, h >> lb, v * (len + len / 50));
    let mut c = Cols { lo: huge(cap * wd / 8 + 64), hi: huge((cap + v * nb) / 64 + 2), off: vec![0; v + 1], wd, nb };
    let (mut n, mut col, mut first) = (0, vec![], vec![]);
    for y in 0..v {
        col.clear();
        for _ in 0..len - 30 + (g.n() % 61) as usize {
            col.push(g.n() & ((1u64 << (lh + bu + 12)) - 1))
        }
        col.sort_unstable();
        col.dedup_by_key(|e| *e >> (bu + 12));
        for (i, &e) in col.iter().enumerate() {
            wr(&mut c.lo, (n + i) * wd, e & ((1 << wd) - 1));
            let p = n + y * nb + i + (e >> wd) as usize;
            c.hi[p >> 6] |= 1 << (p & 63)
        }
        n += col.len();
        c.off[y + 1] = n;
        if y == 0 {
            first = col.clone()
        }
    }
    // a uniform share of W, and for the check a second vector that is 5 times the first
    let mut w1 = huge::<[u64; 3]>(h);
    let mut w2 = huge::<[u64; 6]>(h);
    for x in 0..h {
        for k in 0..3 {
            let s = g.n() % P;
            w1[x][k] = s;
            w2[x][k] = s;
            w2[x][k + 3] = mul(s, 5)
        }
    }
    let (mut o1, mut o2) = (huge::<[u64; 3]>(v), huge::<[u64; 6]>(v));
    let rb = (1 + lh + l0 + bu + 7) / 8;
    let cb = if rb == 8 { 128 } else { 192 };
    let mut best = [f64::MAX; 3];
    let mut nodes = 0;
    for _ in 0..3 {
        let t = Instant::now();
        pass(&c, bu, &w2, &mut o2, |_, _| ());
        best[0] = best[0].min(t.elapsed().as_secs_f64());
        let t = Instant::now();
        pass(&c, bu, &w1, &mut o1, |_, _| ());
        best[1] = best[1].min(t.elapsed().as_secs_f64());
        let mut runs = vec![Run { n: 0, chunk: [0; 200], stack: Vec::with_capacity(24) }; L];
        let t = Instant::now();
        pass(&c, bu, &w1, &mut o1, |y, e| {
            runs[e as usize % L].add((y as u128) << (lh + bu) | (e >> 12) as u128, rb, cb)
        });
        best[2] = best[2].min(t.elapsed().as_secs_f64());
        nodes = runs.iter().map(|r| r.stack.len()).max().unwrap();
    }
    let direct = first
        .iter()
        .fold(0, |s, &e| red(s + mul(w1[(e >> (bu + 12)) as usize][0], 1 << (11 + bu) | (e >> 12) & ((1 << bu) - 1))));
    let ok =
        direct == o1[0][0] && (0..v).all(|y| (0..3).all(|k| o2[y][k] == o1[y][k] && o2[y][k + 3] == mul(o1[y][k], 5)));
    let ns = |t: f64| t * 1e9 / n as f64;
    println!(
        "join h=2^{} columns 2^{} occupants {} shared pass {:.1} additions {:.1} additions and trees {:.1} ns/occupant; sums agree {}; most nodes kept for a block {}",
        lh,
        lc,
        n,
        ns(best[0]),
        ns(best[1]),
        ns(best[2]),
        ok,
        nodes
    );
    assert!(ok);
}
