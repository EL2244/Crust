// field GF(2^128), oracle, bit I/O, one-tree GGM, VOLE rows
use std::arch::x86_64::*;
pub type K = u128;
pub type Dg = [u8; 32];
#[derive(Clone, Copy)]
pub struct Acc(__m128i, __m128i, __m128i);
impl Acc {
    #[inline(always)]
    pub fn new() -> Acc {
        unsafe {
            let z = _mm_setzero_si128();
            Acc(z, z, z)
        }
    }
    #[inline(always)]
    pub fn mac(&mut self, a: K, b: K) {
        unsafe {
            let (a, b): (__m128i, __m128i) = (std::mem::transmute(a), std::mem::transmute(b));
            self.0 = _mm_xor_si128(self.0, _mm_clmulepi64_si128(a, b, 0));
            self.2 = _mm_xor_si128(self.2, _mm_clmulepi64_si128(a, b, 0x11));
            self.1 =
                _mm_xor_si128(self.1, _mm_xor_si128(_mm_clmulepi64_si128(a, b, 1), _mm_clmulepi64_si128(a, b, 0x10)));
        }
    }
    #[inline(always)]
    pub fn get(&self) -> K {
        unsafe {
            let r = _mm_set_epi64x(0, 0x87);
            let m = _mm_xor_si128(self.1, _mm_clmulepi64_si128(self.2, r, 1));
            let h = _mm_xor_si128(self.2, _mm_srli_si128(m, 8));
            std::mem::transmute(_mm_xor_si128(
                _mm_xor_si128(self.0, _mm_slli_si128(m, 8)),
                _mm_clmulepi64_si128(h, r, 0),
            ))
        }
    }
}
#[inline(always)]
pub fn mul(a: K, b: K) -> K {
    let mut x = Acc::new();
    x.mac(a, b);
    x.get()
}
pub fn inv(a: K) -> K {
    let (mut r, mut s) = (1, a);
    for _ in 1..128 {
        s = mul(s, s);
        r = mul(r, s)
    }
    r
}
pub fn pack(q: &[K]) -> K {
    let mut r: K = 0;
    for x in q.iter().rev() {
        r = (r << 1) ^ ((r >> 127) * 0x87) ^ x
    }
    r
}
pub fn interp(y: &[K]) -> Vec<K> {
    let n = y.len();
    let mut c = vec![0; n];
    for i in 0..n {
        let mut p = vec![1 as K];
        let mut d = 1;
        for j in 0..n {
            if j != i {
                let mut q = vec![0; p.len() + 1];
                for (t, x) in p.iter().enumerate() {
                    q[t + 1] ^= x;
                    q[t] ^= mul(*x, j as K)
                }
                p = q;
                d = mul(d, (i ^ j) as K)
            }
        }
        let s = mul(y[i], inv(d));
        for t in 0..n {
            c[t] ^= mul(p[t], s)
        }
    }
    c
}
pub fn horner(c: &[K], x: K) -> K {
    let mut r = 0;
    for a in c.iter().rev() {
        r = mul(r, x) ^ a
    }
    r
}
// oracle: first byte is the domain; every domain has a fixed-length or length-determined input
// domains, shared by prototype/ and positional/: 1-20 notes, proofs and proof of work, 30-33 table,
// 39-43 wallet, 50-53 stage streams, 94-99 driver and tests
pub fn xof(t: u8, p: &[&[u8]], o: &mut [u8]) {
    let mut h = blake3::Hasher::new();
    h.update(&[t]);
    for x in p {
        h.update(x);
    }
    h.finalize_xof().fill(o)
}
pub fn hd(t: u8, p: &[&[u8]]) -> Dg {
    let mut o = [0; 32];
    xof(t, p, &mut o);
    o
}
pub fn xk(t: u8, p: &[&[u8]], n: usize) -> Vec<K> {
    let mut o = vec![0; 16 * n];
    xof(t, p, &mut o);
    o.chunks(16).map(|c| K::from_le_bytes(c.try_into().unwrap())).collect()
}
pub fn kb(v: &[K]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}
pub fn msk(n: usize) -> K {
    if n >= 128 { !0 } else { (1 << n) - 1 }
}
#[derive(Default)]
pub struct Wr {
    pub b: Vec<u8>,
    n: usize,
}
impl Wr {
    pub fn put(&mut self, v: K, n: usize) {
        assert!(v & !msk(n) == 0);
        for i in 0..n {
            if self.n % 8 == 0 {
                self.b.push(0)
            }
            self.b[self.n / 8] |= (((v >> i) & 1) as u8) << (self.n % 8);
            self.n += 1
        }
    }
    pub fn dg(&mut self, d: &Dg) {
        for x in d {
            self.put(*x as K, 8)
        }
    }
}
pub struct Rd<'a> {
    pub b: &'a [u8],
    pub n: usize,
}
impl Rd<'_> {
    pub fn get(&mut self, n: usize) -> Option<K> {
        if self.n + n > 8 * self.b.len() {
            return None;
        }
        let mut v = 0;
        for i in 0..n {
            v |= (((self.b[self.n / 8] >> (self.n % 8)) & 1) as K) << i;
            self.n += 1
        }
        Some(v)
    }
    pub fn dg(&mut self) -> Option<Dg> {
        let mut d = [0; 32];
        for x in d.iter_mut() {
            *x = self.get(8)? as u8
        }
        Some(d)
    }
    pub fn end(&mut self) -> bool {
        let r = 8 * self.b.len() - self.n;
        r < 8 && self.get(r) == Some(0)
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Par {
    pub tau: usize,
    pub l: usize,
    pub topen: usize,
    pub w1: u32,
    pub w2: u32,
    pub gam: u32,
    pub kd: usize,
    pub mb: usize,
    pub db: usize,
    pub mt: usize,
    pub dt: usize,
}
#[derive(Clone)]
pub struct Tree {
    pub iv: K,
    pub node: Vec<Option<K>>,
    pub com: Vec<Dg>,
    pub dig: Dg,
}
fn pos(p: &Par, j: usize, k: usize) -> usize {
    k * p.tau + j
}
pub fn dj(p: &Par, d: K, j: usize) -> usize {
    ((d >> (j * p.l)) & msk(p.l)) as usize
}
// nodes revealed for Delta, ascending
pub fn copath(p: &Par, d: K) -> Vec<usize> {
    let n = p.tau << p.l;
    let mut m = vec![];
    for j in 0..p.tau {
        let mut x = n - 1 + pos(p, j, dj(p, d, j));
        while x > 0 {
            m.push(x);
            x = (x - 1) / 2
        }
    }
    m.sort();
    m.dedup();
    let mut r: Vec<usize> =
        m.iter().map(|&x| if x % 2 == 1 { x + 1 } else { x - 1 }).filter(|s| m.binary_search(s).is_err()).collect();
    r.sort();
    r
}
impl Tree {
    pub fn grow(p: &Par, iv: K, known: &[(usize, K)], hid: &[(usize, Dg)]) -> Tree {
        let n = p.tau << p.l;
        let mut node = vec![None; 2 * n - 1];
        for (i, x) in known {
            node[*i] = Some(*x)
        }
        let ib = iv.to_le_bytes();
        for i in 0..n - 1 {
            if let Some(x) = node[i] {
                let c = hd(1, &[&ib, &(i as u32).to_le_bytes(), &x.to_le_bytes()]);
                node[2 * i + 1] = Some(K::from_le_bytes(c[..16].try_into().unwrap()));
                node[2 * i + 2] = Some(K::from_le_bytes(c[16..].try_into().unwrap()))
            }
        }
        let mut com: Vec<Dg> = (0..n)
            .map(|i| node[n - 1 + i].map_or([0; 32], |x| hd(2, &[&ib, &(i as u32).to_le_bytes(), &x.to_le_bytes()])))
            .collect();
        for (i, c) in hid {
            com[*i] = *c
        }
        let dig = hd(3, &[&[p.tau as u8, p.l as u8], &ib, &com.concat()]);
        Tree { iv, node, com, dig }
    }
    pub fn open(&self, p: &Par, d: K, w: &mut Wr) {
        let c = copath(p, d);
        for i in 0..p.topen {
            w.put(if i < c.len() { self.node[c[i]].unwrap() } else { 0 }, 128)
        }
        for j in 0..p.tau {
            w.dg(&self.com[pos(p, j, dj(p, d, j))])
        }
    }
    pub fn read(p: &Par, iv: K, d: K, r: &mut Rd) -> Option<Tree> {
        let c = copath(p, d);
        if c.len() > p.topen {
            return None;
        }
        let mut kn = vec![];
        for i in 0..p.topen {
            let x = r.get(128)?;
            if i < c.len() {
                kn.push((c[i], x))
            } else if x != 0 {
                return None;
            }
        }
        let mut h = vec![];
        for j in 0..p.tau {
            h.push((pos(p, j, dj(p, d, j)), r.dg()?))
        }
        Some(Tree::grow(p, iv, &kn, &h))
    }
    // stream (dom,label), word widths wd. Returns lane sums t[j] and rows[j*l+i] = XOR over k with bit i of (k xor
    // Delta_j); d=0 gives V.
    pub fn vole(&self, p: &Par, dom: u8, label: K, wd: &[usize], d: K) -> (Vec<Vec<K>>, Vec<Vec<K>>) {
        let (nl, w, n) = (1 << p.l, wd.len(), p.tau << p.l);
        let (mut t, mut rows) = (vec![], vec![]);
        let mut buf = vec![0 as K; nl * w];
        let mut inp = [0u8; 52];
        inp[..16].copy_from_slice(&self.iv.to_le_bytes());
        inp[16..32].copy_from_slice(&label.to_le_bytes());
        for j in 0..p.tau {
            let e = dj(p, d, j);
            for k in 0..nl {
                let o = &mut buf[(k ^ e) * w..((k ^ e) + 1) * w];
                match self.node[n - 1 + pos(p, j, k)] {
                    None => o.fill(0),
                    Some(x) => {
                        inp[32..36].copy_from_slice(&(pos(p, j, k) as u32).to_le_bytes());
                        inp[36..].copy_from_slice(&x.to_le_bytes());
                        xof(dom, &[&inp], unsafe { std::slice::from_raw_parts_mut(o.as_mut_ptr() as *mut u8, 16 * w) });
                        unsafe {
                            for e in PERT.iter() {
                                if e.0 == self.iv
                                    && e.1 == dom
                                    && (dom == 7 || e.2 == label)
                                    && e.3 == j
                                    && k == dj(p, e.6, j)
                                {
                                    o[e.4] ^= e.5
                                }
                            }
                        }
                    }
                }
            }
            for i in 0..p.l {
                let mut v = vec![0; w];
                for k in 0..nl >> (i + 1) {
                    for c in 0..w {
                        let b = buf[(2 * k + 1) * w + c];
                        v[c] ^= b;
                        buf[k * w + c] = buf[2 * k * w + c] ^ b
                    }
                }
                rows.push((0..w).map(|c| v[c] & msk(wd[c])).collect())
            }
            t.push((0..w).map(|c| buf[c] & msk(wd[c])).collect())
        }
        (t, rows)
    }
}
// rows -> one K element per bit column (128 per word)
pub fn cols(rows: &[Vec<K>]) -> Vec<K> {
    let w = rows[0].len();
    let mut q = vec![0; 128 * w];
    for (i, r) in rows.iter().enumerate() {
        for c in 0..w {
            let mut x = r[c];
            while x != 0 {
                q[128 * c + x.trailing_zeros() as usize] |= 1 << i;
                x &= x - 1
            }
        }
    }
    q
}
// proof of work for a relay or server: w zero bits on a digest of the whole object, tested before any other work
pub fn stamp_ok(d: &Dg, c: u32, w: u32) -> bool {
    reg(18, d, c, w).is_some()
}
pub fn stamp(d: &Dg, w: u32) -> u32 {
    (0..).find(|&c| stamp_ok(d, c, w)).unwrap()
}
// first challenge: s=H(digest,ctr); one entry (domain 20, input s) gives the zero bits (word 0) and all coins
pub fn reg1(st: &Dg, ctr: u32, w: u32) -> Option<(Dg, K)> {
    let s = hd(13, &[st, &ctr.to_le_bytes()]);
    let mut o = [0u8; 4];
    xof(20, &[&s], &mut o);
    if u32::from_le_bytes(o) & ((1u32 << w) - 1) != 0 { None } else { Some((s, 0)) }
}
// grinding register: (state,ctr) -> (new state, 128 challenge bits) if w zero bits
pub fn reg(t: u8, st: &Dg, ctr: u32, w: u32) -> Option<(Dg, K)> {
    let mut o = [0u8; 64];
    xof(t, &[st, &ctr.to_le_bytes()], &mut o);
    if u32::from_le_bytes(o[48..52].try_into().unwrap()) & ((1u32 << w) - 1) != 0 {
        return None;
    }
    Some((o[..32].try_into().unwrap(), K::from_le_bytes(o[32..48].try_into().unwrap())))
}

// For tests, off by default. PERT perturbs hidden streams and FIX fixes the challenges, both for the
// rank test. SKIP starts the grinding counters elsewhere, for the tests of a reused salt.
pub static mut PERT: Vec<(K, u8, K, usize, usize, K, K)> = vec![];
pub static mut FIX: Option<[K; 2]> = None;
pub static mut SKIP: u32 = 0;
