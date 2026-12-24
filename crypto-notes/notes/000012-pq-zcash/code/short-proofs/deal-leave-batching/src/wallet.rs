//! Dealing (Sections B.2 and B.6) and the true helper of a table (Section B.1).
use crate::class::*;
use crate::large::*;
use crate::prims::*;
use crate::small::*;
use std::arch::x86_64::*;

/// A session key with its signature and the server's verification key.
#[derive(Clone)]
pub struct SignedKey {
    pub pk: Vec<u8>,
    pub sig: Vec<u8>,
    pub vk: Vec<u8>,
}
#[derive(Clone, PartialEq)]
pub struct Deal {
    pub x: Vec<u8>,
    pub cts: Vec<Vec<u8>>,
    pub delta: Vec<u8>,
}
impl Deal {
    /// What an empty slot holds.
    pub fn empty(c: &Class) -> Deal {
        Deal { x: vec![0; c.statement], cts: vec![vec![0; CT]; c.k], delta: vec![0; c.core_len() + c.helper_len()] }
    }
    pub fn fits(&self, c: &Class) -> bool {
        self.x.len() == c.statement
            && self.cts.len() == c.k
            && self.cts.iter().all(|t| t.len() == CT)
            && self.delta.len() == c.core_len() + c.helper_len()
    }
}
pub fn signed_text(c: &Class, pk: &[u8], i: usize) -> Vec<u8> {
    [pk, &[i as u8], &c.description].concat()
}
pub fn session_id(c: &Class, pks: &[&[u8]]) -> Vec<u8> {
    [&c.description[..], &pks.concat()].concat()
}
/// The share of server i: a table and then a helper.
pub fn share(ss: &Key, sid: &[u8], x: &[u8], i: usize) -> blake3::OutputReader {
    Label::new(ss, "share").with(sid).with(x).with(&[i as u8]).expand()
}
pub fn answer_mask(ss: &Key, sid: &[u8], x: &[u8], i: usize, tau: &[u8], out: &mut [u8]) {
    Label::new(ss, "answer").with(sid).with(x).with(&[i as u8]).with(tau).expand().fill(out)
}
/// The values of P (which = 0) or P' (which = 1) on all planes of a table.
pub fn pad_values(c: &Class, table: &[u8], which: usize) -> Vec<F> {
    (0..c.rows())
        .flat_map(|q| {
            unpack(&std::array::from_fn(|k| unsafe {
                bytes_to_bits(ld(table[q * WIRES + REAL + 192 * which + 64 * k..][..64].as_ptr()))
            }))
        })
        .collect()
}

/// The forms at all points of I', two points to a vector: 32 bytes for each.
struct Extension<'a> {
    m: usize,
    table: &'a [u8],
    first: Vec<[[u64; 2]; 8]>,
    coef: Vec<Kv>,
    val: Vec<Kv>,
    pair: (usize, [Vec<Kv>; 2]),
    acc: [Vec<Kv>; 2],
    k: usize,
    rot: [V; 32],
    out: &'a mut [u8],
}
fn selector(s: &Sel) -> (V, u64) {
    let i: [u8; 64] = std::array::from_fn(|j| s[j % 32] % 32 + (j / 32 * 32) as u8);
    (unsafe { ld(i.as_ptr()) }, (0..64).fold(0, |k, j| k | ((s[j % 32] < 32) as u64) << j))
}
impl Extension<'_> {
    /// Values on I' of the 64 wires of words 2g and 2g + 1.
    unsafe fn extend<const ONE: bool>(&mut self, g: usize) {
        let (m, lg) = (self.m, self.m.trailing_zeros() as usize);
        let row = |q: usize| ld(self.table.as_ptr().add(q * WIRES + 64 * g));
        let (a, v) = (self.coef.as_mut_ptr(), self.val.as_mut_ptr());
        for (q, f) in self.first.iter().enumerate() {
            let x = row(q);
            for i in 0..8 {
                let e = |h: usize| _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_set1_epi64(f[i][h] as i64));
                *a.add(8 * q + i) = [e(0), if ONE { Z } else { e(1) }];
            }
        }
        ifft::<ONE>(a, lg, 3);
        let mask: [Kv; 12] = std::array::from_fn(|i| [row(m / 8 + 2 * i), row(m / 8 + 2 * i + 1)]);
        std::ptr::copy_nonoverlapping(a, v, m);
        fft::<ONE>(v, lg, lg, m, 4);
        for b in (0..m).step_by(16) {
            for i in 0..12 {
                *v.add(b + i) = kadd(*v.add(b + i), mask[i]);
            }
        }
        fft::<false>(v, lg, 4, m, 0);
        descend(a, lg, 2 * m, 5);
        let z = tw(tables().om[2]);
        for i in 0..12 {
            *a.add(i) = kmad(*a.add(i), &z, mask[i]);
        }
        fft::<false>(a, 5, 5, 2 * m, 0);
        std::ptr::copy_nonoverlapping(a, v.add(m), 32);
        let [w0, w1] = &mut self.pair.1;
        for (i, (p, q)) in w0.iter_mut().zip(w1).enumerate() {
            let (x, y) = (*v.add(2 * i), *v.add(2 * i + 1));
            for h in 0..2 {
                p[h] = _mm512_shuffle_i64x2(x[h], y[h], 0x44);
                q[h] = _mm512_shuffle_i64x2(x[h], y[h], 0xee);
            }
        }
        self.pair.0 = g;
    }
    fn load(&mut self, j: usize) {
        if self.pair.0 != j / 2 {
            unsafe { if self.m <= 256 { self.extend::<true>(j / 2) } else { self.extend::<false>(j / 2) } }
        }
    }
    /// After each group of 16 gate words, adds Phi_p / Z for its 32 values of p to the output.
    unsafe fn next(&mut self) {
        self.k += 1;
        if self.k % 16 > 0 && self.k < GATE_WORDS {
            return;
        }
        let (n, group, zt, zi) = (self.m + 32, (self.k - 1) / 16, tw(0x100), tw(inv16(tables().om[2])));
        let [lo, hi] = &mut self.acc;
        for (i, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
            *a = kmad(*a, &zt, *b);
            if 2 * i >= self.m {
                *a = kmad([Z; 2], &zi, *a);
            }
            *b = [Z; 2];
        }
        let by: [u8; 64] = std::array::from_fn(|i| (8 * (i % 8) + i / 8) as u8);
        let by = ld(by.as_ptr());
        for (blk, c) in lo.chunks_mut(8).enumerate() {
            for h in 0..2 {
                let t = flip64(std::array::from_fn(|i| c[i][h])).map(|x| _mm512_permutexvar_epi8(by, x));
                for g in 0..4 {
                    let pc: [[__m128i; 4]; 2] = std::mem::transmute([
                        _mm512_unpacklo_epi8(t[g], t[g + 4]),
                        _mm512_unpackhi_epi8(t[g], t[g + 4]),
                    ]);
                    for j in 0..8 {
                        let p = self.out.as_mut_ptr().add((2 * (32 * group + 8 * g + j) + h) * n + 16 * blk)
                            as *mut __m128i;
                        _mm_storeu_si128(p, _mm_xor_si128(_mm_loadu_si128(p), pc[j % 2][j / 2]));
                    }
                }
            }
            c.fill([Z; 2]);
        }
    }
}
/// acc + w (a b + c), with w in GF(2^8)
#[inline(always)]
unsafe fn term(acc: Kv, w: V, l: V, a: Kv, b: Kv, c: Kv) -> Kv {
    let (p0, p1, pm) = (gm(a[0], b[0]), gm(a[1], b[1]), gm(x2(a[0], a[1]), x2(b[0], b[1])));
    [x2(acc[0], gm(w, x3(p0, gm(l, p1), c[0]))), x2(acc[1], gm(w, x3(pm, p0, c[1])))]
}
impl Forms for Extension<'_> {
    type W = Vec<Kv>;
    fn wire(&mut self, j: usize) -> Vec<Kv> {
        self.load(j);
        self.pair.1[j % 2].clone()
    }
    fn konst(&mut self, c: u32) -> Vec<Kv> {
        vec![[unsafe { _mm512_maskz_set1_epi8(c as u64 * 0x100000001, 1) }, Z]; self.m / 2 + 16]
    }
    fn xor(&mut self, a: &mut Vec<Kv>, b: &Vec<Kv>) {
        for (x, y) in a.iter_mut().zip(b) {
            *x = unsafe { kadd(*x, *y) }
        }
    }
    fn sel(&mut self, a: &Vec<Kv>, s: &Sel) -> Vec<Kv> {
        let (i, k) = selector(s);
        a.iter().map(|x| x.map(|x| unsafe { _mm512_maskz_permutexvar_epi8(k, i, x) })).collect()
    }
    fn gate(&mut self, a: &Vec<Kv>, b: &Vec<Kv>, c: &Vec<Kv>) {
        unsafe {
            let (w, l) = (_mm512_set1_epi8(1 << (self.k % 8)), _mm512_set1_epi8(tables().lambda as i8));
            for (i, s) in self.acc[self.k / 8 % 2].iter_mut().enumerate() {
                *s = term(*s, w, l, a[i], b[i], c[i]);
            }
            self.next()
        }
    }
    fn add(&mut self, x: &mut Vec<Kv>, y: &Vec<Kv>, j: usize) {
        self.load(j);
        unsafe {
            let (w, l, ix, k) = (
                _mm512_set1_epi8(1 << (self.k % 8)),
                _mm512_set1_epi8(tables().lambda as i8),
                self.rot[31],
                0xfffffffefffffffe,
            );
            for (((s, x), y), o) in self.acc[self.k / 8 % 2].iter_mut().zip(x).zip(y).zip(&self.pair.1[j % 2]) {
                let u = o.map(|o| _mm512_maskz_permutexvar_epi8(k, ix, o));
                let a = kadd(*x, u);
                *s = term(*s, w, l, a, kadd(*y, u), kadd(*o, u));
                *x = kadd(a, *y);
            }
            self.next()
        }
    }
    fn xor_rot(&mut self, d: &mut Vec<Kv>, a: &Vec<Kv>, n: usize) {
        let i = self.rot[n];
        for (x, y) in d.iter_mut().zip(a) {
            unsafe { *x = kadd(*x, *y).map(|x| _mm512_permutexvar_epi8(i, x)) }
        }
    }
}
/// Adds the true helper of a table to out, which has 1560 rows of m + 32 bytes.
pub fn add_helper(c: &Class, table: &[u8], out: &mut [u8]) {
    let (m, n, om) = (c.m, c.m + 32, &tables().om);
    // the first three inverse layers take the byte of eight lane bits to eight coefficients
    let first = (0..m / 8)
        .map(|q| {
            let cols: [[u16; 8]; 8] = std::array::from_fn(|k| {
                let mut a = [0u16; 8];
                a[k] = 1;
                for l in 0..3 {
                    for i in 0..8 {
                        if i >> l & 1 == 0 {
                            let h = 1 << l;
                            a[i + h] ^= a[i];
                            a[i] ^= mul16(a[i + h], om[(8 * q + i) >> (l + 1) << 1]);
                        }
                    }
                }
                a
            });
            std::array::from_fn(|i| [0, 8].map(|s| matrix(|k| (cols[k][i] >> s) as u8)))
        })
        .collect();
    let z = |n| vec![[Z; 2]; n];
    let (q, star) = out.split_at_mut(1536 * n);
    lane(&mut Extension {
        m,
        table,
        first,
        coef: z(m),
        val: z(n),
        pair: (!0, [z(n / 2), z(n / 2)]),
        acc: [z(n / 2), z(n / 2)],
        k: 0,
        rot: std::array::from_fn(|n| selector(&rot(n)).0),
        out: q,
    });
    let [p, p2] = [0, 1].map(|w| {
        let mut a = plane_poly(&pad_values(c, table, w), 4 * m);
        fft_f(&mut a, 0);
        a
    });
    for d in 0..n {
        let e = p[m + d] + p2[m + d].mulk(omega(((m + d) >> 4) as u64));
        for (t, b) in bytes(&[e]).iter().enumerate() {
            star[t * n + d] ^= b;
        }
    }
}
/// The map from the first 1536 rows of a helper to the sum of eq(tau, p) Q_p
pub fn compressor(tau: &[F]) -> BitMap {
    BitMap::new(&psi(tau)[..768 * 16])
}
/// out[i] = E(helper[i]), as 24 rows of n = m + 32 bytes
pub fn compress(map: &BitMap, n: usize, helper: [&[u8]; 2], out: [&mut [u8]; 2]) {
    let at = |i: usize| (i / (n / 32), i % (n / 32) * 32);
    for i in (0..n / 16).step_by(2) {
        let (a, b) = (at(i), at(i + 1));
        unsafe {
            let s = map.bytes(helper[a.0].as_ptr().add(a.1), helper[b.0].as_ptr().add(b.1), n);
            for t in 0..24 {
                let h: [[u8; 32]; 2] = std::mem::transmute(s[t]);
                for (h, (s, o)) in h.iter().zip([a, b]) {
                    out[s][t * n + o..][..32].copy_from_slice(h);
                }
            }
        }
    }
    for i in 0..2 {
        xor_into(out[i], &helper[i][1536 * n..]);
    }
}

pub struct Wallet {
    dk: Key,
}
/// A deal with the secrets behind it.
pub struct Dealt {
    pub deal: Deal,
    pub table: Vec<u8>,
    pub shared: Vec<Key>,
    pub sid: Vec<u8>,
}
impl Wallet {
    pub fn new(dk: Key) -> Wallet {
        Wallet { dk }
    }
    fn admits(c: &Class, keys: &[SignedKey], x: &[u8], w: &[Lane]) -> bool {
        keys.len() == c.k
            && (0..c.k).all(|i| {
                keys[..i].iter().all(|o| o.vk != keys[i].vk)
                    && verify_signature(&keys[i].vk, &signed_text(c, &keys[i].pk, i), &keys[i].sig)
            })
            && c.valid(x, w)
    }
    pub fn deal(&self, c: &Class, keys: &[SignedKey], x: &[u8], w: &[Lane]) -> Option<Deal> {
        Wallet::admits(c, keys, x, w).then(|| self.deal_unchecked(c, keys, x, w))?.map(|mut d| {
            erase(&mut d.table);
            d.deal
        })
    }
    /// Steps 1 to 3 without the checks of the signatures and the witness.
    pub fn deal_unchecked(&self, c: &Class, keys: &[SignedKey], x: &[u8], w: &[Lane]) -> Option<Dealt> {
        let sid = session_id(c, &keys.iter().map(|k| &k.pk[..]).collect::<Vec<_>>());
        let coins = Label::new(&self.dk, "encapsulate").with(&sid).with(x).with(bytes(w));
        let (tl, cl) = (c.table_len(), c.core_len());
        let (mut table, mut delta, mut buf) = (vec![0; tl], vec![0; cl + c.helper_len()], [0u8; WIRES]);
        let (mut cts, mut shared) = (vec![], vec![]);
        for (i, k) in keys.iter().enumerate() {
            let mut s = [0; 32];
            coins.clone().with(&[i as u8]).expand().fill(&mut s);
            let (ct, ss) = encapsulate(&k.pk, &s)?;
            let mut r = share(&ss, &sid, x, i);
            for o in table.chunks_mut(WIRES).chain(delta[cl..].chunks_mut(WIRES)) {
                if i == 0 {
                    r.fill(o)
                } else {
                    let b = &mut buf[..o.len()];
                    r.fill(b);
                    xor_into(o, b)
                }
            }
            cts.push(ct);
            shared.push(ss);
        }
        for q in 0..c.m / 8 {
            for g in 0..REAL / 64 {
                unsafe {
                    let a: [u64; 8] = std::array::from_fn(|l| port(&w[8 * q + l], g));
                    let (a, p) = (bits_to_bytes(std::mem::transmute(a)), table.as_mut_ptr().add(q * WIRES + 64 * g));
                    st(delta.as_mut_ptr().add(q * REAL + 64 * g), x2(a, ld(p)));
                    st(p, a);
                }
            }
        }
        if !c.one_trip {
            add_helper(c, &table, &mut delta[cl..]);
        }
        Some(Dealt { deal: Deal { x: x.to_vec(), cts, delta }, table, shared, sid })
    }
    /// The answer of one-trip mode. The wallet remembers nothing, so it repeats its checks and its deal.
    pub fn answer(&self, c: &Class, keys: &[SignedKey], x: &[u8], w: &[Lane], tau: &[F]) -> Option<Vec<u8>> {
        if !c.one_trip || tau.len() != 10 || !Wallet::admits(c, keys, x, w) {
            return None;
        }
        let mut d = self.deal_unchecked(c, keys, x, w)?;
        let n = c.m + 32;
        let mut h = vec![0; 1560 * n];
        add_helper(c, &d.table, &mut h);
        let (mut e, mut r) = (vec![0; 24 * n], vec![0; 24 * n]);
        compress(&compressor(tau), n, [&h, &h], [&mut e, &mut r]);
        for (i, ss) in d.shared.iter().enumerate() {
            answer_mask(ss, &d.sid, x, i, bytes(tau), &mut r);
            xor_into(&mut e, &r);
        }
        erase(&mut d.table);
        erase(&mut h);
        Some(e)
    }
}
