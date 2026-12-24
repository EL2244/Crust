//! Steps 4 and 5 on the prover's side: the sums of Lemma 13, the polynomial H, and the table f_0.
use crate::{bases::*, bitmap::*, block::*, buf::Buf, commit::*, f8::*, shape::*, weights::*, *};
use crate::{down16, layer, up16};
use std::arch::x86_64::*;
#[inline(always)] fn af(x: V, m: u64) -> V { unsafe { _mm512_gf2p8affine_epi64_epi8(x, bc(m), 0) } }
#[inline(always)] fn pb(i: V, x: V) -> V { unsafe { _mm512_permutexvar_epi8(i, x) } }
/// strides of a word in the extended arrays (two coefficients for each of 128 residues) and in the sliced state
const XS: usize = 258; const BS: usize = 129;
struct Consts { /** packing with the first inverse layer: constant coefficient by place, and the linear one */ pack: [u64; 129],
    /** Lemma 1(c): six pair sums from a half byte, and four coordinates from six products */ pairs: [u64; 2], coords: [u64; 2], kernel: [u64; 4],
    rot: [V; 4], up: V, sel: [V; 6], tr: V }
fn consts() -> Consts { let v = V_AES; let mut basis: Vec<u8> = vec![]; let sp = |b: &[u8], x: usize| b.iter().enumerate().fold(0, |s, (i, e)| if x >> i & 1 == 1 { s ^ e } else { s });
    let pr: Vec<(usize, usize)> = (0..4).flat_map(|i| (i + 1..4).map(move |j| (i, j))).collect();
    for &(i, j) in &pr { let p = gmul(v[i], v[j]); if (0..1 << basis.len()).all(|x| sp(&basis, x) != p) { basis.push(p); } } assert_eq!(basis.len(), 4);
    let at = |f: &dyn Fn(usize) -> usize| bytes(|i| i & 32 | f(i & 31 ^ 7) ^ 7);
    Consts { pack: std::array::from_fn(|e| mat(std::array::from_fn(|k| if e == 128 { v[k & 3] } else { gmul(v[k & 3], omega_h(2 * e) as u8 ^ (k < 4) as u8) }))),
        pairs: [0, 1].map(|u| mat(std::array::from_fn(|k| pr.iter().enumerate().fold(0, |s, (m, p)| s | ((k / 4 == u && (p.0 == k % 4 || p.1 == k % 4)) as u8) << m)))),
        coords: [0, 1].map(|u| mat(std::array::from_fn(|m| pr.get(m).map_or(0, |p| ((0..16).find(|&x| sp(&basis, x) == gmul(v[p.0], v[p.1])).unwrap() << (4 * u)) as u8)))),
        kernel: std::array::from_fn(|i| span(&bases().beta, basis[i] as usize)),
        rot: ROT.map(|r| at(&|b| (b + r) & 31)), up: at(&|b| (b + 31) & 31), sel: std::array::from_fn(|i| at(&|_| SEL_BIT + i)), tr: bytes(|i| 8 * (i % 8) + i / 8) } }
const fn byte_mask(x: u32) -> u64 { let (mut m, mut i) = (0, 0); while i < 64 { m |= ((x >> ((i & 31) ^ 7) & 1) as u64) << i; i += 1; } m }
#[inline(always)] fn keep(m: u64, x: V) -> V { unsafe { _mm512_maskz_mov_epi8(m, x) } }

/// Packing and the inverse layers 0 to 3 on 16 values of d.
#[inline(always)] unsafe fn ext1(k: &Consts, src: *const V, g: usize, x: *mut V) { let t = g_twiddles().as_ptr();
    let mut r: [V; 16] = std::array::from_fn(|i| af(*src.add(8 * g + i / 2), k.pack[if i % 2 == 0 { 8 * g + i / 2 } else { 128 }]));
    let mut f = |l: usize, h: usize, p: usize, s: usize| if s > 0 { r[h] = x2(r[h], r[l]); r[l] = x2(r[l], gm(r[h], bc(*t.add((16 * g + p) >> s)))); };
    up16!(f); for i in 0..16 { *x.add(16 * g + i) = r[i]; } }
/// The inverse layers 4 to 7, and the same layers forward on the points from 256 on.
#[inline(never)] unsafe fn ext2(x: *mut V, n: usize) { let t = g_twiddles(); for w in 0..n { for o in 0..16 { let x = x.add(XS * w + o); let mut r: [V; 16] = std::array::from_fn(|i| *x.add(16 * i));
    let mut f = |l: usize, h: usize, p: usize, s: usize| { r[h] = x2(r[h], r[l]); if p > 0 { r[l] = x2(r[l], gm(r[h], bc(t[p >> s]))); } }; up16!(f);
    let mut f = |l: usize, h: usize, p: usize, s: usize| { r[l] = x2(r[l], gm(r[h], bc(t[(16 + p) >> s]))); r[h] = x2(r[h], r[l]); }; down16!(f);
    for i in 0..16 { *x.add(16 * i) = r[i]; } } } }
/// The forward layers 3 to 1, which leave eight residues modulo quadratics.
#[inline(never)] unsafe fn ext3(x: *const V, n: usize, g: usize, o: *mut V, os: usize) { let t = g_twiddles().as_ptr(); for w in 0..n { let mut r: [V; 16] = std::array::from_fn(|i| *x.add(XS * w + 16 * g + i));
    let mut f = |l: usize, h: usize, p: usize, s: usize| if s > 0 { r[l] = x2(r[l], gm(r[h], bc(*t.add((256 + 16 * g + p) >> s)))); r[h] = x2(r[h], r[l]); };
    down16!(f); for i in 0..16 { *o.add(os * w + i) = r[i]; } } }
/// Lemma 3: adds the eight keyed sums of the eight bit planes of p (six additions by four columns) to acc.
#[inline(never)] unsafe fn weigh(p: *const V, acc: *mut V, key: &[V; 16], tr: V) { let mut r = [[zero(); 4]; 8]; let poly = bc(0x1b);
    for q in 0..4 { let w: [V; 6] = std::array::from_fn(|j| { let a = (p.add(4 * j + 2 * (q & 1)) as *const __m256i).add(q >> 1);
            pb(tr, bit_transpose(_mm512_inserti64x4(_mm512_castsi256_si512(*a), *a.add(2), 1))) });
        let mut x = w[0]; for j in 1..6 { x = _mm512_ternarylogic_epi64(x2(_mm512_add_epi64(x, x), w[j]), _mm512_srai_epi64(x, 63), poly, 0x78); }
        for j in 0..6 { r[j][q] = w[j]; } r[6][q] = x2(x3(x3(w[0], w[1], w[2]), w[3], w[4]), w[5]); r[7][q] = x; }
    for b in 0..8 { let (k, l, r, a) = (key[2 * b], key[2 * b + 1], &r[b], acc.add(2 * b));
        *a = x3(x3(*a, cl::<0>(r[0], k), cl::<16>(r[1], k)), cl::<0>(r[2], l), cl::<16>(r[3], l));
        *a.add(1) = x3(x3(*a.add(1), cl::<1>(r[0], k), cl::<17>(r[1], k)), cl::<1>(r[2], l), cl::<17>(r[3], l)); } }
pub fn eq_k(r: &[u64]) -> Vec<u64> { r.iter().fold(vec![1], |t, x| { let u: Vec<u64> = t.iter().map(|e| kmul(*e, *x)).collect(); [t.iter().zip(&u).map(|(a, b)| a ^ b).collect(), u].concat() }) }

pub struct Embed { k: Consts, acc: Buf<V>, state: Buf<V>, flat: Buf<V>, new: Buf<V> }
impl Embed {
    pub fn new() -> Embed { Embed { k: consts(), acc: Buf::new(384 * 16), state: Buf::new(32 * XS), flat: Buf::new(16 * BS), new: Buf::new(24 * XS) } }
    /// The 3,072 sums of Lemma 13: eight for each pair of points of G, then eight for each coefficient of each residue.
    pub fn sums(&mut self, sh: &Shape, sliced: &[V], wt: &Weights) -> Vec<F> { unsafe { let k = &self.k; self.acc.fill(zero());
        let (acc, st, fl, nw) = (self.acc.as_mut_ptr(), self.state.as_mut_ptr(), self.flat.as_mut_ptr(), self.new.as_mut_ptr());
        let (low, tile): (Vec<_>, Vec<_>) = wt.rho.iter().map(|r| (eq_k(&r[..7]), eq_k(&r[7..7 + sh.tau()]))).unzip();
        let (mut p, mut t) = ([zero(); 48], [zero(); 24 * 17]); let tw = g_twiddles(); let (lf, nz) = (byte_mask(255), byte_mask(!1)); let iv = [0, 1, 2, 3].map(|i| byte_mask(IV[i]));
        let pd = |a: V, b: V| x2(af(_mm512_and_si512(af(a, k.pairs[0]), af(b, k.pairs[0])), k.coords[0]), af(_mm512_and_si512(af(a, k.pairs[1]), af(b, k.pairs[1])), k.coords[1]));
        let up = |x: V| _mm512_maskz_permutexvar_epi8(nz, k.up, x);
        for (pair, src) in sliced.chunks(PAIR).enumerate() { let src = src.as_ptr();
            let keys = |g: usize| -> [V; 16] { std::array::from_fn(|i| { let f = |h: usize| kmul(tile[i / 2][pair / 2], low[i / 2][h + 2 * (i % 2) + 4 * (pair % 2) + 8 * g]) as i64; _mm512_set4_epi64(f(1), f(0), f(1), f(0)) }) };
            // state words 0 to 15 and message words 16 to 31; cur goes to the scratch array
            let key = keys(14); let input = |i: usize| [4 * S_CV, 4 * S_CV + 4, 4 * S_MSG, 4 * S_MSG + 4, 4 * S_MSG + 8, 4 * S_MSG + 12][i];
            for g in 0..16 { for c in 0..4 { for i in 0..6 { ext1(k, src.add(WORD * (input(i) + c)), g, st.add(XS * ([0, 4, 16, 20, 24, 28][i] + c))); }
                    ext1(k, src.add(WORD * (4 * S_CTR + c)), g, st.add(XS * (12 + c))); for i in 0..2 { ext1(k, src.add(WORD * (4 * S_CUR + 4 * i + c)), g, nw.add(XS * (4 * i + c))); } }
                for j in 8 * g..8 * g + 8 { let at = |q: usize| *src.add(WORD * q + j); let q = at(4 * S_CTR + 3);
                    for i in 0..6 { for c in 0..4 { p[4 * i + c] = pd(pb(k.sel[i], q), x2(at(input(i) + c), at(4 * S_CUR + 4 * (i & 1) + c))); } } weigh(p.as_ptr(), acc.add(16 * j), &key, k.tr);
                    for i in 0..8 { *fl.add(BS * i + j) = at(4 * S_CV + i); }
                    for c in 0..4 { *fl.add(BS * (8 + c) + j) = keep(iv[c], bc(!0)); *fl.add(BS * (12 + c) + j) = if c < 2 { at(4 * S_CTR + c) } else { keep(lf, at(4 * S_CTR + c)) }; } } }
            ext2(st, 8); ext2(st.add(12 * XS), 20); ext2(nw, 8);
            macro_rules! product { ($i:expr, $a:expr, $b:expr, $c:expr, $cc:expr) => {{ let (a, b, c) = ($a, $b, $c); let z = gm(a[0], b[0]);
                p[$i] = x3(z, gm(gm(a[1], b[1]), $cc), c[0]); p[24 + $i] = x3(z, gm(x2(a[0], a[1]), x2(b[0], b[1])), c[1]); }} }
            for g in 0..16 { ext3(st, 8, g, st.add(16 * g), XS); ext3(st.add(12 * XS), 20, g, st.add(12 * XS + 16 * g), XS); ext3(nw, 8, g, t.as_mut_ptr(), 17);
                for e in (0..16).step_by(2) { let (x, cc) = (st.add(16 * g + e), bc(tw[128 + 8 * g + e / 2])); let q = [*x.add(15 * XS), *x.add(15 * XS + 1)];
                    for i in 0..6 { for c in 0..4 { let (y, u) = (x.add(XS * ([0, 4, 16, 20, 24, 28][i] + c)), 17 * (4 * (i & 1) + c) + e);
                        product!(4 * i + c, [pb(k.sel[i], q[0]), pb(k.sel[i], q[1])], [x2(*y, t[u]), x2(*y.add(1), t[u + 1])], [zero(); 2], cc); } }
                    weigh(p.as_ptr(), acc.add(16 * (128 + 16 * g + e)), &key, k.tr); weigh(p.as_ptr().add(24), acc.add(16 * (129 + 16 * g + e)), &key, k.tr);
                    for c in 0..4 { *x.add(XS * (8 + c)) = keep(iv[c], bc(0x0101010101010101)); *x.add(XS * (8 + c) + 1) = zero(); }
                    for c in 14..16 { for u in 0..2 { let y = x.add(XS * c + u); *y = keep(lf, *y); } } } }
            for h in 0..14 { let key = keys(h); let s = src.add(WORD * 24 * h); let w: [_; 4] = std::array::from_fn(|c| wires(h, c));
                for g in 0..16 { for q in 0..24 { ext1(k, s.add(WORD * q), g, nw.add(XS * q)); }
                    for j in 8 * g..8 * g + 8 { for c in 0..4 { let (r, m) = (w[c].0.map(|i| fl.add(BS * i + j)), w[c].1.map(|i| *src.add(WORD * (4 * S_MSG + i) + j))); let [mut a, mut b, mut cc, mut d] = r.map(|x| *x);
                        macro_rules! add { ($i:expr, $x:ident, $y:expr) => {{ let o = up(*s.add(WORD * (4 * $i + c) + j)); let u = x2($x, o); p[4 * $i + c] = pd(u, x2($y, o)); $x = x2(u, $y); }} }
                        add!(0, a, b); add!(1, a, m[0]); d = pb(k.rot[0], x2(d, a)); add!(2, cc, d); b = pb(k.rot[1], x2(b, cc));
                        add!(3, a, b); add!(4, a, m[1]); d = pb(k.rot[2], x2(d, a)); add!(5, cc, d); b = pb(k.rot[3], x2(b, cc));
                        (*r[0], *r[1], *r[2], *r[3]) = (a, b, cc, d); } weigh(p.as_ptr(), acc.add(16 * j), &key, k.tr); } }
                ext2(nw, 24); let mut next = s.add(WORD * 24);
                for g in 0..16 { ext3(nw, 24, g, t.as_mut_ptr(), 17);
                    for e in (0..16).step_by(2) { let cq = bc(tw[128 + 8 * g + e / 2]);
                        for c in 0..4 { let two = |i: usize| { let x = st.add(XS * i + 16 * g + e); [*x, *x.add(1)] }; let [mut a, mut b, mut cc, mut d] = w[c].0.map(two); let m = w[c].1.map(|i| two(16 + i));
                            let xx = |a: [V; 2], b: [V; 2]| [x2(a[0], b[0]), x2(a[1], b[1])]; let rot = |i: usize, a: [V; 2], b: [V; 2]| xx(a, b).map(|x| pb(k.rot[i], x));
                            macro_rules! add { ($i:expr, $x:ident, $y:expr) => {{ let u = 17 * (4 * $i + c) + e; let o = [t[u], t[u + 1]]; let s = o.map(up); let u = xx($x, s); product!(4 * $i + c, u, xx($y, s), xx(o, s), cq); $x = xx(u, $y); }} }
                            for _ in 0..6 { _mm_prefetch(next as _, _MM_HINT_T1); next = next.wrapping_add(1); }
                            add!(0, a, b); add!(1, a, m[0]); d = rot(0, d, a); add!(2, cc, d); b = rot(1, b, cc); add!(3, a, b); add!(4, a, m[1]); d = rot(2, d, a); add!(5, cc, d); b = rot(3, b, cc);
                            for (i, v) in w[c].0.iter().zip([a, b, cc, d]) { let x = st.add(XS * i + 16 * g + e); (*x, *x.add(1)) = (v[0], v[1]); } }
                        weigh(p.as_ptr(), acc.add(16 * (128 + 16 * g + e)), &key, k.tr); weigh(p.as_ptr().add(24), acc.add(16 * (129 + 16 * g + e)), &key, k.tr); } } } }
        // group 15 is linear, so its polynomials vanish on a valid trace
        let mu = wt.mu(0); self.acc.chunks(16).flat_map(|a| { let s: [[u64; 8]; 8] = std::array::from_fn(|b| std::mem::transmute(red(a[2 * b], a[2 * b + 1]))); let mu = &mu;
            (0..8).map(move |i| (0..8).fold(F::ZERO, |x, b| x + mu[b].mulk(s[b][i]))) }).collect() } }
    /// The values of H_j at the first 1,024 points, for j < 8. `wired` holds the sums of wired words by place (i, d).
    pub fn conjugates(&self, mut sums: Vec<F>, mut wired: Vec<F>, wt: &Weights) -> Vec<Vec<F>> { let b = bases();
        let extend = |mut a: Vec<F>| { let n = a.len(); let mut c = a.clone(); ifft(&mut c, 0); for x0 in (n..1024).step_by(n) { let mut d = c.clone(); fft(&mut d, x0); a.extend(d); } a };
        (0..8).map(|j| { let lin = |s: &[F], k: &[u64]| s.iter().zip(k).fold(F::ZERO, |x, (s, k)| x + s.mulk(*k));
            let mut q: Vec<F> = sums[..1024].chunks(4).map(|s| lin(s, &self.k.kernel)).collect();
            for (e, s) in sums[1024..].chunks(16).enumerate() { let a1 = lin(&s[8..], &b.beta); let a = lin(&s[..8], &b.beta) + a1.mulk(omega(256 + 2 * e as u64)); q.extend([a, a + a1]); }
            let u = wired.chunks(4).map(|s| lin(s, &b.v)).collect(); let [p, p2] = wt.pi(j).map(|(c, p)| extend(eq_table(&p, c)));
            for x in sums.iter_mut().chain(&mut wired) { *x = x.sq(); }
            let (q, u) = (extend(q), extend(u)); (0..1024).map(|i| p[i] * q[i] + p2[i] * u[i]).collect() }).collect() }
}
/// Transposes eight vectors of eight words.
#[inline(always)] pub unsafe fn transpose8(a: [V; 8]) -> [V; 8] {
    let b: [V; 8] = std::array::from_fn(|i| if i % 2 == 0 { _mm512_unpacklo_epi64(a[i], a[i + 1]) } else { _mm512_unpackhi_epi64(a[i - 1], a[i]) });
    let c: [V; 8] = std::array::from_fn(|i| if i & 2 == 0 { _mm512_shuffle_i64x2(b[i], b[i + 2], 0x88) } else { _mm512_shuffle_i64x2(b[i - 2], b[i], 0xdd) });
    std::array::from_fn(|i| if i & 4 == 0 { _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88) } else { _mm512_shuffle_i64x2(c[i - 4], c[i], 0xdd) }) }
/// F8 in f_0 for one value of e; the table is indexed by (tile, e_in, bit).
pub const ROW: usize = BITS / 8;
/// f_0(e, y) = U_{e,y}(z), in one pass over the trace.
pub fn fold_trace(sliced: &[V], lz: &[F], f0: &mut [F8]) { unsafe { let co: Vec<F> = lz.iter().flat_map(|l| bases().v.map(|v| l.mulk(v))).collect(); let ms = matrices(&co);
    let tr = bytes(|i| 8 * (i % 8) + 7 - i / 8);
    for (x, (pair, q)) in sliced.chunks(WORD).zip((0..).flat_map(|p| (0..NW).map(move |q| (p, q)))) { let mut a = [zero(); 24];
        for (x, m) in x.chunks(2).zip(ms.chunks(2)) { _mm_prefetch(x.as_ptr().wrapping_add(WORD) as _, _MM_HINT_T0); _mm_prefetch(x.as_ptr().wrapping_add(WORD + 1) as _, _MM_HINT_T0);
            macro_rules! go { ($($j:literal),*) => { $( a[$j] = x3(a[$j], af(x[0], m[0][$j]), af(x[1], m[1][$j])); )* } }
            go!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23); }
        for l in 0..3 { for (i, v) in transpose8(a[8 * l..8 * l + 8].try_into().unwrap()).into_iter().enumerate() { f0[ROW * (2 * pair + i / 4) + 4 * q + i % 4].0[l] = pb(tr, v); } } } } }
