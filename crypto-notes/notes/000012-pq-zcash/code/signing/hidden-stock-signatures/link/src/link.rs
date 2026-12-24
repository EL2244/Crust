//! The linear wrap link with Horner keys over GF(2^192), and side B with either adapter.
use crate::ligero::*;
use prover::{circuit::*, field::*, hash::*};
/// Rows for each key; equations A w = t in side A's own statement.
pub const F_BITS: usize = 192;
pub const NEQ: usize = 8;
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Adapter {
    Hash,
    List,
}
/// n linked bits, stacked keys, M = 2^lm, at most d skipped rows. id names the field, code, repetitions, link shape,
/// adapter and both programs.
#[derive(Clone, Copy)]
pub struct Par {
    pub n: usize,
    pub keys: usize,
    pub lm: u32,
    pub d: usize,
    pub ad: Adapter,
    pub id: Dg,
}
impl Par {
    pub fn new(n: usize, keys: usize, lm: u32, d: usize, ad: Adapter, prog: &[u64]) -> Par {
        assert!(n % K == 0);
        let dims =
            [Q as usize, K, KP, N, T, SP, SL, F_BITS, NEQ, n, keys, lm as usize, d, ad as usize].map(|x| x as u64);
        Par { n, keys, lm, d, ad, id: hs(13, &[&dims[..], prog].concat()) }
    }
    pub fn m(&self) -> usize {
        F_BITS * self.keys
    }
    /// Rows of side A's table: bits, then pads.
    pub fn rows(&self) -> (usize, usize) {
        (self.n / K, self.n / K + self.m().div_ceil(K))
    }
    /// The tag and side B's commitment.
    pub fn bytes(&self) -> usize {
        self.m() * self.lm as usize / 8 + if self.ad == Adapter::Hash { 32 } else { self.n / 8 }
    }
}
pub fn bits(w: &[u64]) -> Vec<u64> {
    w.iter().flat_map(|x| (0..64).map(move |i| x >> i & 1)).collect()
}
pub fn flat(v: &[F]) -> Vec<u64> {
    v.iter().flat_map(|f| f.0).collect()
}
/// The prover's randomness (Proposition 2): a hash of the host key, parameters and programs, statement, both witnesses
/// and the number of restarts.
pub fn randomness(host: &Dg, pr: Par, stmt: &[u64], wa: &[u64], wb: &[u64], restarts: u64) -> Dg {
    let p: Vec<u64> = wa.chunks(2).map(|c| c[0] | c[1] << 32).collect();
    hs(14, &[*host, pr.id, hs(15, stmt), hs(16, &p), hs(17, wb), [restarts, 0, 0, 0]].concat())
}
/// Columns of the bit matrix of w -> sum a^(i+1) W_i.
pub fn cols(a: F, n: usize) -> Vec<F> {
    let (mut o, mut p) = (Vec::with_capacity(n), a);
    for j in 0..n {
        let mut e = [0; 3];
        e[j % F_BITS / 64] = 1 << (j % 64);
        o.push(p * F(e));
        if j % F_BITS == F_BITS - 1 {
            p = p * a
        }
    }
    o
}
pub fn key(ca: &Dg, cb: &[u64], pr: Par) -> Vec<F> {
    (0..pr.keys)
        .map(|j| {
            let d = hs(9, &[&ca[..], cb, &pr.id, &[j as u64]].concat());
            F([d[0], d[1], d[2]])
        })
        .collect()
}
/// zeta = (y + R w) mod M, computed from residues mod q so that cheating pads and values can be tried.
pub fn tag(k: &[F], w: &[u64], y: &[u64], pr: Par) -> Vec<u64> {
    let mut s = y.to_vec();
    for (&a, s) in k.iter().zip(s.chunks_mut(F_BITS)) {
        for (c, &b) in cols(a, pr.n).iter().zip(w).filter(|x| *x.1 > 0) {
            for (s, x) in s.chunks_exact_mut(64).zip(c.0) {
                for r in 0..64 {
                    s[r] += (x >> r & 1) * b
                }
            }
        }
    }
    s.iter().map(|x| x % Q & ((1 << pr.lm) - 1)).collect()
}
pub fn parities(z: &[u64]) -> Vec<F> {
    z.chunks(F_BITS)
        .map(|z| {
            let mut t = [0; 3];
            for r in 0..F_BITS {
                t[r / 64] |= (z[r] & 1) << (r % 64)
            }
            F(t)
        })
        .collect()
}
/// The public test: entries below M, and at most d below the threshold S = n.
pub fn test(z: &[u64], pr: Par) -> bool {
    z.len() == pr.m() && z.iter().all(|&x| x >> pr.lm == 0) && z.iter().filter(|&&x| x < pr.n as u64).count() <= pr.d
}
/// Adds the link's checked rows, combined by SL random vectors, to side A's weights and targets.
pub fn link_weights(s: &Dg, k: &[F], z: &[u64], pr: Par, wv: &mut [Vec<u64>], b: &mut [u64]) {
    let u = fq(s, 4, SL * pr.m());
    for (j, &a) in k.iter().enumerate() {
        let mut tb = vec![[0u32; 8]; 24 * 256]; // sums of the weights of eight rows at a time
        for r in 0..F_BITS {
            let g = F_BITS * j + r;
            if z[g] >= pr.n as u64 {
                for i in 0..SL {
                    let x = u[i * pr.m() + g];
                    tb[r / 8 * 256 + (1 << (r % 8))][i] = x as u32;
                    wv[i][pr.n + g] = x;
                    b[i] = (b[i] + x * z[g]) % Q
                }
            }
        }
        for g in 0..24 {
            for v in 1..256usize {
                let l = v & v.wrapping_neg();
                if l != v {
                    let (x, y) = (tb[g * 256 + l], tb[g * 256 + (v ^ l)]);
                    tb[g * 256 + v] = std::array::from_fn(|i| x[i] + y[i])
                }
            }
        }
        for (c, col) in cols(a, pr.n).iter().enumerate() {
            let t: [u32; 8] = unsafe {
                use std::arch::x86_64::*;
                let mut v = _mm256_setzero_si256();
                for g in 0..24 {
                    v = _mm256_add_epi32(
                        v,
                        _mm256_loadu_si256(
                            tb.as_ptr().add(256 * g + (col.0[g / 8] >> (8 * (g % 8)) & 255) as usize).cast(),
                        ),
                    )
                }
                std::mem::transmute(v)
            };
            for i in 0..SL {
                wv[i][c] = (wv[i][c] + t[i] as u64) % Q
            }
        }
    }
}
/// Weights and targets of side A's own statement, A w = t mod q.
pub fn own_weights(s: &Dg, am: &[u64], t: &[u64], n: usize, rows: usize) -> (Vec<Vec<u64>>, Vec<u64>) {
    let u = fq(s, 3, SL * NEQ);
    (
        (0..SL)
            .map(|i| {
                (0..rows * K)
                    .map(|j| if j < n { (0..NEQ).map(|e| u[i * NEQ + e] * am[e * n + j]).sum::<u64>() % Q } else { 0 })
                    .collect()
            })
            .collect(),
        (0..SL).map(|i| (0..NEQ).map(|e| u[i * NEQ + e] * t[e]).sum::<u64>() % Q).collect(),
    )
}
/// Side A's table: the bits, then the pads.
pub fn table(w: &[u64], y: &[u64]) -> Vec<Vec<u64>> {
    let mut v = [w, y].concat();
    v.resize(v.len().div_ceil(K) * K, 0);
    v.chunks(K).map(|c| c.to_vec()).collect()
}
fn chain(c: &mut Cx, dom: u64, m: &[Kv]) -> Dv {
    let mut d = c.cd(&[m.len() as u64, 0, 0, 0]);
    for (i, ch) in m.chunks(8).enumerate() {
        d = c.hw(tweak(T_APP + 1, dom, 0, i as u64), &[&d[..], ch].concat())
    }
    d
}
/// G_1 (dom 3) and G_2 (dom 4) of the list adapter: four words for each call, keyed by the seed.
fn expand(c: &mut Cx, dom: u64, seed: &[Kv], words: usize) -> Vec<Kv> {
    (0..words.div_ceil(4)).flat_map(|i| c.hw(tweak(T_APP + 1, dom, 0, i as u64), seed)).take(words).collect()
}
/// What side B holds besides the value: parities and a 64-byte salt, or a 32-byte seed in the first four words of
/// secret.
#[derive(Clone)]
pub struct Opening {
    pub p: Vec<F>,
    pub secret: [u64; 8],
}
/// The adapter's commitment c_B and the parities, as circuit words.
fn adapter(c: &mut Cx, pr: Par, w: &[Kv], o: &Opening) -> (Vec<Kv>, Vec<Kv>) {
    let mut words = |v: &[u64]| -> Vec<Kv> { v.iter().map(|&x| c.word(x)).collect() };
    if pr.ad == Adapter::Hash {
        let (p, salt) = (words(&flat(&o.p)), words(&o.secret));
        (chain(c, 0, &[w, &p, &salt].concat()).to_vec(), p)
    } else {
        let seed = words(&o.secret[..4]);
        let g = expand(c, 3, &seed, w.len());
        (w.iter().zip(&g).map(|(a, b)| a.xor(b)).collect(), expand(c, 4, &seed, 3 * pr.keys))
    }
}
/// The same outside a circuit.
pub fn commit_b(pr: Par, w: &[u64], o: &Opening) -> (Vec<u64>, Vec<F>) {
    let mut c = Cx::native();
    let w: Vec<Kv> = w.iter().map(|&x| c.word(x)).collect();
    let (cb, p) = adapter(&mut c, pr, &w, o);
    (cb.iter().map(|x| x.v()).collect(), p.chunks(3).map(|x| F([x[0].v(), x[1].v(), x[2].v()])).collect())
}
/// Side B's circuit. Its own statement is a chain of fill hash calls on the value; link = (parameters, opening, key,
/// parities of the tag).
pub fn side_b(c: &mut Cx, w: &[u64], fill: usize, link: Option<(Par, &Opening, &[F], &[F])>) {
    let w: Vec<Kv> = w.iter().map(|&x| c.word(x)).collect();
    let mut acc: Dv = std::array::from_fn(|i| w[i].clone());
    for i in 0..fill {
        acc = c.hw(tweak(T_APP, 0, 0, i as u64), &acc)
    }
    if let Some((pr, o, k, t)) = link {
        let (cb, p) = adapter(c, pr, &w, o);
        let (k, t): (Vec<Kv>, Vec<Kv>) =
            (flat(k).iter().map(|&x| c.word(x)).collect(), flat(t).iter().map(|&x| c.word(x)).collect());
        let z = c.ck(0);
        for j in 0..pr.keys {
            let (a, mut s) = (Fv::pack(&k[3 * j..3 * j + 3]), c.cf(F([0; 3])));
            for ch in w.chunks(3).rev() {
                let b = Fv::pack(&[ch[0].clone(), ch.get(1).unwrap_or(&z).clone(), ch.get(2).unwrap_or(&z).clone()]);
                s = c.mul(&s.add(&b), &a)
            }
            c.eq(&s.add(&Fv::pack(&p[3 * j..3 * j + 3])), &Fv::pack(&t[3 * j..3 * j + 3]));
        }
        acc = chain(c, 1, &[&acc[..], &cb, &k, &t].concat());
    }
    c.publish(&acc);
}
/// The digest of side B's statement, as the verifier computes it.
pub fn statement_b(own: &Dg, cb: &[u64], k: &[F], t: &[F]) -> Dg {
    let mut c = Cx::native();
    let m: Vec<Kv> = [&own[..], cb, &flat(k), &flat(t)].concat().iter().map(|&x| c.word(x)).collect();
    chain(&mut c, 1, &m).map(|x| x.v())
}
/// Pads and side B's opening from the prover's randomness. With the list adapter the parities come from the seed.
pub fn pads(sd: &Dg, pr: Par, wb: &[u64]) -> (Vec<u64>, Opening) {
    let mut y: Vec<u64> = prg(sd, 2, pr.m())[..pr.m()].iter().map(|x| x & ((1 << pr.lm) - 1)).collect();
    let mut o = Opening { p: parities(&y), secret: prg(sd, 3, 8)[..8].try_into().unwrap() };
    if pr.ad == Adapter::List {
        o.p = commit_b(pr, wb, &o).1;
        for (y, b) in y.iter_mut().zip(bits(&flat(&o.p))) {
            *y = *y & !1 | b
        }
    }
    (y, o)
}
