//! The two regions: one link, and one row. Each has its own public matrix table, and a proof may hold 2^k copies.
use crate::bits::*;
use crate::exponent::*;
use prover::hash::{shake256, words_from};
use prover::region::{Region, N};
use shifted_keys::ring::{Poly, G2};
use shifted_keys::signer::{Link, Params, RowWitness, Scheme, U};

/// Committed words in a block.
pub const WORDS: usize = 208;
fn binary(n: usize, at: usize) -> Vec<i64> {
    (0..n).map(|b| 1 << (at + b)).collect()
}
/// Values place by place, for polynomials held one after the other.
fn in_turn(x: &[Poly], f: impl Fn(i64) -> u32) -> Vec<u32> {
    x.iter().flatten().map(|v| f(*v as i64)).collect()
}
/// The same for eight polynomials held as in the hashes.
fn in_planes(f: impl Fn(usize, usize) -> u32) -> Vec<u32> {
    (0..2048).map(|p| f(p % 8, p / 8)).collect()
}
/// The words of a variable in the order in which they are hashed: plane by plane.
fn hashed(v: &Var) -> Vec<u32> {
    (0..v.bits as u32).flat_map(|b| v.planes.iter().map(move |w| w + b)).collect()
}
/// The known part of the equations for places 64 u.. of the polynomials i..i + 4 of A x - y, in the transform domain.
fn matrix(g: &mut Program, p: &Params, x: &Var, y: &Var, i: usize, u: usize, keep: usize) -> Row {
    let a = |j: usize, l: usize| std::array::from_fn(|k| p.a[i + k][j][ix(3, 64 * u + l)] as i64);
    let mut t: Vec<Term> = (0..7).flat_map(|j| terms(x, |l| 256 * j + 64 * u + l, |l| a(j, l))).collect();
    (0..4).for_each(|k| t.extend(terms(y, |l| 256 * (i + k) + 64 * u + l, |_| limb(k, Q - 1))));
    g.known(Row::default(), &t, keep, [0; 4])
}

/// 2^13 t1 + e = 2^11 h + A r, with r in [-4096, 4095], e in [-5120, 5119], and h and t1 of 12 and 10 bits.
pub struct LinkRegion {
    pub g: Program,
    /// the 320 words of t1 and the 384 words of h, in the order in which they are hashed
    pub t1: Vec<u32>,
    pub h: Vec<u32>,
    v: [Var; 6],
}
impl LinkRegion {
    pub fn new(p: &Params) -> LinkRegion {
        let mut g = Program::new(Region::new());
        let [t, h] = [10, 12].map(|n| (0..32).map(|_| g.words(n, true)).collect::<Vec<u32>>());
        // 2^13 t1 - 2^11 h = 2^13 (d - 1023) - 2^11 (h mod 4), where d = t1 + 1023 - (h >> 2) is the output of an adder
        let mut add = |a: usize| {
            let x: Vec<N> = (0..11).map(|b| if b < 10 { g.r.id(t[a] + b) } else { 0 }).collect();
            let y: Vec<N> = (0..11).map(|b| if b < 10 { g.r.sum(vec![(h[a] + 2 + b, !0, 0), (0, !0, 0)]) } else { 0 }).collect();
            g.r.add(&x, &y)
        };
        let d = (0..32).map(&mut add).collect();
        let d = g.wrap(d, &binary(11, 13), false, 4, -1023 << 13, false);
        let low = g.wrap(h.clone(), &[-1 << 11, -1 << 12], false, 1, 0, false);
        let e = g.var(32, &[binary(12, 0), vec![1024, -5120]].concat(), 5, 0, false);
        let r = g.var(28, &[binary(12, 0), vec![-4096]].concat(), 10, 0, false);
        let y = g.stages(vec![(d.clone(), 1), (low.clone(), 1), (e.clone(), 1)], 8, true, 4);
        let x = g.stages(vec![(r.clone(), 1)], 7, false, 4);
        let k = g.binary(32, 7, 7);
        for (i, u) in (0..8).map(|n| (n / 4 * 4, n % 4)) {
            let row = matrix(&mut g, p, &x, &y, i, u, 28);
            g.close(row, &k, 4, Q, |j, l| 256 * (i + j) + 64 * u + l);
        }
        // t1 and h as variables without digits, for the solver to write
        let (t, h) = (g.wrap(t, &binary(10, 0), false, 10, 0, true), g.wrap(h, &binary(12, 0), false, 12, 0, true));
        g.place(WORDS);
        LinkRegion { t1: hashed(&t), h: hashed(&h), v: [t, h, d, low, e, r], g }
    }
    /// All words of the region. They satisfy it if the link holds.
    pub fn witness(&self, k: &Link) -> Vec<u64> {
        self.witnesses(&[k]).remove(0)
    }
    pub fn witnesses(&self, k: &[&Link]) -> Vec<Vec<u64>> {
        self.g.solve(&self.v, k.iter().map(|k| self.inputs(k)).collect())
    }
    fn inputs(&self, k: &Link) -> (Vec<u64>, Vec<Vec<u32>>) {
        let mut w = vec![0; self.g.r.io.len()];
        let e = |e: i32| {
            let v = if e < 0 { e + 5120 } else { e };
            (if v < 4096 { v } else { (v - 1024) | 1 << 12 } | ((e < 0) as i32) << 13) as u32
        };
        w[0] = !0;
        let values = [
            in_planes(|p, i| k.t1[p][i] as u32),
            in_planes(|p, i| k.h[p][i] as u32),
            in_planes(|p, i| ((k.t1[p][i] & 1023) + 1023 - (k.h[p][i] >> 2 & 1023)) as u32),
            in_planes(|p, i| k.h[p][i] as u32 & 3),
            in_planes(|p, i| e(k.e[p][i])),
            in_turn(&k.r, |v| v as u32 & 8191),
        ];
        (w, values.to_vec())
    }
}

/// A row, as a prover takes it from a transaction.
#[derive(Clone)]
pub struct Signed {
    pub s: RowWitness,
    pub kd: [u8; 32],
    pub phi: [u8; 32],
    pub bw: Option<[u8; 32]>,
    pub n: u8,
}
/// A z - c 2^13 t1 = 2 gamma_2 w1 + u, with |z| <= Z, -U < u <= U, w1 of 4 bits, and c the challenge hashed from mu and w1.
pub struct RowRegion {
    pub g: Program,
    /// the 320 words of t1 in the order in which they are hashed
    pub t1: Vec<u32>,
    /// the first words of what mu hashes beside the parameter set: kd, phi, the builds' hash (scheme 3 only) and the row's number
    pub kd: u32,
    pub phi: u32,
    pub bw: Option<u32>,
    pub number: u32,
    rej: u32,
    z: i64,
    v: [Var; 5],
}
/// The bits of the transformed challenge that count negatively: the upper three gates of power leaves.
const MASK: i64 = 0x7ff << 12;
impl RowRegion {
    pub fn new(p: &Params) -> RowRegion {
        assert!(p.scheme != Scheme::Tower);
        let mut g = Program::new(Region::new());
        let (kd, phi, bw) = (g.words(4, true), g.words(4, true), (p.scheme == Scheme::Twice).then(|| g.words(4, true)));
        let (number, rej) = (g.words(1, true), g.words(2, false));
        let t1 = g.var(32, &binary(10, 0), 10, 0, true);
        let z = g.var(28, &range_weights(2 * p.z as i64), 10, -p.z as i64, false);
        let u = g.var(32, &range_weights(2 * U as i64 - 1), 8, 1 - U as i64, false);
        let w1 = g.var(32, &binary(4, 0), 2, 0, false);
        // mu, the challenge's seed, and the sampler
        let r = &mut g.r;
        let four = |w: u32| (w..w + 4).map(|w| (w, 0));
        let mut m: Vec<Lane> = four(kd).chain(words_from(&p.pid).iter().map(|x| (0, *x))).chain(four(phi)).collect();
        let m = match bw {
            None => padded([m, vec![(number, 0)]].concat()),
            Some(b) => {
                m.extend(four(b).chain([(number, 0x9f << 56)]).chain([(0, 0); 8]));
                m
            }
        };
        let mu = keccak(r, m, 8, &[]);
        let mut w: Vec<N> = (0..128).map(|j| spread(r, |l| (w1.planes[j / 4] + l as u32 % 4, j % 4 * 16 + l / 4))).collect();
        w.extend([r.leaf(0, 31, 0)].into_iter().chain([0; 15]).chain([r.leaf(0, 1 << 63, 0)]));
        let mut a: Vec<Lane> = mu.into_iter().chain(w[..9].iter().map(|x| (r.and(0, 0, *x), 0))).chain([(0, 0); 8]).collect();
        for c in w[9..].chunks(17) {
            a = keccak(r, a, 25, c);
        }
        let seed = keccak(r, a, 8, &[]);
        let stream: Vec<u32> = keccak(r, padded(seed), 17, &[]).iter().map(|x| x.0).collect();
        let c = ball_in(r, 60, &stream, [rej, rej + 1]);
        let c = g.wrap(c, &[1, 2], false, 2, -1, false);
        // the transforms: c as strings of bits, -2^13 t1 as exponents, z and 2 gamma_2 w1 + u as digits
        let ch = g.stages(vec![(c.clone(), 1)], 1, false, 3);
        let ch = g.residues(&ch, MASK);
        let th = g.stages(vec![(t1.clone(), Q - 8192)], 8, true, 3);
        let th = g.bases(&th, 8);
        let x = g.stages(vec![(z.clone(), 1)], 7, false, 4);
        let y = g.stages(vec![(u.clone(), 1), (w1.clone(), 2 * G2 as i64)], 8, false, 4);
        let (d, k) = (g.binary(32, 30, 10), g.binary(32, 24, 16));
        for (i, u) in (0..8).map(|n| (n / 4 * 4, n % 4)) {
            let row = matrix(&mut g, p, &x, &y, i, u, 40);
            g.close(row, &d, 4, 1, |j, l| 256 * (i + j) + 64 * u + l);
        }
        for n in 0..32 {
            let row = g.product(&ch, MASK, n % 4, th[n]);
            let row = g.known(row, &terms(&d, |l| 64 * n + l, |_| limb(0, 1)), 16, limb(0, MASK * Q));
            g.close(row, &k, 1, Q, |_, l| 64 * n + l);
        }
        g.place(WORDS);
        RowRegion { t1: hashed(&t1), kd, phi, bw, number, rej, z: p.z as i64, v: [t1, z, u, w1, c], g }
    }
    /// All words of the region. They satisfy it if s is a witness for the digest mu of these inputs.
    pub fn witness(&self, s: &RowWitness, kd: &[u8; 32], phi: &[u8; 32], bw: Option<&[u8; 32]>, n: u8) -> Vec<u64> {
        self.witnesses(&[&Signed { s: s.clone(), kd: *kd, phi: *phi, bw: bw.copied(), n }]).remove(0)
    }
    pub fn witnesses(&self, s: &[&Signed]) -> Vec<Vec<u64>> {
        self.g.solve(&self.v, s.iter().map(|s| self.inputs(s)).collect())
    }
    fn inputs(&self, Signed { s, kd, phi, bw, n }: &Signed) -> (Vec<u64>, Vec<Vec<u32>>) {
        let mut w = vec![0; self.g.r.io.len()];
        w[0] = !0;
        for (at, x) in [(self.kd, kd), (self.phi, phi)].into_iter().chain(self.bw.zip(bw.as_ref())) {
            w[at as usize..][..4].copy_from_slice(&words_from(x));
        }
        w[self.number as usize] = self.number_word(*n);
        w[self.rej as usize..][..2].copy_from_slice(&rejected(60, &shake256(&s.ct, 136)));
        let (wz, wu) = (range_weights(2 * self.z), range_weights(2 * U as i64 - 1));
        let values = [
            in_planes(|p, i| s.t1[p][i] as u32),
            in_turn(&s.z, |v| range_bits(&wz, v + self.z)),
            in_turn(&s.u, |v| range_bits(&wu, v + U as i64 - 1)),
            in_turn(&s.w1, |v| v as u32),
            in_turn(&[s.c], |v| (v + 1) as u32),
        ];
        (w, values.to_vec())
    }
    /// The word that holds the number of a row.
    pub fn number_word(&self, n: u8) -> u64 {
        n as u64 + if self.bw.is_some() { 1 << 17 } else { 1 << 16 }
    }
}
