//! The Boolean half (inner 8), as flat 5 and 7 change it.
use crate::binary::{E, K, bit_sum, cantor_basis, eq, eq_at, eq_table, extend, inner, word_weight};
use crate::rounds::Run;
use crate::tables::Tables;
use crate::{Check, Checked, words_of};

/// The rotation of lane x + 5 y in a round of Keccak.
pub const RHO: [usize; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The 24 round constants of Keccak-f, by the shift register of FIPS 202, Algorithms 5 and 6.
pub fn round_constants() -> [u64; 24] {
    let (mut constants, mut register) = ([0; 24], 1u32);
    for constant in &mut constants {
        for j in 0..7 {
            *constant |= u64::from(register & 1) << ((1 << j) - 1);
            register = if register & 0x80 == 0 { register << 1 } else { (register << 1) ^ 0x171 };
        }
    }
    constants
}

/// al, the least root of x^8 + x^4 + x^3 + x + 1 in the span of cb_0, ..., cb_7.
fn byte_root(cb: &[K; 64]) -> K {
    let span = (0..256).map(|v| crate::binary::cm(cb, v));
    let roots = span.filter(|&a| a.pow(8) + a.pow(4) + a.pow(3) + a == K(1));
    roots.min_by_key(|a| a.0).unwrap_or(K(0))
}

/// f8(v) for v < n.
fn f8(al: K, n: usize) -> Vec<K> {
    let one = |v: usize| (0..8).filter(|i| (v >> i) & 1 == 1).fold(K(0), |sum, i| sum + al.pow(i));
    (0..n).map(one).collect()
}

/// The Lagrange weights at z of points in the field of 256 elements, where x^254 is the inverse.
fn lagrange<const D: usize>(points: &[K], z: E<D>) -> Vec<E<D>> {
    let weight = |i: usize| {
        let others = (0..points.len()).filter(|&j| j != i);
        let bottom = others.clone().fold(K(1), |product, j| product * (points[i] + points[j]));
        others.map(|j| z + E::of(points[j])).product::<E<D>>().scale(bottom.pow(254))
    };
    (0..points.len()).map(weight).collect()
}

/// zk[0..32], on the generator y.
fn zk_table<const D: usize>(cb: &[K; 64], al: K, y: E<D>) -> Vec<E<D>> {
    let tw = [K(1), cb[8], cb[16], cb[8] * cb[16]];
    let mut zk = vec![E::ZERO; 32];
    for a in 0..4 {
        zk[a] = E::of(tw[a]);
        for b in 0..4 {
            zk[16 + 4 * a + b] = y.scale(tw[a] * al.pow(2 * b as u64));
        }
    }
    zk[4] = E::of(al.pow(5) + al.pow(3) * cb[8]);
    zk
}

/// The challenges and tables of which RR, Kr and wrow are made.
struct Weights<const D: usize> {
    al: K,
    a: Vec<E<D>>,
    zk: Vec<E<D>>,
    lag: Vec<E<D>>,
    /// The eq tables of rt and zt, and of zy.
    q: [Vec<E<D>>; 2],
    ezy: Vec<E<D>>,
}

impl<const D: usize> Weights<D> {
    /// Cr_point(d) for d < 64.
    fn cr(&self, point: &[E<D>]) -> Vec<E<D>> {
        let e = eq_table(point);
        (0..64).map(|d| (0..64).map(|b| e[b] * self.lag[(b + d) % 64]).sum()).collect()
    }
    /// wo[i].
    fn wo(&self, i: usize) -> E<D> {
        self.zk[i / 5].scale(self.al.pow(i as u64 % 5))
    }
    /// S0 and S1 for the lane weights w.
    fn s(&self, cr: &[E<D>], w: &[E<D>]) -> [E<D>; 2] {
        let (a, g) = (&self.a, |k: usize| self.al.pow(k as u64));
        let qa = [a[1] + a[3], a[2] + a[3], a[0] + a[2], a[1], a[0]];
        // d_k = x^5 / (x^k x^((k + 2) mod 5)), and x has an order that divides 255.
        let d = |k: usize| g(255 + 5 - k - (k + 2) % 5);
        let cs: Vec<E<D>> = (0..5).map(|k| (0..5).map(|y| w[k + 5 * y]).sum()).collect();
        let mut s = [E::ZERO; 2];
        for i in 0..25 {
            let p = cr[RHO[i]] * (w[i] + cs[(i + 4) % 5]) + cr[(RHO[i] + 1) % 64] * cs[(i + 1) % 5];
            // pi(i) = k + 5 y.
            let (k, y) = (i / 5, (2 * (i % 5) + 3 * (i / 5)) % 5);
            let extra = if k == 1 { d(1) * d(1) } else { K(0) };
            s[0] += p * self.zk[y].scale(g(k) + g((k + 3) % 5) + extra);
            s[1] += p * self.ezy[y] * qa[k].scale(d(k));
        }
        s
    }
    /// RR at (pj, ps).
    fn rr(&self, pj: &[E<D>], ps: &[E<D>]) -> E<D> {
        let (et, el, cr) = (eq_table(&pj[..8]), eq_table(&pj[8..]), self.cr(ps));
        let sh = |k: usize| (0..240).filter(|t| t % 24 != 0).map(|t| self.q[k][t] * et[t - 1]).sum();
        let sm = inner(&self.q[0][..240], &et);
        let out: E<D> = (0..25).map(|l| el[l] * self.wo(l)).sum();
        let s = self.s(&cr, &el);
        self.a[4] * (s[0] * sh(0) + out * cr[0] * sm) + s[1] * sh(1)
    }
    /// Kr.
    fn kr(&self) -> E<D> {
        let constants = round_constants().map(|c| bit_sum(&self.lag, c));
        self.a[4] * self.wo(0) * (0..240).map(|t| self.q[0][t] * constants[t % 24]).sum()
    }
    /// wrow at zc.
    fn wrow(&self, zc: &[E<D>]) -> E<D> {
        let (cr, c, idx, a, ax) = (self.cr(&zc[..6]), zc[6], &zc[7..], &self.a, E::of(self.al));
        let (se, yb) = (eq_table(&idx[..3]), &idx[3..7]);
        let q = |k: usize| extend(&self.q[k][..64], &idx[7..]);
        let b = |k: usize| (0..10).map(|u| eq_at(&idx[5..], u) * self.q[k][24 * u]).sum();
        let outputs = a[4] * (se[2] + ax * se[5]) * extend(&self.zk[16..], yb) * q(0);
        let inputs = a[0] * se[0] + a[1] * se[1] + ax * a[2] * se[3] + a[3] * se[4];
        let generic = cr[0] * (outputs + inputs * extend(&self.ezy[16..], yb) * q(1));
        let s = self.s(&cr, &eq_table(&idx[..5]));
        (E::ONE + c) * generic + c * (a[4] * s[0] * b(0) + s[1] * b(1))
    }
}

/// A claim on the bits of a table of slots.
#[derive(Clone)]
pub struct Claim<const D: usize> {
    /// The slot point.
    pub slot: Vec<E<D>>,
    /// The word point.
    pub word: Vec<E<D>>,
    /// The bit point, or none for the bit weights X^b.
    pub bit: Option<Vec<E<D>>>,
    /// The value.
    pub value: E<D>,
}

impl<const D: usize> Claim<D> {
    /// The extension of the bit weights at a point.
    pub fn bit_weight(&self, at: &[E<D>]) -> E<D> {
        self.bit.as_ref().map_or_else(|| word_weight(at), |bit| eq(bit, at))
    }
    /// sum_b wb(b) slices[b].
    pub fn sliced(&self, slices: &[E<D>]) -> E<D> {
        let plain = || (0..64).map(|b| slices[b].scale(K(1 << b))).sum();
        self.bit.as_ref().map_or_else(plain, |bit| extend(slices, bit))
    }
}

/// words(M') (scheme 4), for at most 207 bytes.
pub fn message_words(message: &[u8]) -> [u64; 27] {
    let (mut bytes, short) = ([0u8; 216], message.len() <= 71);
    bytes[..message.len()].copy_from_slice(message);
    bytes[message.len()] ^= 0x1f;
    bytes[if short { 71 } else { 207 }] ^= 0x80;
    bytes[208..].fill(if short { 0 } else { 0xff });
    let words = words_of(&bytes);
    core::array::from_fn(|i| words[i])
}

/// The value at zc of one row of the message table (MM of tools 8).
pub fn message_row<const D: usize>(zc: &[E<D>], words: &[u64; 27]) -> E<D> {
    let place = |i| {
        if i < 9 {
            1 + 2 * (8 + i)
        } else if i < 26 {
            1 + 2 * (23 + i)
        } else {
            2 * 2
        }
    };
    let bits = eq_table(&zc[..6]);
    (0..27).map(|i| eq_at(&zc[6..], place(i)) * bit_sum(&bits, words[i])).sum()
}

/// The Boolean half on s slots in use. Links 0 and 1 start at the words 7,168 and 8,176. The sample is absent in flat 7, and the
/// words of the message are given in the registered form alone.
pub fn boolean_half<const D: usize>(
    run: &mut Run<D>,
    tables: &Tables,
    links: &[Claim<D>],
    sample: Option<&Claim<D>>,
    s: usize,
    message: Option<&[u64; 27]>,
) -> Checked<Claim<D>> {
    const BASES: [usize; 2] = [7168, 8176];
    let (n, cb) = (links[0].slot.len(), cantor_basis());
    let al = byte_root(&cb);
    let (points, zk) = (f8(al, 127), zk_table(&cb, al, run.generator()));
    if !run.is_narrow() {
        for (link, base) in links.iter().zip(BASES) {
            run.t.absorb(&[base as u64, link.word.len() as u64]);
            [link.value].iter().chain(&link.slot).for_each(|e| run.t.absorb(&e.words()));
        }
    }
    let carried: Vec<&Claim<D>> = links.iter().chain(sample).collect();

    // The zerocheck, with the carried claims beside its rounds on slots.
    run.narrow_nonce(19, Check::ZerocheckNonce)?;
    let (ro, t3) = (run.chals(n)?, E::of(cb[32]));
    let rt = [vec![t3 * (E::ONE + t3).inverse()], run.chals(7)?].concat();
    let gs = run.read_list(63)?;
    run.narrow_nonce(21, Check::SkipNonce)?;
    let z = run.chal()?;
    run.claim = inner(&lagrange(&points, z)[64..], &gs);
    let ub = run.chals(carried.len())?;
    let mut h = carried.iter().zip(&ub).map(|(c, &u)| u * c.value).sum();
    let mut zo = vec![E::ZERO; n];
    for k in (0..n).rev() {
        let c = run.reads(4)?;
        let x = run.chal()?;
        run.claim += ro[k] * c[0] + x * (c[0] + c[1] + x * c[1]);
        h = c[2] + x * (h + c[3] + x * c[3]);
        zo[k] = x;
    }
    let column = run.read()?;
    run.claim += column;
    let mv = run.reads(carried.len())?;
    let met: E<D> = (0..carried.len()).map(|c| ub[c] * eq(&carried[c].slot, &zo) * mv[c]).sum();
    run.t.require(h == met, Check::Carried)?;
    let mut zt = rt.clone();
    for c in zt.iter_mut().rev() {
        *c = run.eq_diff(*c)?;
    }
    let zy = run.falling(3, 5)?;
    let p = run.reads(4)?;
    run.t.require(extend(&zk, &zy) * (p[0] * p[1] + p[2] * p[3]) == run.claim, Check::Zerocheck)?;

    // The linear check.
    let (a, lw) = (run.chals(6)?, run.chals(links.len())?);
    run.claim = inner(&a, &p) + a[4] * column + inner(&lw, &mv);
    run.claim += sample.map_or(E::ZERO, |_| a[5] * mv[links.len()]);
    let point = run.rising(2, 19)?;
    let v = run.read()?;
    let (pj, ps) = point.split_at(13);
    let mut known = sample.map_or(E::ZERO, |c| a[5] * eq(&c.word, pj) * c.bit_weight(ps));
    for ((link, base), &weight) in links.iter().zip(BASES).zip(&lw) {
        let (low, high) = pj.split_at(link.word.len());
        known += weight * eq_at(high, base >> low.len()) * eq(&link.word, low) * link.bit_weight(ps);
    }

    // The closing rounds, and the test on T and Kc. The class gives 1 <= s <= 2^n.
    let (e0, sel) = (eq_at(&point, 0), eq_table(&zo)[..s].iter().copied().sum::<E<D>>());
    let (lag, q) = (lagrange(&points[..64], z), [eq_table(&rt), eq_table(&zt)]);
    let weights = Weights { al, a, zk, lag, q, ezy: eq_table(&zy) };
    run.claim += (weights.rr(pj, ps) + known) * v + sel * e0 * weights.kr();
    let zc = run.rising(2, 20)?;
    let (tv, kv) = (run.read()?, run.read()?);
    let message_value = message.map_or(E::ZERO, |words| sel * message_row(&zc, words));
    let closed = weights.wrow(&zc) * (v * tv + e0 * (sel * kv + message_value));
    run.t.require(run.claim == closed, Check::Closing)?;
    let lb = run.chal()?;
    let (t, kc) = (tables.t_at(&zc, pj, ps, message.is_some()), tables.kc_at(&zc));
    run.t.require((E::ONE + lb) * (tv + t) == lb * e0 * (kv + kc), Check::Tables)?;
    Ok(Claim { slot: zo, word: pj.to_vec(), bit: Some(ps.to_vec()), value: v })
}
