//! The 29 kB hash-based signer (section 2 of recursive-hash-signer.md; `WordSigSet` in Lean),
//! and the values of the variables in the circuit that checks one signature.

use crate::prim::{compress64, IV};
use crate::W;

const V: usize = 77; // chains
const D: usize = 84; // digit sum, and rows in a layer
const A: usize = 8; // height of a FORS tree
const K: usize = 26; // FORS trees
const ZB: usize = 11; // test bits
const L: usize = 12; // layers
const HS: [usize; L] = [5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6];
/// Words of a signature, with each counter in a word of its own.
pub const SIG_WORDS: usize = 8 + K * (3 * A + 3) + L * (1 + 3 * V) + 3 * 64;
/// Bytes of a signature on the wire.
pub const SIG_BYTES: usize = 8 * SIG_WORDS - 4 * (L + 1);
/// Variables of the circuit: key, message, signature, and for each layer two bits and nine words a row.
pub const SIG_VARS: usize = 8 + SIG_WORDS + L * (2 + 9 * D);

type Val = [u64; 3];
type Pair = [u64; 6];

fn ad(kind: u64, layer: usize, r: usize) -> u64 {
    kind + 16 * layer as u64 + ((r as u64) << 14)
}
/// First chain in the window of row j.
fn base(j: usize) -> usize {
    ((2 * j + 1) * V / (2 * D)).saturating_sub(7).min(V - 15)
}
/// One chunk of whole words from the chaining value cv; output block t.
fn chunk(mut cv: W, mut flags: u32, key: u32, mut w: &[u64], t: u64) -> [u64; 8] {
    while w.len() > 8 {
        let o = compress64(&cv, w[..8].try_into().unwrap(), 0, 64, key | flags);
        (cv, flags, w) = ([o[0], o[1], o[2], o[3]], 0, &w[8..]);
    }
    let mut m = [0; 8];
    m[..w.len()].copy_from_slice(w);
    compress64(&cv, &m, t, 8 * w.len() as u32, key | flags | 10)
}
/// The PRF: n words of keyed BLAKE3 on w, padded to 8 words and followed by the word 1, from output block t.
fn prf(key: &W, w: &[u64], t: u64, n: usize) -> Vec<u64> {
    let mut x = [0; 8];
    x[..w.len()].copy_from_slice(w);
    let o = compress64(key, &x, 0, 64, 17);
    let cv = [o[0], o[1], o[2], o[3]];
    let mut out: Vec<u64> =
        (0..n.div_ceil(8) as u64).flat_map(|i| compress64(&cv, &[1, 0, 0, 0, 0, 0, 0, 0], t + i, 8, 26)).collect();
    out.truncate(n);
    out
}
fn val(w: &[u64]) -> Val {
    [w[0], w[1], w[2]]
}
fn chain_tag(i: usize) -> [u64; 2] {
    if i < 64 {
        [1 << i, 0]
    } else {
        [0, 1 << (i - 64)]
    }
}

/// The parameter set on one ledger.
#[derive(Clone, Copy)]
pub struct Set {
    id: W,
}
/// The hash under one key's parameter P.
#[derive(Clone, Copy)]
struct Hk(W);
impl Hk {
    fn h(&self, w: &[u64]) -> [u64; 8] {
        chunk(self.0, 0, 0, w, 0)
    }
    fn step(&self, at: u64, l: usize, p: usize, i: usize, x: &Val) -> Val {
        let t = chain_tag(i);
        val(&self.h(&[at, ad(1, l, p), x[0], x[1], x[2], t[0], t[1]]))
    }
    fn leaf(&self, at: u64, l: usize, ends: &[Val]) -> Val {
        let f = self.h(&[&[at, ad(2, l, 0)], ends[..39].as_flattened()].concat());
        val(&self.h(&[&[at, ad(2, l, 1)], &f[..3], ends[39..].as_flattened()].concat()))
    }
    fn node(&self, at: u64, adw: u64, p: &Pair) -> [u64; 8] {
        self.h(&[at, adw, p[0], p[1], p[2], p[3], p[4], p[5]])
    }
    fn digest(&self, r: &[u64], ctr: u64, m: &W) -> [u64; 8] {
        self.h(&[r[0], 8 ^ ctr, r[1], r[2], m[0], m[1], m[2], m[3]])
    }
    fn fors_key(&self, at: u64, pairs: &[Pair]) -> Pair {
        let half = |r: usize| val(&self.h(&[&[at, ad(7, 0, r)], pairs[13 * r..13 * r + 13].as_flattened()].concat()));
        pair(&half(0), &half(1), false)
    }
    /// From the leaves of a tree: the path of leaf `pos` and the pair below the root.
    fn tree(&self, mut t: Vec<Val>, mut pos: usize, adr: impl Fn(usize, usize) -> (u64, u64)) -> (Vec<Val>, Pair) {
        let mut path = vec![];
        for j in 1.. {
            path.push(t[pos ^ 1]);
            if t.len() == 2 {
                break;
            }
            t = t
                .chunks(2)
                .enumerate()
                .map(|(c, p)| val(&self.node(adr(j, c).0, adr(j, c).1, &pair(&p[0], &p[1], false))))
                .collect();
            pos /= 2;
        }
        (path, pair(&t[0], &t[1], false))
    }
}
fn pair(x: &Val, sib: &Val, right: bool) -> Pair {
    let (a, b) = if right { (sib, x) } else { (x, sib) };
    [a[0], a[1], a[2], b[0], b[1], b[2]]
}
/// The 77 digits, if the slack digit is in range.
fn digits(y: &[u64]) -> Option<[usize; V]> {
    let mut a = [0; V];
    for i in 0..64 {
        a[i] = (y[0] >> i & 1) as usize + 2 * (y[1] >> i & 1) as usize;
    }
    for i in 0..12 {
        a[64 + i] = (y[2] >> i & 1) as usize + 2 * (y[2] >> (12 + i) & 1) as usize;
    }
    a[V - 1] = D.checked_sub(a.iter().sum())?;
    (a[V - 1] <= 3).then_some(a)
}
/// Each chain ends at a row whose window holds it.
fn in_windows(a: &[usize; V]) -> bool {
    let mut s = 0;
    (0..V).all(|i| {
        s += a[i];
        a[i] == 0 || (base(s - 1)..base(s - 1) + 15).contains(&i)
    })
}
fn bits(d: &[u64; 8], lo: usize, n: usize) -> usize {
    (0..n).map(|i| ((d[1 + (lo + i) / 64] >> ((lo + i) % 64) & 1) as usize) << i).sum()
}
fn shift(l: usize) -> usize {
    HS[l + 1..].iter().sum()
}

pub struct Key {
    k1: W,
    k2: W,
    p: W,
    hk: Hk,
    pub vk: W,
}

impl Set {
    pub fn new(chid: &W) -> Set {
        let mut t = vec![0u8; 80 + D];
        t[..9].copy_from_slice(b"pq-sig192");
        t[16..48].copy_from_slice(&crate::bytes(&[*chid]));
        t[48..54].copy_from_slice(&[V, 15, D, A, K, L].map(|x| x as u8));
        t[54..66].copy_from_slice(&HS.map(|x| x as u8));
        t[70..76].copy_from_slice(&[ZB as u8, 24, 39, 13, 4, 1]);
        (0..D).for_each(|j| t[80 + j] = base(j) as u8);
        let mut cv = IV;
        let n = t.len().div_ceil(64);
        for (j, b) in t.chunks(64).enumerate() {
            let mut block = [0u8; 64];
            block[..b.len()].copy_from_slice(b);
            let m = std::array::from_fn(|i| u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap()));
            let o = compress64(&cv, &m, 0, b.len() as u32, (j == 0) as u32 + if j + 1 == n { 10 } else { 0 });
            cv = [o[0], o[1], o[2], o[3]];
        }
        Set { id: cv }
    }
    fn hk(&self, p: &[u64]) -> Hk {
        let i = &self.id;
        let o = compress64(&IV, &[p[0], p[1], p[2], p[3], i[0], i[1], i[2], i[3]], 0, 64, 1);
        Hk([o[0], o[1], o[2], o[3]])
    }
    pub fn keygen(&self, seed: &W) -> Key {
        let i = &self.id;
        let o = prf(seed, &[0, 11, 0, 0, i[0], i[1], i[2], i[3]], 0, 8);
        let p: W = prf(seed, &[0, ad(11, 0, 1), 0, 0, i[0], i[1], i[2], i[3]], 0, 4).try_into().unwrap();
        let mut k = Key { k1: o[..4].try_into().unwrap(), k2: o[4..].try_into().unwrap(), p, hk: self.hk(&p), vk: [0; 4] };
        let top = k.layer_tree(0, 0).1;
        k.vk = k.hk.node(0, ad(3, 0, HS[0]), &top)[..4].try_into().unwrap();
        k
    }
    /// Runs the verifier. With `vars`, also writes the circuit's variables, and fails if a digest misses the windows.
    /// It goes on past wrong counters and test bits, so that tests can fill the circuit with such a signature.
    fn run(&self, vk: &W, m: &W, sig: &[u64], mut vars: Option<&mut Vec<u64>>) -> bool {
        if sig.len() != SIG_WORDS {
            return false;
        }
        let h = self.hk(sig);
        let d = h.digest(&sig[4..7], sig[7], m);
        let mut formed = sig[7] as u32 == 0 && bits(&d, A * K, ZB) == 0;
        let (index, mut o) = (d[0], 8);
        let mut pairs = vec![];
        for i in 0..K {
            let j = bits(&d, A * i, A);
            let mut x = val(&h.h(&[index, ad(5, 0, 1024 * i + j), sig[o], sig[o + 1], sig[o + 2]]));
            for t in 0..A {
                let p = pair(&x, &val(&sig[o + 3 + 3 * t..]), j >> t & 1 == 1);
                if t + 1 == A {
                    pairs.push(p);
                } else {
                    x = val(&h.node(index, ad(6, t + 1, 1024 * i + (j >> (t + 1))), &p));
                }
            }
            o += 3 + 3 * A;
        }
        let mut below = h.fors_key(index, &pairs);
        for l in (0..L).rev() {
            let (at, ctr) = (index >> shift(l), sig[o]);
            formed &= ctr as u32 == 0;
            let Some(a) = digits(&h.node(at, ad(4, l, 0) ^ ctr, &below)) else { return false };
            if let Some(v) = vars.as_deref_mut() {
                if !in_windows(&a) {
                    return false;
                }
                v.extend([a[V - 1] as u64 & 1, a[V - 1] as u64 >> 1]);
            }
            let (mut ends, mut row) = (vec![], 0);
            for i in 0..V {
                let mut x = val(&sig[o + 1 + 3 * i..]);
                for p in (0..a[i]).rev() {
                    if let Some(v) = vars.as_deref_mut() {
                        // the row's input, its chain's tag, and where its output goes: 15 is the next row
                        let to = if p > 0 { 15 } else { i - base(row) } as u64;
                        v.extend(x);
                        v.extend(chain_tag(i));
                        v.extend([to & 1, to >> 1 & 1, to >> 2 & 1, to >> 3]);
                    }
                    x = h.step(at, l, p, i, &x);
                    row += 1;
                }
                ends.push(x);
            }
            if let Some(v) = vars.as_deref_mut() {
                v[8 + o + 1..8 + o + 1 + 3 * V].copy_from_slice(ends.as_flattened());
            }
            o += 1 + 3 * V;
            let mut x = h.leaf(at, l, &ends);
            for j in 0..HS[l] {
                below = pair(&x, &val(&sig[o..]), at >> j & 1 == 1);
                o += 3;
                if j + 1 < HS[l] {
                    x = val(&h.node(at >> (j + 1), ad(3, l, j + 1), &below));
                }
            }
        }
        formed && h.node(0, ad(3, 0, HS[0]), &below)[..4] == *vk
    }
    pub fn verify(&self, vk: &W, m: &W, sig: &[u64]) -> bool {
        self.run(vk, m, sig, None)
    }
    /// The variables of `WordSigSet.stm`: chain ends stand in place of the chain values, which move to the rows.
    pub fn circuit_vars(&self, vk: &W, m: &W, sig: &[u64]) -> Option<Vec<u64>> {
        let mut v = [&vk[..], &m[..], sig].concat();
        self.run(vk, m, sig, Some(&mut v)).then_some(v)
    }
    /// For tests: the variables for a signature by the key of this seed that passes every hash and breaks rule 0, 1 or 2 of the format:
    /// the test bits, the counter word of the message digest, and those of the layers.
    pub fn malformed_vars(&self, seed: &W, m: &W, rule: usize) -> Vec<u64> {
        let (k, x) = (self.keygen(seed), [0, 1, 2].map(|i| (i == rule) as u64));
        let sig = k.sign_with(m, x[0] as usize, x[1] << 31, x[2] << 31).unwrap();
        let mut v = [&k.vk[..], &m[..], &sig].concat();
        self.run(&k.vk, m, &sig, Some(&mut v));
        v
    }
}

impl Key {
    fn secrets(&self, at: u64, l: usize) -> Vec<Val> {
        prf(&self.k1, &[at, ad(9, l, 0)], 0, 3 * V).chunks(3).map(val).collect()
    }
    /// The tree of layer l that holds the one-time key `at`.
    fn layer_tree(&self, l: usize, at: u64) -> (Vec<Val>, Pair) {
        let first = at >> HS[l] << HS[l];
        let leaves = (first..first + (1 << HS[l])).map(|b| {
            let ends: Vec<Val> = self
                .secrets(b, l)
                .iter()
                .enumerate()
                .map(|(i, x)| (0..3).rev().fold(*x, |x, p| self.hk.step(b, l, p, i, &x)))
                .collect();
            self.hk.leaf(b, l, &ends)
        });
        self.hk.tree(leaves.collect(), (at - first) as usize, |j, c| ((first >> j) + c as u64, ad(3, l, j)))
    }
    /// None if a search gives up.
    pub fn sign(&self, m: &W) -> Option<Vec<u64>> {
        self.sign_with(m, 0, 0, 0)
    }
    /// For tests: other test bits, and counter words whose low halves are not 0.
    fn sign_with(&self, m: &W, test: usize, low: u64, layer_low: u64) -> Option<Vec<u64>> {
        let h = &self.hk;
        let mut r = vec![];
        let (ctr, d) = (0..1u64 << 24).find_map(|t| {
            if t % 256 == 0 {
                r = prf(&self.k2, &[0, 12, 0, 0, m[0], m[1], m[2], m[3]], t / 256, 3);
            }
            let ctr = (t % 256) << 32 | low;
            let d = h.digest(&r, ctr, m);
            (bits(&d, A * K, ZB) == test).then_some((ctr, d))
        })?;
        let mut s = [&self.p[..], &r, &[ctr]].concat();
        let (index, mut pairs) = (d[0], vec![]);
        for i in 0..K {
            let j = bits(&d, A * i, A);
            let x = prf(&self.k1, &[index, ad(10, 0, 1024 * i)], 0, 3 << A);
            let leaves = x.chunks(3).enumerate().map(|(c, x)| val(&h.h(&[index, ad(5, 0, 1024 * i + c), x[0], x[1], x[2]])));
            let (path, p) = h.tree(leaves.collect(), j, |t, c| (index, ad(6, t, 1024 * i + c)));
            s.extend(&x[3 * j..3 * j + 3]);
            s.extend(path.as_flattened());
            pairs.push(p);
        }
        let mut below = h.fors_key(index, &pairs);
        for l in (0..L).rev() {
            let at = index >> shift(l);
            let (ctr, a) = (0..1u64 << 24)
                .map(|g| g << 32 | layer_low)
                .find_map(|ctr| digits(&h.node(at, ad(4, l, 0) ^ ctr, &below)).filter(in_windows).map(|a| (ctr, a)))?;
            s.push(ctr);
            for (i, x) in self.secrets(at, l).iter().enumerate() {
                s.extend((a[i]..3).rev().fold(*x, |x, p| h.step(at, l, p, i, &x)));
            }
            let (path, p) = self.layer_tree(l, at);
            s.extend(path.as_flattened());
            below = p;
        }
        Some(s)
    }
}

/// Places of the counter words in a signature.
fn counters() -> Vec<usize> {
    let mut o = 8 + K * (3 * A + 3);
    let mut c = vec![7];
    for l in (0..L).rev() {
        c.push(o);
        o += 1 + 3 * V + 3 * HS[l];
    }
    c
}
/// The wire form, with four bytes for a counter.
pub fn to_bytes(sig: &[u64]) -> Vec<u8> {
    let c = counters();
    sig.iter().enumerate().flat_map(|(i, w)| w.to_le_bytes()[if c.contains(&i) { 4 } else { 0 }..].to_vec()).collect()
}
pub fn from_bytes(mut b: &[u8]) -> Option<Vec<u64>> {
    if b.len() != SIG_BYTES {
        return None;
    }
    let c = counters();
    let word = |i| {
        let (n, mut w) = (if c.contains(&i) { 4 } else { 8 }, [0u8; 8]);
        w[8 - n..].copy_from_slice(&b[..n]);
        b = &b[n..];
        u64::from_le_bytes(w)
    };
    Some((0..SIG_WORDS).map(word).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sign_and_flip() {
        let set = Set::new(&[1, 2, 3, 4]);
        let (k, m) = (set.keygen(&[5, 6, 7, 8]), [9, 9, 9, 9]);
        let mut s = k.sign(&m).unwrap();
        assert_eq!((to_bytes(&s).len(), from_bytes(&to_bytes(&s)).unwrap()), (29436, s.clone()));
        assert_eq!(set.circuit_vars(&k.vk, &m, &s).unwrap().len(), SIG_VARS);
        for i in (0..SIG_WORDS).step_by(7) {
            s[i] ^= 1 << (i % 64);
            assert!(!set.verify(&k.vk, &m, &s));
            s[i] ^= 1 << (i % 64);
        }
        // Signatures that pass every hash, and break one rule of the format.
        for (test, low, layer_low) in [(1, 0, 0), (1 << (ZB - 1), 0, 0), (0, 1 << 31, 0), (0, 0, 1 << 31)] {
            assert!(!set.verify(&k.vk, &m, &k.sign_with(&m, test, low, layer_low).unwrap()));
        }
        assert!(!set.verify(&k.vk, &m, &[&s[..], &[0]].concat()));
    }
}
