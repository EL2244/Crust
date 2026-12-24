//! Hashes of the specifications, vectors and sets of parties for the plays on key generation.
#![allow(dead_code)]
use attacks_earned::source;
use mldsa::ring;
use mldsa::{Poly, Set, SignedPoly, Xof, encode};

/// p', and the bytes of a ciphertext of ML-KEM-1024, of a signature of ML-DSA-87 and of a point.
pub const PRIME: i64 = (1 << 20) - 3;
pub const KEM: usize = 1568;
pub const SIG: usize = 4627;
pub const POINT: usize = 640 * 7;
pub type Short = Vec<SignedPoly>;

fn squeezed(x: Xof, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    x.finish().squeeze(&mut out);
    out
}
/// Hk of Glaze's key generation.
pub fn hk(label: &str, parts: &[&[u8]]) -> Xof {
    Xof::labelled(format!("glaze/key-{label}").as_bytes()).with(&parts.concat())
}
pub fn hk_bytes(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    squeezed(hk(label, parts), len)
}
/// H_x of the key on small groups.
pub fn hx(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut x = Xof::labelled(format!("glaze-groups/{label}").as_bytes());
    parts.iter().for_each(|p| x.absorb_string(p));
    squeezed(x, len)
}
/// HW of the ramp's key generation.
pub fn hw(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    squeezed(Xof::labelled(format!("rime-wider/{label}").as_bytes()).with(&parts.concat()), len)
}
pub fn le2(i: usize) -> [u8; 2] {
    (i as u16).to_le_bytes()
}
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}
pub fn packed(v: &[Poly], bits: u32) -> Vec<u8> {
    let mut out = vec![0; 32 * bits as usize * v.len()];
    (0..v.len()).for_each(|l| encode::pack(&v[l], bits, &mut out, 32 * bits as usize * l));
    out
}
pub fn unpacked(b: &[u8], bits: u32, count: usize) -> Vec<Poly> {
    (0..count).map(|l| encode::unpack(b, 32 * bits as usize * l, bits)).collect()
}

/// A vector with values from -bound to bound.
pub fn short(label: &str, polys: usize, bound: i32) -> Short {
    let value =
        |b: &[u8]| (u32::from_le_bytes(b.try_into().unwrap()) % (2 * bound as u32 + 1)) as i32 - bound;
    let one = |l: usize| {
        let b: [u8; 1024] = source(label, l, 0);
        std::array::from_fn(|c| value(&b[4 * c..4 * c + 4]))
    };
    (0..polys).map(one).collect()
}
/// A s1 + s2 modulo q.
pub fn image(set: Set, rho: &[u8], s: &[SignedPoly]) -> Vec<Poly> {
    let (a, s): (_, Vec<Poly>) =
        (mldsa::sample::expand_a(set, rho.try_into().unwrap()), s.iter().map(ring::lifted).collect());
    let mut t = vec![[0; 256]; a.k];
    a.times(&s[..a.l], &mut t);
    (0..a.k).for_each(|r| ring::add_assign(&mut t[r], &s[a.l + r]));
    t
}
/// a + b, or a - b, modulo q.
pub fn sum_q(a: &[Poly], b: &[Poly], up: bool) -> Vec<Poly> {
    let step = if up { ring::add } else { ring::sub };
    a.iter().zip(b).map(|(x, y)| std::array::from_fn(|c| step(x[c], y[c]))).collect()
}
/// a + k b modulo m.
pub fn plus(a: &[Poly], k: i64, b: &[SignedPoly], m: i64) -> Vec<Poly> {
    let one =
        |x: u32, y: i32| (i64::from(x) + k.rem_euclid(m) * i64::from(y).rem_euclid(m)).rem_euclid(m) as u32;
    a.iter().zip(b).map(|(x, y)| std::array::from_fn(|c| one(x[c], y[c]))).collect()
}
pub fn signed(a: &[Poly]) -> Short {
    a.iter().map(|x| x.map(|v| v as i32)).collect()
}
/// The centred residues modulo p', lifted modulo q.
pub fn centred(a: &[Poly]) -> Vec<Poly> {
    let one =
        |v: u32| ring::from_signed(if i64::from(v) > PRIME / 2 { v as i32 - PRIME as i32 } else { v as i32 });
    a.iter().map(|x| x.map(one)).collect()
}
/// The inverse modulo p'.
pub fn inverse(a: i64) -> i64 {
    (0..20).rev().fold(1, |r, bit| {
        let square = r * r % PRIME;
        if (PRIME - 2) >> bit & 1 == 1 { square * a.rem_euclid(PRIME) % PRIME } else { square }
    })
}
/// The weight at x of the point of party i among the points of these parties, where party j has the point j + 1 and
/// usize::MAX stands for the point 0.
pub fn weight(set: &[usize], i: usize, x: i64) -> i64 {
    let factor = |j: usize| (x - j as i64 - 1).rem_euclid(PRIME) * inverse(i as i64 - j as i64) % PRIME;
    set.iter().filter(|&&j| j != i).fold(1, |w, &j| w * factor(j) % PRIME)
}
/// The value at 0 of the polynomial through the shares of a set, as a short vector modulo q if it is one.
pub fn joined(set: &[usize], share: impl Fn(usize) -> Vec<Poly>) -> Vec<Poly> {
    let add = |sum: Vec<Poly>, &i: &usize| plus(&sum, weight(set, i, 0), &signed(&share(i)), PRIME);
    centred(&set.iter().fold(vec![[0; 256]; 7], add))
}
fn ids(set: u64) -> Vec<usize> {
    (0..64).filter(|i| set >> i & 1 == 1).collect()
}
/// All sets of k among n parties, in order.
pub fn sets(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut all: Vec<_> = (0..1u64 << n).filter(|s| s.count_ones() as usize == k).map(ids).collect();
    all.sort();
    all
}
/// The parties in rising order.
pub fn ids_of(list: impl Iterator<Item = usize>) -> Vec<usize> {
    ids(list.map(|i| 1 << i).sum())
}
pub fn mask(set: &[usize]) -> u64 {
    set.iter().map(|i| 1 << i).sum()
}
/// A judge that is cheaper than a forgery: whether 2^13 t1 - A s1 is short, so that s1 is the first part of a key.
pub fn fits(pk: &[u8], s1: &[Poly]) -> bool {
    let set = attacks_earned::algebra::set_of(pk);
    let mut t = vec![[0; 256]; set.params().k];
    let rho = encode::pk_decode(set, pk, &mut t);
    t.iter_mut().for_each(|x| ring::scale(x, 1 << 13));
    let mut s = s1.iter().map(ring::centred).collect::<Short>();
    s.resize(s1.len() + t.len(), [0; 256]);
    sum_q(&t, &image(set, &rho, &s), false).iter().all(|x| ring::norm(x) < 1 << 15)
}

/// Runs the jobs on four threads, and gives their results in order.
pub fn spread<T: Send, R: Send>(jobs: Vec<T>, job: impl Fn(T) -> R + Sync) -> Vec<R> {
    let left = std::sync::Mutex::new(jobs.into_iter().enumerate());
    let next = || left.lock().unwrap().next();
    let mut out: Vec<_> = std::thread::scope(|s| {
        let part = || std::iter::from_fn(next).map(|(a, x)| (a, job(x))).collect::<Vec<_>>();
        let all: Vec<_> = (0..4).map(|_| s.spawn(part)).collect();
        all.into_iter().flat_map(|x| x.join().unwrap()).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}
