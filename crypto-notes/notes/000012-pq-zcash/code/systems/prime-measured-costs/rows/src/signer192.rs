//! The design's hash signer (192-bit values, 29,436 bytes): keys, signing, and the circuit that checks a signature in 1,663 calls.
//! A signature is held as words; each counter takes the high half of a word.
use crate::gadgets::*;
use crate::hash::{compress, compress64, IVW};
const START: u64 = 1 << 32;
const LAST: u64 = 10 << 32;

/// chains, digit sum, window, height and number of FORS trees, test bits
const V: usize = 77;
const D: usize = 84;
const WN: usize = 15;
const A: usize = 8;
const K: usize = 26;
const TEST: usize = 11;
const HS: [usize; 12] = [5, 5, 6, 5, 5, 6, 5, 5, 6, 5, 5, 6];
/// words of a signature
pub const WORDS: usize = 8 + K * 3 * (A + 1) + 12 * (1 + 3 * V) + 3 * 64;
/// the ledger identifier of the test chain
pub const LEDGER: &[u8; 32] = b"test chain                      ";
type Val = [u64; 3];

/// first chain of the window of row j
fn base(j: usize) -> usize {
    (V * (2 * j + 1) / (2 * D)).saturating_sub(7).min(V - WN)
}
pub fn id() -> Dg {
    let mut t = [0u8; 80 + D];
    t[..9].copy_from_slice(b"pq-sig192");
    t[16..48].copy_from_slice(LEDGER);
    for (i, x) in [V, WN, D, A, K, 12].into_iter().chain(HS).enumerate() {
        t[48 + i] = x as u8;
    }
    t[70..76].copy_from_slice(&[TEST as u8, 24, 39, 13, 4, 1]);
    for j in 0..D {
        t[80 + j] = base(j) as u8;
    }
    crate::base::words(blake3::hash(&t).as_bytes()).try_into().unwrap()
}
fn ad(s: u64, l: usize, r: usize) -> u64 {
    s + 16 * l as u64 + ((r as u64) << 14)
}
/// H(P, w) from the state k after the block that holds P and id
fn h(k: &Dg, w: &[u64]) -> Dg {
    w.chunks(8)
        .enumerate()
        .fold(*k, |s, (i, m)| compress(&s, &std::array::from_fn(|j| *m.get(j).unwrap_or(&0)), 0, lf(i, w.len())))
}
fn h3(k: &Dg, w: &[u64]) -> Val {
    h(k, w)[..3].try_into().unwrap()
}
/// n words of the PRF, from output block t on
fn prf(k: &Dg, w: &[u64], t: u64, n: usize) -> Vec<u64> {
    let mut x = [0; 9];
    x[..w.len()].copy_from_slice(w);
    x[8] = 1;
    let mut r = blake3::Hasher::new_keyed(bytes(k)[..].try_into().unwrap()).update(&bytes(&x)).finalize_xof();
    r.set_position(64 * t);
    let mut o = vec![0; 8 * n];
    r.fill(&mut o);
    crate::base::words(&o)
}
fn step(k: &Dg, al: u64, l: usize, p: usize, i: usize, x: &Val) -> Val {
    let t = tag(i);
    h3(k, &[al, ad(1, l, p), x[0], x[1], x[2], t[0], t[1]])
}
fn tag(i: usize) -> [u64; 2] {
    [(1u128 << i) as u64, (1u128 << i >> 64) as u64]
}
/// the 77 digits, if the slack digit is in range
fn digits(y: &[u64]) -> Option<Vec<usize>> {
    let mut a: Vec<usize> = (0..64)
        .map(|i| (y[0] >> i & 1) + 2 * (y[1] >> i & 1))
        .chain((0..12).map(|i| (y[2] >> i & 1) + 2 * (y[2] >> (12 + i) & 1)))
        .map(|x| x as usize)
        .collect();
    a.push(D.checked_sub(a.iter().sum()).filter(|s| *s < 4)?);
    Some(a)
}
/// every chain's last step lies in the window of its row
fn fits(a: &[usize]) -> bool {
    let mut s = 0;
    a.iter().enumerate().all(|(i, x)| {
        s += x;
        *x == 0 || (base(s - 1)..base(s - 1) + WN).contains(&i)
    })
}
fn field(d: &[u64], lo: usize, n: usize) -> usize {
    (0..n).map(|i| ((d[1 + (lo + i) / 64] >> ((lo + i) % 64) & 1) as usize) << i).sum()
}
/// the path from leaf at to the top pair, and that pair
fn climb(mut t: Vec<Val>, mut at: usize, node: impl Fn(usize, usize, &[u64]) -> Val) -> (Vec<u64>, Vec<u64>) {
    let mut path = vec![];
    for j in 1.. {
        path.extend(t[at ^ 1]);
        if t.len() == 2 {
            break;
        }
        t = t.chunks(2).enumerate().map(|(c, p)| node(j, c, &p.concat())).collect();
        at /= 2;
    }
    (path, t.concat())
}
pub struct Key {
    k1: Dg,
    k2: Dg,
    p: Dg,
    k: Dg,
    pub vk: Dg,
}
impl Key {
    pub fn new(seed: &Dg) -> Key {
        let id = id();
        let o = prf(seed, &[&[0, 11, 0, 0][..], &id].concat(), 0, 8);
        let p: Dg = prf(seed, &[&[0, ad(11, 0, 1), 0, 0][..], &id].concat(), 0, 4).try_into().unwrap();
        let k = compress(&IVW, &[p, id].concat().try_into().unwrap(), 0, 64 | START);
        let mut y = Key { k1: o[..4].try_into().unwrap(), k2: o[4..].try_into().unwrap(), p, k, vk: Z };
        y.vk = h(&k, &[&[0, ad(3, 0, HS[0])][..], &y.tree(0, 0).1].concat());
        y
    }
    fn secrets(&self, al: u64, l: usize) -> Vec<Val> {
        prf(&self.k1, &[al, ad(9, l, 0)], 0, 3 * V).chunks(3).map(|x| x.try_into().unwrap()).collect()
    }
    /// the tree of layer l that holds the one-time key al
    fn tree(&self, l: usize, al: u64) -> (Vec<u64>, Vec<u64>) {
        let b = al >> HS[l] << HS[l];
        let leaf = |a: u64| {
            let e: Vec<u64> = self
                .secrets(a, l)
                .iter()
                .enumerate()
                .flat_map(|(i, x)| (0..3).rev().fold(*x, |x, p| step(&self.k, a, l, p, i, &x)))
                .collect();
            let f = h3(&self.k, &[&[a, ad(2, l, 0)], &e[..117]].concat());
            h3(&self.k, &[&[a, ad(2, l, 1)], &f[..], &e[117..]].concat())
        };
        climb((b..b + (1 << HS[l])).map(leaf).collect(), (al - b) as usize, |j, c, p| {
            h3(&self.k, &[&[(b >> j) + c as u64, ad(3, l, j)], p].concat())
        })
    }
    pub fn sign(&self, m: &Dg) -> Vec<u64> {
        self.sign_as(m, true, [0; 2])
    }
    /// For tests: the digest fails the test bits unless pass is set, and low goes into the low half of the counter words, the message's and the layers'.
    pub fn sign_as(&self, m: &Dg, pass: bool, low: [u64; 2]) -> Vec<u64> {
        let mut r = vec![];
        let (t, d) = (0..1u64 << 24)
            .find_map(|t| {
                if t % 256 == 0 {
                    r = prf(&self.k2, &[&[0, 12, 0, 0][..], m].concat(), t / 256, 3);
                }
                let a = 8 ^ low[0] ^ t % 256 << 32;
                let d = compress64(&self.k, &[r[0], a, r[1], r[2], m[0], m[1], m[2], m[3]], 0, 64 | LAST).concat();
                ((field(&d, A * K, TEST) == 0) == pass).then_some((t, d))
            })
            .unwrap();
        let (mut o, mut pairs, ix) = ([&self.p[..], &r, &[low[0] ^ t % 256 << 32]].concat(), vec![], d[0]);
        for i in 0..K {
            let (j, x) = (field(&d, A * i, A), prf(&self.k1, &[ix, ad(10, 0, 1024 * i)], 0, 768));
            let t = x.chunks(3).enumerate().map(|(n, s)| h3(&self.k, &[ix, ad(5, 0, 1024 * i + n), s[0], s[1], s[2]])).collect();
            let (path, pair) = climb(t, j, |h, c, p| h3(&self.k, &[&[ix, ad(6, h, 1024 * i + c)], p].concat()));
            o.extend([&x[3 * j..3 * j + 3], &path].concat());
            pairs.extend(pair);
        }
        let mut pair: Vec<u64> =
            pairs.chunks(78).enumerate().flat_map(|(r, p)| h3(&self.k, &[&[ix, ad(7, 0, r)], p].concat())).collect();
        let mut al = ix;
        for l in (0..12).rev() {
            let (g, a) = (0..1u64 << 24)
                .find_map(|g| {
                    digits(&h(&self.k, &[&[al, ad(4, l, 0) ^ low[1] ^ g << 32], &pair[..]].concat()))
                        .filter(|a| fits(a))
                        .map(|a| (g, a))
                })
                .unwrap();
            o.push(low[1] ^ g << 32);
            o.extend(
                self.secrets(al, l)
                    .iter()
                    .enumerate()
                    .flat_map(|(i, x)| (a[i]..3).rev().fold(*x, |x, p| step(&self.k, al, l, p, i, &x))),
            );
            let t = self.tree(l, al);
            o.extend(t.0);
            pair = t.1;
            al >>= HS[l];
        }
        o
    }
}

/// A hash from the state k, in circuit: message wires and digest.
fn hc(c: &mut Cx, k: &Dv, a: &[A]) -> (Vec<Kv>, Dv) {
    let v = ins(a);
    let (n, mut it, mut o, mut s) = (v.len(), v.into_iter(), vec![], k.clone());
    for i in 0..n.div_ceil(8) {
        let (l, q) = (c.ck(lf(i, n)), s.clone());
        let r = c.compress(
            &Kv::default(),
            &l,
            &std::array::from_fn(|j| if j < 4 { In::Wire(&q[j]) } else { it.next().unwrap_or(In::Zero) }),
            None,
        );
        o.extend_from_slice(&r.0[4..]);
        s = r.1;
    }
    (o, s)
}
/// A pair that is still to be hashed: x is its right member if b, else its left one.
struct Pair {
    x: Vec<Kv>,
    b: Kv,
    w: Vec<u64>,
}
impl Pair {
    fn new(x: &[Kv], b: &Kv, sib: &[u64]) -> Pair {
        let v = vals(&x[..3]);
        Pair { x: x[..3].to_vec(), b: b.clone(), w: if b.v() == 1 { [&sib[..3], &v].concat() } else { [&v, &sib[..3]].concat() } }
    }
    /// the six words to hash, and the place that ties them
    #[track_caller]
    fn words(&self) -> (Vec<u64>, Place) {
        (lies_at(place(), &self.w), place())
    }
    /// p, the six words that were hashed, holds x on its side
    fn tie(&self, at: Place, c: &mut Cx, p: &[Kv]) {
        here_at(at, c, |c| c.enforce(self.b.f(), &pk3(&xor(&p[..3], &p[3..6])), &pk3(&xor(&p[..3], &self.x))));
    }
}
fn andc(c: &mut Cx, x: &Kv, m: u64) -> Kv {
    let m = c.ck(m);
    c.and(x, &m)
}
/// the low n bits of a word whose other bits are zero
#[track_caller]
fn bits(c: &mut Cx, w: &Kv, n: usize) -> Vec<Kv> {
    let b: Vec<Kv> = (0..n).map(|i| c.flag(w.v() >> i & 1 == 1)).collect();
    let mut s = Kv::default();
    for (i, x) in b.iter().enumerate() {
        s.acc_bit(x, 1 << i);
    }
    c.same(&s, w);
    b
}
/// adds neighbouring fields of width sh; mk masks the lower ones
fn fold(c: &mut Cx, x: &Kv, mk: u64, sh: u32) -> Kv {
    let lo = andc(c, x, mk);
    let hi = x.xor(&lo).scale(kinv(1 << sh));
    add(c, &lo, &hi)
}
/// The 84 rows of one layer (Lemma 5' of the signer's page). Returns the digest of the leaf.
fn rows(c: &mut Cx, k: &Dv, al: &Kv, l: usize, y: &Dv, g: &[u64]) -> Dv {
    let (kv, z) = (val(k), Kv::default());
    let a = digits(&vals(y)).unwrap_or(vec![0; V]);
    // the steps in order, chain by chain: chain, place, choice among the 15 ends and the next row, input
    let (mut plan, mut ends) = (vec![], vec![]);
    for i in 0..V {
        let mut v: Val = g[3 * i..3 * i + 3].try_into().unwrap();
        for p in (0..a[i]).rev() {
            plan.push((i, p, if p > 0 { 15 } else { i.wrapping_sub(base(plan.len())) & 15 }, v));
            v = step(&kv, al.v(), l, p, i, &v);
        }
        ends.extend(v);
    }
    plan.resize(D, (0, 0, 0, [0; 3]));
    let at = place(); // the output of each row
    let ends = lies_at(at, &ends);
    let (a0, a1) = (c.ck(ad(2, l, 0)), c.ck(ad(2, l, 1)));
    let (e0, f) = hc(c, k, &[W(&[al.clone(), a0]), N(&ends[..117])]);
    let (e1, leaf) = hc(c, k, &[W(&[al.clone(), a1]), W(&f[..3]), N(&ends[117..])]);
    let en: Vec<Fv> = e0[2..119].chunks(3).chain(e1[5..119].chunks(3)).map(pk3).collect();
    // low and high bits of the digits, in two words each; the prover gives the slack digit
    let (s0, s1) = (c.flag(a[76] & 1 == 1), c.flag(a[76] > 1));
    let (lo, hi) = (andc(c, &y[2], 0xfff), andc(c, &y[2], 0xfff000));
    let (y0, y1) = ([y[0].clone(), lo.xor(&s0.scale(1 << 12))], [y[1].clone(), hi.scale(kinv(1 << 12)).xor(&s1.scale(1 << 12))]);
    let both = [c.and(&y0[0], &y1[0]), c.and(&y0[1], &y1[1])];
    // digit sum
    let mut t = [y0[0].clone(), y1[0].clone(), y0[1].xor(&y1[1].scale(1 << 16 | 1 << 32))];
    for x in &mut t {
        *x = fold(c, x, !0 / 3, 1);
        *x = fold(c, x, !0 / 5, 2);
    }
    let u = add(c, &t[0], &t[1].scale(2));
    let (u, v) = (fold(c, &u, !0 / 17, 4), fold(c, &t[2], !0 / 17, 4));
    let mut u = add(c, &u, &v);
    for (mk, sh) in [(!0 / 257, 8), (!0 / 65537, 16), (!0 >> 32, 32)] {
        u = fold(c, &u, mk, sh);
    }
    let d = c.ck(D as u64);
    c.same(&u, &d);
    let pk = |a: &Kv, b: &Kv, c: &Kv| Fv::pack(&[a.clone(), b.clone(), c.clone()]);
    let (mut next, mut cover): (Option<(Fv, Fv, Kv)>, [Vec<(Fv, Fv)>; 2]) = (None, Default::default());
    for j in (0..D).rev() {
        let w = plan[j];
        // u: place 1, t: place 2
        let (u, t) = (c.word((w.1 == 1) as u64), c.word((w.1 == 2) as u64));
        let a = c.ck(ad(1, l, 0)).xor(&u.scale(1 << 14)).xor(&t.scale(1 << 15));
        let (i, o) = hc(c, k, &[W(&[al.clone(), a]), N(&w.3), N(&tag(w.0))]);
        // four bits choose among 16; m are the monomials in the first three
        let bit = |n: usize| (w.2 >> n & 1) as u64;
        let b = [c.word(bit(0)), c.word(bit(1)), c.flag(bit(2) == 1), c.word(bit(3))];
        let (m01, m02, m12, m7, ut) = (
            c.word(bit(0) & bit(1)),
            c.word(bit(0) & bit(2)),
            c.word(bit(1) & bit(2)),
            c.word(bit(0) & bit(1) & bit(2)),
            u.xor(&t),
        );
        c.must(b[0].f(), &pk(&b[0], &b[1], &b[2]), &pk(&b[0], &m01, &m02));
        c.must(b[1].f(), &pk(&b[1], &b[2], &m02), &pk(&b[1], &m12, &m7));
        c.must(b[3].f(), &pk(&b[3], &m7, &z), &pk(&b[3], &ut, &z));
        let (nv, ntag, nt) = next.take().unwrap_or_else(|| {
            c.same(&ut, &z);
            Default::default()
        });
        c.must(u.f(), &pk(&u, &t, &nt), &pk(&u, &z, &z));
        let one = c.ck(1);
        let m = [&one, &b[0], &b[1], &m01, &b[2], &m02, &m12, &m7];
        let under = |n: usize| (0..8).filter(move |x| x & !n == 0);
        // the output is the chosen end, or the next row's input
        let op = |n: usize| if n == 15 { &nv } else { &en[base(j) + n] };
        let sum =
            |n: usize, hi: bool| under(n).fold(Fv::default(), |r, x| if hi { r.add(op(x)).add(op(x + 8)) } else { r.add(op(x)) });
        let (lo, hi): (Vec<Fv>, Vec<Fv>) = (0..8).map(|n| (sum(n, false), sum(n, true))).unzip();
        let dv = c.dot((1..8).map(|n| (m[n].f(), &hi[n])), &hi[0]);
        let mut p: Vec<(&Fv, &Fv)> = (1..8).map(|n| (m[n].f(), &lo[n])).collect();
        p.push((b[3].f(), &dv));
        here_at(at, c, |c| c.dot_is(&p, &pk3(&o[..3]).add(&lo[0])));
        // and so is the tag; the tags of ends are constants
        let tg = |n: usize| if n == 15 { F::ZERO } else { F([tag(base(j) + n)[0], tag(base(j) + n)[1], 0]) };
        let lin = |hi: bool| {
            (0..8).fold(Fv::default(), |r, n| {
                r.add(&m[n].f().scale(under(n).fold(F::ZERO, |s, x| if hi { s + tg(x) + tg(x + 8) } else { s + tg(x) })))
            })
        };
        let mine = pk3(&i[5..7]);
        c.must_sum(&[(b[3].f(), &lin(true)), (ut.f(), &ntag)], &mine.add(&lin(false)));
        for h in 0..2 {
            cover[h].push((i[5 + h].f().clone(), pk(&not(c, &ut), &u, &t)));
        }
        next = Some((pk3(&i[2..5]), mine, t));
    }
    // the tags at places 0, 1, 2 are the chains whose digits exceed 0, 1, 2
    for h in 0..2 {
        let w = pk(&y0[h].xor(&y1[h]).xor(&both[h]), &y1[h], &both[h]);
        let w = c.dot(cover[h][..80].iter().map(|x| (&x.0, &x.1)), &w);
        c.must_sum(&cover[h][80..].iter().map(|x| (&x.0, &x.1)).collect::<Vec<_>>(), &w);
    }
    leaf
}
/// The signature g on m passes under the key vk.
pub fn verify_in(c: &mut Cx, vk: &[Kv], m: &Dv, g: &[u64]) {
    let mut g = g.to_vec();
    g.resize(WORDS, 0);
    let (z, half) = (Kv::default(), kinv(2));
    let (s, id, l) = (c.cd(&IVW), c.cd(&id()), c.ck(64 | START));
    let k = c
        .compress(
            &z,
            &l,
            &std::array::from_fn(|j| {
                if j < 4 {
                    In::Wire(&s[j])
                } else if j < 8 {
                    In::New(g[j - 4])
                } else {
                    In::Wire(&id[j - 8])
                }
            }),
            None,
        )
        .1;
    // an address word with a counter in its high half
    #[track_caller]
    fn counter(c: &mut Cx, w: &Kv, a: u64) {
        let (x, a) = (andc(c, w, !0 >> 32), c.ck(a));
        c.same(&x, &a)
    }
    let r = [g[4], 8 ^ g[7], g[5], g[6]].map(|x| c.word(x));
    counter(c, &r[1], 8);
    let d = c.compress64(&z, 64 | LAST, &std::array::from_fn(|j| In::Wire(&[&k, &r, m][j / 4][j % 4]))).1;
    let ib = bits(c, &d[0], 64);
    let last = andc(c, &d[4], (1 << (A * K + TEST - 192)) - 1);
    let fb = [bits(c, &d[1], 64), bits(c, &d[2], 64), bits(c, &d[3], 64), bits(c, &last, A * K - 192)].concat();
    let (mut p, mut pairs) = (8, vec![]);
    for i in 0..K {
        let b = &fb[A * i..A * i + A];
        let at = |c: &Cx, s, h: usize| {
            let mut x = c.ck(ad(s, h, 1024 * i));
            for e in h..A {
                x.acc_bit(&b[e], 1 << (14 + e - h))
            }
            [d[0].clone(), x]
        };
        let a = at(c, 5, 0);
        let mut x = hc(c, &k, &[W(&a), N(&g[p..p + 3])]).1;
        for h in 1..A {
            let (q, a) = (Pair::new(&x, &b[h - 1], &g[p + 3 * h..]), at(c, 6, h));
            let (w, at) = q.words();
            let r = hc(c, &k, &[W(&a), N(&w)]);
            q.tie(at, c, &r.0[2..]);
            x = r.1;
        }
        pairs.push(Pair::new(&x, &b[A - 1], &g[p + 3 * A..]));
        p += 3 * (A + 1);
    }
    let mut top = vec![];
    for (r, q) in pairs.chunks(13).enumerate() {
        let a = [d[0].clone(), c.ck(ad(7, 0, r))];
        let v: Vec<_> = q.iter().map(|x| x.words()).collect();
        let (w, o) = hc(c, &k, &[W(&a), N(&v.iter().flat_map(|x| x.0.clone()).collect::<Vec<_>>())]);
        for (x, w) in q.iter().zip(w[2..].chunks(6)) {
            x.tie(v[0].1, c, w);
        }
        top.extend_from_slice(&o[..3]);
    }
    let (mut al, mut below, mut used): (Kv, Option<Pair>, usize) = (d[0].clone(), None, 0);
    for l in (0..12).rev() {
        let a = [ad(4, l, 0) ^ g[p]];
        let (w, y) = match &below {
            None => hc(c, &k, &[W(&[al.clone()]), N(&a), W(&top)]),
            Some(q) => {
                let (v, at) = q.words();
                let r = hc(c, &k, &[W(&[al.clone()]), N(&a), N(&v)]);
                q.tie(at, c, &r.0[2..]);
                r
            }
        };
        counter(c, &w[1], ad(4, l, 0));
        al = w[0].clone();
        let mut x = rows(c, &k, &al, l, &y, &g[p + 1..]);
        p += 1 + 3 * V;
        for j in 1..=HS[l] {
            let q = Pair::new(&x, &ib[used], &g[p..]);
            al = al.xor(&ib[used]).scale(half);
            (p, used) = (p + 3, used + 1);
            if j == HS[l] {
                below = Some(q);
                break;
            }
            let a = [al, c.ck(ad(3, l, j))];
            let (w, at) = q.words();
            let r = hc(c, &k, &[W(&a), N(&w)]);
            q.tie(at, c, &r.0[2..]);
            (al, x) = (r.0[0].clone(), r.1);
        }
    }
    let (q, a) = (below.unwrap(), [z, c.ck(ad(3, 0, HS[0]))]);
    let (w, at) = q.words();
    let r = hc(c, &k, &[W(&a), N(&w)]);
    q.tie(at, c, &r.0[2..]);
    c.same4(&r.1, &dv(vk));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{circuits::small_shape, matrix::Mat, step::*};
    #[derive(Clone, Default)]
    struct Wt(Dg, Dg, Vec<u64>);
    /// The key and message of the mode flips of signer.c, whose key and signature have these digests.
    #[test]
    fn same_as_c() {
        let k = Key::new(&[0x243f6a8885a308d3, 0x13198a2e03707344, 0xa4093822299f31d0, 0x082efa98ec4e6c89]);
        let s = k.sign(&[1, 2, 3, 4]);
        assert_eq!(s.len(), WORDS);
        assert_eq!(
            blake3::hash(&bytes(&[&k.vk[..], &s].concat())).to_hex().as_str(),
            "c7dc8041a640499dd96e7cc4f8f7e3602c047cb35d22717ac7a7eb5af3596a36"
        );
    }
    /// Honest signatures pass in 1,663 calls; a change to any word of signature, key or message fails when run, and one word in eight is also checked on the matrices.
    #[test]
    fn circuit() {
        let app = mk(|c, _, w: &Wt| {
            let (k, m) = (c.digest(&w.0), c.digest(&w.1));
            verify_in(c, &k, &m, &w.2);
            m
        });
        let mat = Mat::new(&Spec { name: "sig", id: 1, shape: small_shape(), slots: vec![], par: None, app: app.clone() });
        let run = |w: &Wt| {
            let mut c = Cx::native();
            app(&mut c, &[], w);
            (c.ok, c.n.hash)
        };
        for seed in 0..8 {
            let (k, m) = (Key::new(&nw(seed)), [seed, 7, 8, 9]);
            let w = Wt(k.vk, m, k.sign(&m));
            assert!(run(&w) == (true, 1663) && mat.holds(&[], &w));
            for i in (seed as usize..WORDS + 8).step_by(8) {
                let mut v = w.clone();
                *v.2.iter_mut().chain(&mut v.0).chain(&mut v.1).nth(i).unwrap() ^= 1 << (i * 7 % 64);
                assert!(!run(&v).0 && (i % 64 > 7 || !mat.holds(&[], &v)), "word {i}");
            }
        }
    }
}
