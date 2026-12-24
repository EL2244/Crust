//! The circuit ml, which verifies one ML-DSA-87 signature under a hidden key, in forms Y and X.
pub mod column;
pub mod expand;
pub mod hash;

use mldsa::native::{self, Key, Sg, P, Q, S87};
use mldsa::ring::{inp, put, V};
use mldsa::Gad;
use prover::circuit::{Cx, Kv, Shape};
use prover::hash::Dg;
use prover::region::Region;
use std::sync::Arc;

pub const CTX: &[u8; 6] = b"pq-ml\x04";
pub const ID: u64 = 12;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Form {
    Y,
    X,
}

/// What form X adds to the region Q.
struct Expansion {
    rho: u32,
    t1: Vec<Vec<V>>,
    /// the words k of Lemma D, four for each entry of the matrix
    k: u32,
    column: column::Column,
}

pub struct Ml {
    pub form: Form,
    pub q: Gad,
    pub region: Arc<Region>,
    x: Option<Expansion>,
    /// name, words and bit constraints of each part of the region
    pub parts: Vec<(&'static str, usize, usize)>,
}

fn cx_word() -> u64 {
    u64::from_le_bytes([&[0, 6], &CTX[..]].concat().try_into().unwrap())
}

impl Ml {
    pub fn new(form: Form, shape: &Shape) -> Ml {
        let mut q = Gad::new(S87, 6, false);
        let mut r = std::mem::take(&mut q.r);
        let mut parts = q.parts.clone();
        let x = (form == Form::X).then(|| Ml::expansion(&q, &mut r, &mut parts));
        r.place(shape);
        Ml { form, q, region: Arc::new(r), x, parts }
    }

    fn expansion(q: &Gad, r: &mut Region, parts: &mut Vec<(&'static str, usize, usize)>) -> Expansion {
        let mut at = (r.io.len(), r.rows.len());
        let mut mark = |r: &Region, name| {
            parts.push((name, r.io.len() - at.0, r.rows.len() - at.1));
            at = (r.io.len(), r.rows.len());
        };
        let first = |v: &Vec<V>| -> [u32; 4] { std::array::from_fn(|u| v[u].w) };
        for w in &q.hashed()[8..] {
            r.io[*w as usize] = false;
        }
        let rho = r.io.len() as u32;
        let k = rho + 4;
        for _ in 0..4 + 4 * 56 {
            r.word(false);
        }
        let t1: Vec<Vec<V>> = (0..8).map(|_| inp(r, 10, false, 0)).collect();
        let planes: Vec<[u32; 4]> = t1.iter().map(first).collect();
        mark(r, "key inputs");
        expand::key_hash(r, rho, &planes, q.tr);
        mark(r, "key hash (T)");
        let streams: Vec<Vec<u32>> = (0..56).map(|n| expand::stream(r, rho, n / 7, n % 7)).collect();
        mark(r, "candidates (A)");
        let a: Vec<_> = streams.iter().map(|s| r.seg(30, |r| expand::rej_ntt_poly(r, s))).collect();
        mark(r, "rejection (J)");
        for n in 0..56 {
            for u in 0..4 {
                let a: Vec<u32> = a[n].iter().map(|p| p[u]).collect();
                let x = q.key[8 * (n / 7) + n % 7][u].w;
                r.seg(31 + n as u32 % 7, |r| expand::compare(r, &a, x, masks(q)[n % 7], k + (4 * n + u) as u32));
            }
        }
        mark(r, "comparison (D)");
        let last: Vec<[u32; 4]> = (0..8).map(|i| first(&q.key[8 * i + 7])).collect();
        let column = column::Column::new(r, &planes, &last, masks(q)[7]);
        mark(r, "last column (R)");
        Expansion { rho, t1, k, column }
    }

    /// Exp(pk), as 64 lists of entries in the order of the words.
    pub fn exp(&self, pk: &[u8]) -> Vec<P> {
        self.q.export(&native::key(&S87, pk))
    }

    /// What the entries read as, with tr.
    pub fn reading(&self, tr: &[u8], e: &[P]) -> Key {
        let n = masks(&self.q);
        let read = |i: usize, j: usize| {
            (0..256).map(|c| ((e[8 * i + j][64 * (c % 4) + c / 4] ^ n[j]) - n[j]).rem_euclid(Q)).collect()
        };
        Key { a: (0..8).map(|i| (0..8).map(|j| read(i, j)).collect()).collect(), tr: tr.to_vec() }
    }

    /// The input words of the region, for any tr and E. The key itself is used in form X only.
    pub fn inputs(&self, pk: &[u8], tr: &[u8], e: &[P], y: &Dg, sig: &Sg) -> Option<Vec<u64>> {
        let (q, key) = (&self.q, self.reading(tr, e));
        let mut w = q.blank();
        w[q.usew() as usize] = cx_word();
        q.put_key(&mut w, &key);
        let mut w = q.wit(&w, &key, y, sig)?;
        if q.export(&key) != e {
            let c = native::ball(S87.tau, &native::h(&sig.ct, 272))?.0;
            let r = native::wapprox(&key, &sig.z, &c);
            let v: Vec<P> = (0..8).map(|i| (0..256).map(|j| native::vrep(sig.h[i][j], r[i][j])).collect()).collect();
            q.x.as_ref().unwrap().fill(&mut w, &[&sig.z[..], &[c]].concat(), &v, e);
        }
        w.resize(self.region.io.len(), 0);
        if let Some(x) = &self.x {
            w[x.rho as usize..][..4].copy_from_slice(&hash::words(&pk[..32]));
            for (v, t) in x.t1.iter().zip(pk[32..].chunks(320)) {
                put(&mut w, v, &native::unpack(t, 10));
            }
            let (a, n) = (native::expand_a(&S87, &pk[..32]), masks(q));
            for i in 0..56 * 256 {
                let (row, col, p) = (i / 256 / 7, i / 256 % 7, i % 256);
                let k = e[8 * row + col][p] ^ n[col] != a[row][col][4 * (p % 64) + p / 64] + n[col] % Q;
                w[x.k as usize + i / 64] |= (k as u64) << (i % 64);
            }
            x.column.fill(&mut w);
        }
        Some(w)
    }

    /// The input words for a key and an encoded signature (Lemmas KC and KXC).
    pub fn honest(&self, pk: &[u8], y: &Dg, sig: &[u8]) -> Option<Vec<u64>> {
        self.inputs(pk, &native::h(pk, 64), &self.exp(pk), y, &native::sig_decode(&S87, sig)?)
    }

    /// One word of each kind of input that form X adds: rho, k and t1.
    pub fn key_inputs(&self) -> Vec<u32> {
        self.x.as_ref().map_or(vec![], |x| vec![x.rho, x.k + 100, x.t1[3][2].w + 4])
    }

    /// Fills the derived words, and tells whether all constraints of the region hold.
    pub fn holds(&self, w: &mut [u64]) -> bool {
        self.region.check(w)
    }

    /// The signature that a solution gives (Lemma KF). The region computes c~ from w1, and so do we.
    pub fn signature(&self, w: &[u64]) -> Option<Vec<u8>> {
        let q = &self.q;
        let read = |v: &Vec<V>, bits: u32, off: i64| -> P {
            (0..256)
                .map(|p| {
                    (0..bits).map(|b| ((w[(v[p / 64].w + b) as usize] >> (p % 64) & 1) as i64) << b).sum::<i64>() - off
                })
                .collect()
        };
        let v: Vec<P> = q.v.iter().map(|v| read(v, 24, 1 << 23)).collect();
        let mu = native::mu(&hash::bytes(&w[q.tr as usize..][..8]), CTX, &hash::bytes(&w[q.msg as usize..][..4]));
        let w1: P = v.concat().iter().map(|x| x & 15).collect();
        let ct = native::h(&[mu, native::pack(&w1, 4)].concat(), 64);
        let h = v.iter().map(|p| p.iter().map(|x| x.abs() > Q / 2).collect()).collect();
        native::sig_encode(&S87, &Sg { ct, z: q.z.iter().map(|z| read(z, 20, 1 << 19)).collect(), h })
    }

    /// The key digest of the words that the region holds.
    pub fn kd(&self, w: &[u64]) -> Dg {
        let words: Vec<u64> = self.q.hashed().iter().map(|i| w[*i as usize]).collect();
        if self.form == Form::X { hash::h(hash::KX, &words[..8]) } else { hash::h(hash::KY, &words) }
    }

    /// The whole circuit: the region, the glue, the three hashes and the header. Returns the output u.
    pub fn build(&self, c: &mut Cx, w: &[u64], salt: &Dg, registry: &Dg) -> Dg {
        let q = &self.q;
        let kv = c.region(&self.region, w);
        let at = |i: u32| kv[i as usize].clone();
        let cx = c.ck(cx_word());
        c.eqk(&at(q.usew()), &cx);
        let key: Vec<Kv> =
            q.hashed().into_iter().take(if self.form == Form::X { 8 } else { usize::MAX }).map(at).collect();
        let kd = hash::h_in(c, if self.form == Form::X { hash::KX } else { hash::KY }, &key);
        let salt = c.digest(salt);
        let lw = hash::h_in(c, hash::KZ, &[salt, kd].concat());
        let y: Vec<Kv> = (0..4).map(|i| at(q.msg + i)).collect();
        let u = hash::h_in(c, hash::OUT, &[&lw[..], &y].concat());
        let (id, rank, registry) = (c.ck(ID), c.ck(0), c.digest(registry));
        let hd = hash::header_in(c, &[&[id.clone(), rank][..], &registry, &u].concat());
        for i in 0..4 {
            c.public(1 + i, &hd[i]);
        }
        c.public(5, &id);
        std::array::from_fn(|i| u[i].v())
    }
}

/// The masks N_0, ..., N_7.
pub fn masks(q: &Gad) -> Vec<i64> {
    q.x.as_ref().unwrap().key[0].iter().map(|k| k.1).collect()
}

/// Tables of 208 words a block, with no masks, and 132 bits in each round.
pub fn shape(form: Form) -> Shape {
    Shape::parse(match form {
        Form::Y => "10,52,1,0,0,0,251,6,11,51,14,4,11,30,14@40",
        Form::X => "11,52,1,0,0,0,338,6,11,55,14,4,11,32,14@41",
    })
}
