//! The circuit ml on the recursive design's prover: the region, the glue, three hashes and a header without accumulator.
use crate::{column, expand};
use ledger::net::{tag, Net};
use mldsa::native::{self, P, Q, S87};
use mldsa::ring::{inp, put, V};
use mldsa::Gad;
use prover::cx::*;
use prover::hash::*;
use prover::region::Region;
use prover::shape::{Shape, Variant};
use std::sync::Arc;

pub const CTX: &[u8; 6] = b"pq-ml\x04";
pub const ID: u64 = 12;
pub const KX: u64 = 1090;
pub const KY: u64 = 1091;
pub const KZ: u64 = 1092;
pub const PK_BYTES: usize = 2592;
pub const SIG_BYTES: usize = 4627;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Form {
    Y,
    X,
}

/// What form X adds to the region Q.
struct Expansion {
    rho: u32,
    t1: Vec<Vec<V>>,
    /// the words k of Lemma D in stock-signer-row-lemmas, four for each entry of the matrix
    k: u32,
    column: column::Column,
}

pub struct Ml {
    pub form: Form,
    pub q: Gad,
    pub region: Arc<Region>,
    x: Option<Expansion>,
}

/// The word that precedes the message in pure mode.
pub fn cx_word(ctx: &[u8; 6]) -> u64 {
    u64::from_le_bytes([&[0, 6], &ctx[..]].concat().try_into().unwrap())
}
/// The masks N_0, ..., N_7.
fn masks(q: &Gad) -> Vec<i64> {
    q.x.as_ref().unwrap().key[0].iter().map(|k| k.1).collect()
}

impl Ml {
    pub fn new(form: Form) -> Ml {
        let mut q = Gad::new(S87, 6, false);
        let mut r = std::mem::take(&mut q.r);
        let x = (form == Form::X).then(|| Ml::expansion(&q, &mut r));
        r.place(208, 1);
        Ml { form, q, region: Arc::new(r), x }
    }

    fn expansion(q: &Gad, r: &mut Region) -> Expansion {
        let first = |v: &Vec<V>| -> [u32; 4] { std::array::from_fn(|u| v[u].w) };
        q.hashed()[8..].iter().for_each(|w| r.io[*w as usize] = false);
        let rho = r.io.len() as u32;
        let k = rho + 4;
        for _ in 0..4 + 4 * 56 {
            r.word(false);
        }
        let t1: Vec<Vec<V>> = (0..8).map(|_| inp(r, 10, false, 0)).collect();
        let planes: Vec<[u32; 4]> = t1.iter().map(first).collect();
        expand::key_hash(r, rho, &planes, q.tr);
        let streams: Vec<Vec<u32>> = (0..56).map(|n| expand::stream(r, rho, n / 7, n % 7)).collect();
        let a: Vec<_> = streams.iter().map(|s| r.seg(30, |r| expand::rej_ntt_poly(r, s))).collect();
        for n in 0..56 {
            for u in 0..4 {
                let a: Vec<u32> = a[n].iter().map(|p| p[u]).collect();
                let x = q.key[8 * (n / 7) + n % 7][u].w;
                r.seg(31 + n as u32 % 7, |r| expand::compare(r, &a, x, masks(q)[n % 7], k + (4 * n + u) as u32));
            }
        }
        let last: Vec<[u32; 4]> = (0..8).map(|i| first(&q.key[8 * i + 7])).collect();
        let column = column::Column::new(r, &planes, &last, masks(q)[7]);
        Expansion { rho, t1, k, column }
    }

    /// shapes.py computes the bits of their rounds.
    pub fn shape(&self, v: Variant) -> Shape {
        let w: &[u64] = match (self.form, v) {
            (Form::Y, Variant::Seeded) => &[10, 52, 1, 2, 0, 1, 8 << 32 | 252, 2, 6, 11, 50, 16, 4, 10, 21, 14, 39, 438, 2],
            (Form::X, Variant::Seeded) => &[11, 52, 1, 2, 0, 1, 9 << 32 | 336, 2, 6, 12, 46, 16, 4, 10, 22, 14, 49, 547, 4],
            (Form::Y, Variant::CubeRoot) => &[10, 52, 1, 0, 0, 1, 8 << 32 | 252, 2, 6, 9, 99, 12, 4, 8, 60, 14],
            (Form::X, Variant::CubeRoot) => &[11, 52, 1, 0, 0, 1, 9 << 32 | 332, 2, 6, 9, 105, 16, 4, 10, 49, 14],
            _ => panic!("no shape of ml for this variant"),
        };
        Shape { ring: Some(self.region.ring(0, 0)), ..Shape::from_words(w) }
    }

    /// The words of the region that hold tr and the expanded key.
    fn keyed(&self, pk: &[u8]) -> (native::Key, Vec<u64>) {
        let (key, mut w) = (native::key(&S87, pk), self.q.blank());
        w[self.q.usew() as usize] = cx_word(CTX);
        self.q.put_key(&mut w, &key);
        (key, w)
    }
    fn digested(&self) -> (u64, Vec<u32>) {
        let all = self.q.hashed();
        if self.form == Form::X {
            (KX, all[..8].to_vec())
        } else {
            (KY, all)
        }
    }
    /// The key digest.
    pub fn kd(&self, net: &Net, pk: &[u8]) -> Dg {
        let ((t, at), w) = (self.digested(), self.keyed(pk).1);
        net.h(t, &at.chunks(4).map(|c| std::array::from_fn(|i| w[c[i] as usize])).collect::<Vec<Dg>>())
    }

    /// The words of the region for a key and an encoded signature (Lemmas KC and KXC in stock-signer-row-lemmas).
    pub fn words(&self, pk: &[u8], y: &Dg, sig: &[u8]) -> Option<Vec<u64>> {
        self.words_of(pk, y, &native::sig_decode(&S87, sig)?)
    }
    /// The same for a decoded signature, which need not be valid.
    pub fn words_of(&self, pk: &[u8], y: &Dg, sig: &native::Sg) -> Option<Vec<u64>> {
        let (key, w) = self.keyed(pk);
        let mut w = self.q.wit(&w, &key, y, sig)?;
        w.resize(self.region.io.len(), 0);
        if let Some(x) = &self.x {
            w[x.rho as usize..][..4].copy_from_slice(&words_from(&pk[..32]));
            for (v, t) in x.t1.iter().zip(pk[32..].chunks(320)) {
                put(&mut w, v, &native::unpack(t, 10));
            }
            let (e, n): (Vec<P>, _) = (self.q.export(&key), masks(&self.q));
            for i in 0..56 * 256 {
                let (row, col, p) = (i / 256 / 7, i / 256 % 7, i % 256);
                let k = e[8 * row + col][p] ^ n[col] != key.a[row][col][4 * (p % 64) + p / 64] + n[col] % Q;
                w[x.k as usize + i / 64] |= (k as u64) << (i % 64);
            }
            x.column.fill(&mut w);
        }
        self.region.run(&mut w);
        Some(w)
    }

    /// The region, the glue and the hashes. Returns the output H_1033(lw, y).
    pub fn build(&self, c: &mut Cx, net: &Net, w: Vec<u64>, salt: &Dg) -> Dv {
        let kv = c.bit_region(&self.region, &[w]).remove(0);
        c.eqk(&kv[self.q.usew() as usize], &c.ck(cx_word(CTX)));
        let (t, at) = self.digested();
        let kd = tagged(c, net, t, &at.iter().map(|i| In::Wire(&kv[*i as usize])).collect::<Vec<_>>());
        let lw = tagged(c, net, KZ, &salt.iter().map(|s| In::New(*s)).chain(kd.iter().map(In::Wire)).collect::<Vec<_>>());
        tagged(c, net, tag::ROW, &lw.iter().chain(&kv[self.q.msg as usize..][..4]).map(In::Wire).collect::<Vec<_>>())
    }
}

/// The ledger's hash H_t, BLAKE3 of the tag block and the message. The tag block is a constant, and costs no call.
fn tagged(c: &mut Cx, net: &Net, t: u64, m: &[In]) -> Dv {
    let (blocks, iv) = (1 + m.len().div_ceil(8), c.cd(&IVW));
    let (mut s, mut cv) = (c.cd(&net.cv(t)), vec![]);
    for b in 1..blocks {
        let (part, last) = (&m[8 * b - 8..m.len().min(8 * b)], b % 16 == 15 || b + 1 == blocks);
        let flags = START * (b % 16 == 0) as u64 + END * last as u64 + ROOT * (last && blocks <= 16) as u64;
        let (t, l) = (c.ck(b as u64 / 16), c.ck(lf(8 * part.len() as u64, flags)));
        let input = std::array::from_fn(|i| if i < 4 { In::Wire(&s[i]) } else { *part.get(i - 4).unwrap_or(&In::Zero) });
        s = c.compress(&t, &l, &input, None).1;
        if last {
            cv.push(std::mem::replace(&mut s, iv.clone()));
        }
    }
    parents(c, &iv, &cv, ROOT)
}
fn parents(c: &mut Cx, iv: &Dv, cv: &[Dv], root: u64) -> Dv {
    if cv.len() == 1 {
        return cv[0].clone();
    }
    let h = cv.len().next_power_of_two() / 2;
    let (a, b, l) = (parents(c, iv, &cv[..h], 0), parents(c, iv, &cv[h..], 0), c.ck(lf(64, PARENT + root)));
    c.compress(&Kv::default(), &l, &std::array::from_fn(|i| In::Wire(&[iv, &a, &b][i / 4][i % 4])), None).1
}
