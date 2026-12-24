//! The two-flow balance scheme of Section F.3: advert, first flow, answer, close and verifier.
use crate::{adder::*, field::*, keccak::*, keccak_rounds::*, proof::*, xoofff::*};
use ml_kem::{ml_kem_1024 as mk, Decapsulate, KeyExport};
const NET: u8 = 0; // network byte of pp

/// The parameters pp. plan lists the rounds forward and backward between committed Keccak states, and is empty for Xoofff. db is the length of c in bits.
/// For tests, fault = (tag, n) flips a bit after step n of G under that tag.
#[derive(Clone)]
pub struct Params {
    pub name: String,
    pub v: ProofParams,
    pub plan: Vec<(usize, usize)>,
    pub db: usize,
    pub pp: Vec<u8>,
    pub fault: Option<(u64, usize)>,
}
impl Params {
    pub fn new(g: &str, set: &str) -> Params {
        let (nr, d, plan): (usize, usize, Vec<(usize, usize)>) = match g {
            "S16" => (24, 16, vec![(4, 2); 4]),
            "S32" => (24, 32, vec![(5, 3); 3]),
            "T16" => (12, 16, vec![(4, 2); 2]),
            "X8" => (12, 8, vec![]),
            _ => panic!(),
        };
        let (tau, depth, max_nodes) = match set {
            "f" => (16, 8, 112),
            "s" => (11, 11, 103),
            _ => panic!(),
        };
        let w = (128 - tau * depth) as u32 + d.trailing_zeros();
        let name = format!("{g}-{set}");
        let pp = h(
            nr,
            "pp",
            &[b"pq/balance mlkem1024 p64 nu128 s128", name.as_bytes(), &[NET, w as u8, max_nodes as u8]],
            32,
        );
        Params { name, v: ProofParams { nr, tau, depth, w, max_nodes, d }, plan, db: 768, pp, fault: None }
    }
    fn h(&self, t: &str, p: &[&[u8]], n: usize) -> Vec<u8> {
        h(self.v.nr, t, p, n)
    }
    fn is_xoofff(&self) -> bool {
        self.plan.is_empty()
    }

    /// Witness bits for G with e partners.
    fn generator_bits(&self, e: usize) -> usize {
        let kc = self.pad_blocks(e);
        if self.is_xoofff() {
            1184 + if kc > 0 { 1120 + 32 * kc } else { 0 }
        } else {
            self.bits_per_call() * (1 + kc)
        }
    }

    /// Steps of G between committed or public states, for the commitment and for the pads of e partners.
    pub fn generator_steps(&self, e: usize) -> [usize; 2] {
        let steps = |blocks: usize| if self.is_xoofff() { 2 + 2 * blocks } else { self.plan.len() * blocks };
        [steps(self.whole_blocks(self.db) / self.rate()), steps(self.pad_blocks(e))]
    }
    fn rate(&self) -> usize {
        if self.is_xoofff() {
            384
        } else {
            1344
        }
    }

    /// Blocks of G for the pads and masks of e partners.
    fn pad_blocks(&self, e: usize) -> usize {
        (192 * e + self.rate() - 1) / self.rate()
    }
    fn whole_blocks(&self, n: usize) -> usize {
        (n + self.rate() - 1) / self.rate() * self.rate()
    }

    /// Output bits of G that are made public, a whole number of bytes.
    fn spare_bits(&self, e: usize) -> usize {
        self.whole_blocks(self.db) - self.db + self.whole_blocks(192 * e) - 192 * e
    }

    /// Inner states and capacity of one Keccak call.
    fn bits_per_call(&self) -> usize {
        1600 * (self.plan.len().max(1) - 1) + 256
    }

    /// Committed partial sums gamma.
    pub fn partial_sums(&self, k: usize) -> usize {
        let g = self.v.d;
        if k <= g {
            0
        } else {
            (k - 2) / (g - 1)
        }
    }
    pub fn witness_bits(&self, k: usize) -> usize {
        256 + self.generator_bits(k - 1) + 64 * (k - 1) + 64 * self.partial_sums(k) + 52
    }

    /// Bytes of a body with iv, without its edges.
    fn body_len(&self, k: usize) -> usize {
        24 + self.spare_bits(k - 1) / 8 + proof_len(&self.v, self.witness_bits(k))
    }

    /// Public part of the first block of G, a 56-byte message: key, tag, label.
    fn first_block(&self, tag: u64, lab: &[u8]) -> [u64; 25] {
        let mut a = [0u64; 25];
        a[2] = tag;
        for j in 0..4 {
            a[3 + j] = u64le(&lab[8 * j..]);
        }
        a[7] = 0x1f;
        a[20] = 1 << 63;
        a
    }

    /// G(key; label): n bits rounded up to whole blocks, and the committed states.
    pub fn generator(&self, tag: u64, key: u128, lab: &[u8], n: usize) -> (Vec<u8>, Vec<u8>) {
        let fault = self.fault.filter(|f| f.0 == tag).map(|f| f.1);
        if self.is_xoofff() {
            let (o, t) = xoofff(key, lab, self.whole_blocks(n) / 384, fault);
            return (o.iter().map(|&x| x as u8).collect(), pack_bits(&t.iter().map(|&x| x as u8).collect::<Vec<_>>()));
        }
        let (mut o, mut tr, mut a) = (vec![], vec![], self.first_block(tag, lab));
        a[0] = key as u64;
        a[1] = (key >> 64) as u64;
        let mut steps = 0;
        while o.len() < n {
            let mut r = 24 - self.v.nr;
            PERMS.with(|c| c.set(c.get() + 1));
            for (j, &(f, b)) in self.plan.iter().enumerate() {
                if j > 0 {
                    for x in a {
                        tr.extend(x.to_le_bytes())
                    }
                }
                for _ in 0..f + b {
                    round(&mut a, r);
                    r += 1
                }
                a[0] ^= (fault == Some(steps)) as u64;
                steps += 1;
            }
            for x in &a[21..] {
                tr.extend(x.to_le_bytes())
            }
            for i in 0..self.rate() {
                o.push((a[i / 64] >> (i % 64) & 1) as u8)
            }
        }
        (o, tr)
    }

    /// The Hankel matrix M = H(pp, alpha): the entry in row r and column c is bit r + c.
    fn matrix(&self, alpha: &[u8]) -> Vec<u8> {
        self.h("M", &[&self.pp, alpha], (self.db + 180) / 8 + 1)
    }
    pub fn lab(&self, ro: &[Vec<u8>]) -> Vec<u8> {
        self.h("lab", &[&self.pp, &ro.concat()], 32)
    }
    fn pad_label(&self, lab: &[u8], i: usize) -> Vec<u8> {
        self.h("gl", &[lab, &(i as u32).to_le_bytes()], 32)
    }
    pub fn ctx(&self, lab: &[u8], fh: &[u8], v: i128, m: &[u8]) -> Vec<u8> {
        self.h("ctx", &[lab, fh, &v.to_le_bytes(), m], 32)
    }

    /// The challenge x of the edge between i and j.
    pub fn challenge(&self, lab: &[u8], i: usize, j: usize, s: u64, n: u128) -> u128 {
        let (a, b) = (i.min(j) as u32, i.max(j) as u32);
        u128le(&self.h("x", &[lab, &a.to_le_bytes(), &b.to_le_bytes(), &s.to_le_bytes(), &n.to_le_bytes()], 16))
    }
    pub fn kdf(&self, k: &[u8], ct: &[u8], a: &[u8], b: &[u8]) -> Vec<u8> {
        self.h("K", &[k, &self.pp, ct, a, b], 32)
    }
    fn pad(&self, k: &[u8], lab: &[u8]) -> Vec<u8> {
        self.h("pad", &[k, lab], 24)
    }

    /// The lock share of i that j releases.
    fn share(&self, k: &[u8], ctx: &[u8], i: usize, j: usize) -> Vec<u8> {
        self.h("lock", &[k, ctx, &((i as u64) << 32 | j as u64).to_le_bytes()], 16)
    }

    /// Xors the stream of the lock onto b.
    fn lock(&self, ctx: &[u8], i: usize, iv: &[u8], sh: &[u8], b: &mut [u8]) {
        let s = self.h("stream", &[ctx, &(i as u32).to_le_bytes(), iv, sh], b.len());
        for (x, y) in b.iter_mut().zip(s) {
            *x ^= y
        }
    }
    pub fn salt(&self, ctx: &[u8], i: usize, iv: &[u8]) -> Vec<u8> {
        self.h("salt", &[&self.pp, ctx, &(i as u32).to_le_bytes(), iv], 32)
    }
    pub fn roster_ok(&self, ro: &[Vec<u8>]) -> bool {
        ro.len() >= 2
            && ro.len() <= 4096
            && ro.iter().all(|c| c.len() == self.db / 8 + 32)
            && ro.windows(2).all(|w| w[0] < w[1])
    }
}
pub fn pack_bits(b: &[u8]) -> Vec<u8> {
    b.chunks(8).map(|c| c.iter().rev().fold(0, |a, &x| a << 1 | x)).collect()
}

/// s and s2 are s_1 and s_2, ks is the seed of the KEM key, and pk is the KEM key followed by zeta.
#[derive(Clone)]
pub struct Party {
    pub s: u128,
    pub s2: u128,
    pub v: i64,
    pub ks: Vec<u8>,
    pub ck: Vec<u8>,
    pub pk: Vec<u8>,
    pub cv: Vec<u8>,
}

/// M omega, with v written as v + 2^51.
fn times_matrix(p: &Params, alpha: &[u8], s2: u128, v: i64) -> Vec<u8> {
    let m = p.matrix(alpha);
    let vv = (v + (1 << 51)) as u64;
    let xs: Vec<usize> =
        (0..180).filter(|&c| if c < 128 { s2 >> c & 1 == 1 } else { vv >> (c - 128) & 1 == 1 }).collect();
    (0..p.db).map(|r| xs.iter().fold(0, |a, c| a ^ bit(&m, r + c))).collect()
}
fn in_range(v: i64) -> bool {
    (-1 << 51..1 << 51).contains(&v)
}
fn opening_label(p: &Params, alpha: &[u8]) -> Vec<u8> {
    p.h("ol", &[&p.pp, alpha], 32)
}

/// The relation of the early proof, checked in the clear.
pub fn early(p: &Params, cv: &[u8], s: u128, s2: u128, v: i64) -> bool {
    let alpha = &cv[p.db / 8..];
    let g = p.generator(1, s, &opening_label(p, alpha), p.db).0;
    in_range(v)
        && pack_bits(&times_matrix(p, alpha, s2, v).iter().zip(&g).map(|(a, b)| a ^ b).collect::<Vec<_>>())
            == cv[..p.db / 8]
}

/// All secrets come from the seed, pp, the nonce idx and v.
pub fn advert(p: &Params, seed: &[u8], idx: u64, v: i64) -> Party {
    assert!(in_range(v));
    let rho = p.h("rho", &[seed, &p.pp, &idx.to_le_bytes(), &v.to_le_bytes()], 160);
    let (s, s2, ks, ck) = (u128le(&rho), u128le(&rho[16..]), rho[32..96].to_vec(), rho[96..128].to_vec());
    let pk = [&dk(&ks).encapsulation_key().to_bytes()[..], &rho[128..]].concat();
    let alpha = p.h("pk", &[&p.pp, &pk], 32);
    let g = p.generator(1, s, &opening_label(p, &alpha), p.db).0;
    let mut cv = pack_bits(&times_matrix(p, &alpha, s2, v).iter().zip(&g).map(|(a, b)| a ^ b).collect::<Vec<_>>());
    cv.extend(alpha);
    Party { s, s2, v, ks, ck, pk, cv }
}
fn dk(ks: &[u8]) -> mk::DecapsulationKey {
    mk::DecapsulationKey::from_seed(ks.try_into().unwrap())
}
pub fn enc(pk: &[u8], coins: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let e = mk::EncapsulationKey::new(pk.try_into().ok()?).ok()?;
    let (c, k) = e.encapsulate_deterministic(coins.try_into().unwrap());
    Some((c.to_vec(), k.to_vec()))
}
pub const CT: usize = 1568;
pub type Pad = (u64, u128);

/// Pads and masks of the party at position i, indexed by partner.
pub fn pads(p: &Params, s2: u128, ro: &[Vec<u8>], lab: &[u8], i: usize) -> Vec<Pad> {
    let e = ro.len() - 1;
    let o = pack_bits(&p.generator(2, s2, &p.pad_label(lab, i), 192 * e).0);
    let mut r: Vec<Pad> = (0..e).map(|j| (u64le(&o[24 * j..]), u128le(&o[24 * j + 8..]))).collect();
    r.insert(i, (0, 0));
    r
}

/// A post: the ciphertext and the encrypted pair.
pub fn seal(p: &Params, ct: &[u8], k: &[u8], lab: &[u8], a: Pad) -> Vec<u8> {
    let q = p.pad(k, lab);
    let mut o = ct.to_vec();
    o.extend((a.0 ^ u64le(&q)).to_le_bytes());
    o.extend((a.1 ^ u128le(&q[8..])).to_le_bytes());
    o
}

/// The key and the pair of an incoming post.
fn unseal(p: &Params, d: &mk::DecapsulationKey, post: &[u8], from: &[u8], to: &[u8], lab: &[u8]) -> (Vec<u8>, Pad) {
    let k = d.decapsulate(post[..CT].try_into().unwrap());
    let k = p.kdf(&k, &post[..CT], from, to);
    let q = p.pad(&k, lab);
    let a = (u64le(&post[CT..]) ^ u64le(&q), u128le(&post[CT + 8..]) ^ u128le(&q[8..]));
    (k, a)
}

/// Posts and keys of the party at position i, or None on a refusal.
pub fn flow1(
    p: &Params,
    sk: &Party,
    ro: &[Vec<u8>],
    pks: &[Vec<u8>],
    i: usize,
) -> Option<(Vec<Vec<u8>>, Vec<Vec<u8>>)> {
    if !p.roster_ok(ro) || i >= ro.len() || ro[i] != sk.cv || pks.len() != ro.len() {
        return None;
    }
    let lab = p.lab(ro);
    let pd = pads(p, sk.s2, ro, &lab, i);
    let (mut ps, mut ks) = (vec![], vec![]);
    for j in 0..ro.len() {
        if j == i {
            ps.push(vec![]);
            ks.push(vec![]);
            continue;
        }
        if p.h("pk", &[&p.pp, &pks[j]], 32) != ro[j][p.db / 8..] {
            return None;
        }
        let (ct, k) = enc(pks[j].get(..CT)?, &p.h("kem", &[&sk.ck, &ro[i], &ro[j]], 32))?;
        let k = p.kdf(&k, &ct, &ro[i], &ro[j]);
        ps.push(seal(p, &ct, &k, &lab, pd[j]));
        ks.push(k);
    }
    Some((ps, ks))
}
pub type Flow = Vec<Vec<Vec<u8>>>;

/// Digests of all posts.
pub fn table(p: &Params, f: &Flow) -> Vec<u8> {
    f.iter().flat_map(|r| r.iter().flat_map(|x| p.h("post", &[x], 32))).collect()
}
pub fn flow_digest(p: &Params, tb: &[u8]) -> Vec<u8> {
    p.h("flow", &[tb], 32)
}

/// ed[j] is (s, N', y) for partner j, rest the spare bits and pf the proof.
pub struct Body {
    pub iv: Vec<u8>,
    pub z: u64,
    pub ed: Vec<(u64, u128, u128)>,
    pub rest: Vec<u8>,
    pub pf: Vec<u8>,
}
impl Body {
    /// With all = false, only the edges to later partners, as in the closing proof.
    pub fn to_bytes(&self, i: usize, all: bool) -> Vec<u8> {
        let mut o = self.iv.clone();
        for (j, e) in self.ed.iter().enumerate() {
            if j > i || (all && j < i) {
                o.extend(e.0.to_le_bytes());
                o.extend(e.1.to_le_bytes());
                o.extend(e.2.to_le_bytes());
            }
        }
        o.extend(self.z.to_le_bytes());
        o.extend(&self.rest);
        o.extend(&self.pf);
        o
    }
    pub fn from_bytes(p: &Params, b: &[u8], i: usize, k: usize, all: bool) -> Body {
        let mut o = 16;
        let mut ed = vec![(0, 0, 0); k];
        for j in 0..k {
            if j > i || (all && j < i) {
                ed[j] = (u64le(&b[o..]), u128le(&b[o + 8..]), u128le(&b[o + 24..]));
                o += 40
            }
        }
        let n = p.spare_bits(k - 1) / 8;
        Body {
            iv: b[..16].to_vec(),
            z: u64le(&b[o..]),
            ed,
            rest: b[o + 8..o + 8 + n].to_vec(),
            pf: b[o + 8 + n..].to_vec(),
        }
    }
}

/// The late relation. ed holds (s, x, y) for each partner.
struct Late<'a> {
    p: &'a Params,
    k: usize,
    i: usize,
    d: Vec<u8>,
    m: Vec<u8>,
    ol: Vec<u8>,
    gl: Vec<u8>,
    z: u64,
    ed: Vec<(u64, u128, u128)>,
    rest: Vec<u8>,
}

/// The relation of position i and the digest of its statement.
fn rel<'a>(p: &'a Params, ro: &[Vec<u8>], lab: &[u8], ctx: &[u8], i: usize, b: &Body) -> (Late<'a>, Vec<u8>) {
    let k = ro.len();
    let alpha = &ro[i][p.db / 8..];
    let ed = (0..k)
        .filter(|&j| j != i)
        .map(|j| (b.ed[j].0, p.challenge(lab, i, j, b.ed[j].0, b.ed[j].1), b.ed[j].2))
        .collect();
    let t = Body { iv: vec![], z: b.z, ed: b.ed.clone(), rest: b.rest.clone(), pf: vec![] };
    let st = p.h("stmt", &[&p.pp, ctx, &(i as u32).to_le_bytes(), &t.to_bytes(i, true)], 32);
    (
        Late {
            p,
            k,
            i,
            d: ro[i][..p.db / 8].to_vec(),
            m: p.matrix(alpha),
            ol: opening_label(p, alpha),
            gl: p.pad_label(lab, i),
            z: b.z,
            ed,
            rest: b.rest.clone(),
        },
        st,
    )
}
impl<'a> Relation for Late<'a> {
    fn witness_bits(&self) -> usize {
        self.p.witness_bits(self.k)
    }
    fn constraints(&self) -> usize {
        (if self.p.is_xoofff() { 1024 * (8 + self.p.pad_blocks(self.k - 1)) } else { 0 })
            + 1600 * self.p.plan.len() * (1 + self.p.pad_blocks(self.k - 1))
            + 64 * (1 + self.p.partial_sums(self.k))
    }
    fn extend(&self, q: &[u128], one: u128) -> Vec<u128> {
        let p = self.p;
        let e = self.k - 1;
        let kc = p.pad_blocks(e);
        let (per, nm) = (p.bits_per_call(), 1600 * (p.plan.len().max(1) - 1));
        let po = 256 + p.generator_bits(e);
        let go = po + 64 * e;
        let vo = go + 64 * p.partial_sums(self.k);
        let c = |b: u8| one * b as u128;
        let mut sp = 0;
        let xs: Vec<u128> = q[128..256].iter().chain(&q[vo..vo + 52]).cloned().collect();
        let mb: Vec<u128> = (0..p.db + 180).map(|i| 0u128.wrapping_sub(bit(&self.m, i) as u128)).collect();
        let mut o1: Vec<u128> =
            (0..p.db).map(|r| xs.iter().zip(&mb[r..]).fold(c(bit(&self.d, r)), |a, (x, m)| a ^ (x & m))).collect();
        while o1.len() < p.whole_blocks(p.db) {
            o1.push(c(bit(&self.rest, sp)));
            sp += 1
        }
        let mut o2 = vec![];
        for (j, &(_, x, y)) in self.ed.iter().enumerate() {
            let pp = &q[po + 64 * j..po + 64 * j + 64];
            o2.extend(pp);
            let mut nu: Vec<u128> = (0..128).map(|b| c((y >> b & 1) as u8)).collect();
            let mut t = x;
            for a in pp {
                let mut u = t;
                while u != 0 {
                    nu[u.trailing_zeros() as usize] ^= a;
                    u &= u - 1;
                }
                t = mulx(t);
            }
            o2.extend(nu);
        }
        while o2.len() < p.whole_blocks(192 * e) {
            o2.push(c(bit(&self.rest, sp)));
            sp += 1
        }
        let mut ex: Vec<u128> = if p.is_xoofff() { [&q[..po], &o1, &o2].concat() } else { vec![] };
        for cl in 0..=kc {
            if p.is_xoofff() {
                break;
            }
            let w = &q[256 + per * cl..][..per];
            if cl <= 1 {
                let a = if cl == 0 { p.first_block(1, &self.ol) } else { p.first_block(2, &self.gl) };
                let n = ex.len();
                ex.extend((0..1600).map(|i| c((a[i / 64] >> (i % 64) & 1) as u8)));
                let ko = if cl == 0 { 0 } else { 128 };
                ex[n..n + 128].copy_from_slice(&q[ko..ko + 128]);
            } else {
                let n = ex.len();
                ex.extend_from_within(n - 1600..);
            }
            ex.extend(&w[..nm]);
            ex.extend(if cl == 0 { &o1[..] } else { &o2[(cl - 1) * p.rate()..cl * p.rate()] });
            ex.extend(&w[nm..]);
        }
        ex.extend(&q[vo..vo + 52]);
        ex.extend([0; 12]);
        for (j, &(s, _, _)) in self.ed.iter().enumerate() {
            ex.extend((0..64).map(|b| q[po + 64 * j + b] ^ if j < self.i { c((!s >> b & 1) as u8) } else { 0 }));
        }
        ex.extend(&q[go..vo]);
        let t = self.z.wrapping_add(1 << 51).wrapping_sub(self.i as u64);
        ex.extend((0..64).map(|b| c((t >> b & 1) as u8)));
        ex
    }
    fn eval(&self, ex: &[u128], bt: &mut Batch) {
        let p = self.p;
        let e = self.k - 1;
        let kc = p.pad_blocks(e);
        let ns = p.plan.len();
        let mut ao = 1600 * (ns + 1) * (kc + 1);
        if p.is_xoofff() {
            let po = 256 + p.generator_bits(e);
            ao = po + p.db + p.rate() * kc;
            check_xoofff(&ex[..128], &self.ol, &ex[256..], &ex[po..po + p.db], bt);
            check_xoofff(&ex[128..256], &self.gl, &ex[256 + p.generator_bits(0)..], &ex[po + p.db..ao], bt)
        }
        for cl in 0..=kc {
            let mut r = 24 - p.v.nr;
            for (j, &(f, b)) in p.plan.iter().enumerate() {
                let o = 1600 * ((ns + 1) * cl + j);
                check_rounds(&ex[o..o + 1600], &ex[o + 1600..o + 3200], r, f, b, bt);
                r += f + b;
            }
        }
        let w: Vec<&[u128]> = ex[ao..].chunks(64).collect();
        let mut n = 0;
        for g in 0..=p.partial_sums(self.k) {
            let mut a = if g > 0 { vec![w[self.k + g - 1]] } else { vec![] };
            while a.len() < p.v.d && n < self.k {
                a.push(w[n]);
                n += 1
            }
            adder(&a, w[self.k + g], bt);
        }
    }
}

/// One run of the prover. name is the name of the build, followed by any fresh randomness (Lemma F3).
/// The other fields are for tests: cheat is passed to the prover, filler is the fault of F.3, and alter changes
/// the statement and the witness before the proof is made.
#[derive(Clone, Copy)]
pub struct Run<'a> {
    pub name: &'a [u8],
    pub cheat: Cheat,
    pub filler: bool,
    pub alter: Option<&'a dyn Fn(&mut Body, &mut [u8])>,
}
pub const BUILD: Run = Run { name: b"build 1", cheat: Cheat::No, filler: false, alter: None };

/// The body of position i, for the lines sn = (s, N') and the pads pd.
pub fn body(
    p: &Params,
    sk: &Party,
    ro: &[Vec<u8>],
    lab: &[u8],
    ctx: &[u8],
    i: usize,
    sn: &[Pad],
    pd: &[Pad],
    run: Run,
) -> Option<Body> {
    let k = ro.len();
    let e = k - 1;
    let (o1, t1) = p.generator(1, sk.s, &opening_label(p, &ro[i][p.db / 8..]), p.db);
    let (o2, t2) = p.generator(2, sk.s2, &p.pad_label(lab, i), 192 * e);
    let rest = pack_bits(&[&o1[p.db..], &o2[192 * e..]].concat());
    let mut w = [sk.s.to_le_bytes(), sk.s2.to_le_bytes()].concat();
    w.extend(t1);
    w.extend(t2);
    let vv = (sk.v + (1 << 51)) as u64;
    let (mut sum, mut n, mut part, mut ed) = (vv, 1, vec![], vec![(0, 0, 0); k]);
    for j in 0..k {
        if j == i {
            continue;
        }
        w.extend(pd[j].0.to_le_bytes());
        if n == p.v.d {
            part.extend(sum.to_le_bytes());
            n = 1
        }
        sum = sum.wrapping_add(if j > i { pd[j].0 } else { !(pd[j].0 ^ sn[j].0) });
        n += 1;
        ed[j] = (sn[j].0, sn[j].1, pd[j].1 ^ mul(p.challenge(lab, i, j, sn[j].0, sn[j].1), pd[j].0 as u128));
    }
    w.extend(part);
    w.extend(&vv.to_le_bytes()[..7]);
    let mut b = Body { iv: vec![], z: sum.wrapping_sub(1 << 51).wrapping_add(i as u64), ed, rest, pf: vec![] };
    if let Some(f) = run.alter {
        f(&mut b, &mut w)
    }
    let (r, st) = rel(p, ro, lab, ctx, i, &b);
    let co = p.h("coin", &[&sk.ck, &st, run.name], 32);
    b.pf = prove(&p.v, &r, &w, &st, &p.salt(ctx, i, &co[16..]), u128le(&co), run.cheat)?;
    b.iv = co[16..].to_vec();
    Some(b)
}

/// sh[j] is a share of the lock of j.
#[derive(PartialEq)]
pub struct Answer {
    pub iv: Vec<u8>,
    pub sh: Vec<Vec<u8>>,
    pub ct: Vec<u8>,
}
impl Answer {
    pub fn len(&self) -> usize {
        16 + 16 * (self.sh.len() - 1) + self.ct.len()
    }
}

/// A function of the seed, the nonce, v and the request. col[j] is the post from j, and tb the table of digests.
pub fn resp(
    p: &Params,
    seed: &[u8],
    idx: u64,
    v: i64,
    ro: &[Vec<u8>],
    pks: &[Vec<u8>],
    i: usize,
    tb: &[u8],
    col: &[Vec<u8>],
    vv: i128,
    m: &[u8],
    run: Run,
) -> Option<Answer> {
    let sk = &advert(p, seed, idx, v);
    let k = ro.len();
    let (ps, ks) = flow1(p, sk, ro, pks, i)?;
    if tb.len() != 32 * k * k || col.len() != k {
        return None;
    }
    let lab = p.lab(ro);
    let ctx = p.ctx(&lab, &flow_digest(p, tb), vv, m);
    let pd = pads(p, sk.s2, ro, &lab, i);
    let d = dk(&sk.ks);
    let (mut sn, mut sh, mut my) = (vec![(0, 0); k], vec![vec![]; k], vec![]);
    for j in 0..k {
        if p.h("post", &[&ps[j]], 32) != tb[32 * (i * k + j)..][..32] {
            return None;
        }
        if j == i {
            continue;
        }
        if col[j].len() != CT + 24 || p.h("post", &[&col[j]], 32) != tb[32 * (j * k + i)..][..32] {
            return None;
        }
        let (kj, a) = unseal(p, &d, &col[j], &ro[j], &ro[i], &lab);
        sn[j] = (a.0 ^ pd[j].0, a.1 ^ pd[j].1);
        sh[j] = p.share(&kj, &ctx, j, i);
        my.extend(p.share(&ks[j], &ctx, i, j));
    }
    let mut ct = body(p, sk, ro, &lab, &ctx, i, &sn, &pd, run)?.to_bytes(i, true);
    let iv: Vec<u8> = ct.drain(..16).collect();
    if run.filler {
        ct.fill(0)
    }
    p.lock(&ctx, i, &iv, &my, &mut ct);
    Some(Answer { iv, sh, ct })
}
fn open(p: &Params, ctx: &[u8], i: usize, a: &Answer, sh: &[u8]) -> Body {
    let mut b = a.ct.clone();
    p.lock(ctx, i, &a.iv, sh, &mut b);
    Body::from_bytes(p, &[&a.iv[..], &b].concat(), i, a.sh.len(), true)
}

/// Fin.
pub fn close(p: &Params, ro: &[Vec<u8>], fh: &[u8], vv: i128, m: &[u8], an: &[Answer]) -> Vec<u8> {
    let ctx = p.ctx(&p.lab(ro), fh, vv, m);
    let mut o = fh.to_vec();
    for i in 0..an.len() {
        let sh: Vec<u8> = an.iter().flat_map(|a| a.sh[i].clone()).collect();
        o.extend(open(p, &ctx, i, &an[i], &sh).to_bytes(i, false));
    }
    o
}

/// The checks of Ver on parsed bodies. edges = false drops the check on each edge.
pub fn check(p: &Params, ro: &[Vec<u8>], vv: i128, m: &[u8], fh: &[u8], bs: &[Body], edges: bool) -> bool {
    let k = ro.len();
    if !p.roster_ok(ro) || bs.len() != k || vv != vv as i64 as i128 {
        return false;
    }
    let lab = p.lab(ro);
    let ctx = p.ctx(&lab, fh, vv, m);
    if bs.iter().fold(0u64, |a, b| a.wrapping_add(b.z)) != vv as u64 {
        return false;
    }
    for i in 0..k {
        for j in i + 1..k {
            let (a, b) = (bs[i].ed[j], bs[j].ed[i]);
            if (a.0, a.1) != (b.0, b.1) {
                return false;
            }
            if edges && a.2 ^ b.2 != a.1 ^ mul(p.challenge(&lab, i, j, a.0, a.1), a.0 as u128) {
                return false;
            }
        }
    }
    (0..k).all(|i| {
        let (r, st) = rel(p, ro, &lab, &ctx, i, &bs[i]);
        verify(&p.v, &r, &bs[i].pf, &st, &p.salt(&ctx, i, &bs[i].iv))
    })
}

/// The layout rule. Each edge is sent once, and the later end's y follows from the check on the edge.
fn parse(p: &Params, ro: &[Vec<u8>], sg: &[u8]) -> Option<Vec<Body>> {
    let k = ro.len();
    if k == 0 || sg.len() != 32 + k * p.body_len(k) + 20 * k * (k - 1) {
        return None;
    }
    let lab = p.lab(ro);
    let mut o = 32;
    let mut bs: Vec<Body> = vec![];
    for i in 0..k {
        let n = p.body_len(k) + 40 * (k - 1 - i);
        let mut b = Body::from_bytes(p, &sg[o..o + n], i, k, false);
        o += n;
        for j in 0..i {
            let a = bs[j].ed[i];
            b.ed[j] = (a.0, a.1, a.2 ^ a.1 ^ mul(p.challenge(&lab, j, i, a.0, a.1), a.0 as u128));
        }
        bs.push(b);
    }
    Some(bs)
}

/// Ver.
pub fn ver(p: &Params, ro: &[Vec<u8>], vv: i128, m: &[u8], sg: &[u8]) -> bool {
    parse(p, ro, sg).map_or(false, |bs| check(p, ro, vv, m, &sg[..32], &bs, true))
}
