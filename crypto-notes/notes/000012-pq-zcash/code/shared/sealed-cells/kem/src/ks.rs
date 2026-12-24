//! KS, the wrapper of the standard-parts design (its Appendix D), on whole calls of ML-KEM-1024.
use crate::{hash::*, mlkem::*, pad, *};
use base::on;
use std::{marker::PhantomData, sync::OnceLock};

/// G scopes, padded or plain, on the implementation B.
pub struct KsOn<const G: usize, const PAD: bool, B>(PhantomData<B>);
pub type Ks = KsOn<4, true, Own>;
pub type KsPlain = KsOn<4, false, Own>;

const TEXT: [&str; 2] = [include_str!("ks.txt"), include_str!("pad.txt")];

pub struct Key<B: MlKem> { dt: B32, sd: B32, dk: Vec<B::Dk>, pub ek: Vec<Vec<u8>>, h: Vec<B32> }

fn key_seed(sd: &B32, j: usize) -> [u8; 64] { bf(sd, "ks.key", &[&[j as u8]]) }
fn digest_u(ad: &B32, h: &B32, hy: &B32) -> B32 { bh("ks.u", &[&keep("ks.u.ad", ad), h, &keep("ks.u.y", hy)]) }
fn tag_t(k: &B32, u: &B32, w: &[u8], x: &[u8], sg: &B32) -> [u8; 16] {
    bf(&keep("ks.t.k", k), "ks.t", &[u, w, x, &keep("ks.t.sg", sg)])
}

impl<const G: usize, const PAD: bool, B: MlKem> KsOn<G, PAD, B> {
    const INNER: usize = if PAD { pad::LEN } else { CT };
    pub fn scope(key: &Key<B>, d: &Div) -> usize { bf::<1>(&key.sd, "ks.scope", &[d])[0] as usize % G }
    /// The part of Enc after Encaps and Pad: (y, w, t, x) from a shared key and a note seed.
    pub fn wrap(y: &[u8], k: &B32, n: &Seed, d: &Div, sg: &Dg, ek: &[u8], ad: &Dg) -> Vec<u8> {
        let x = Self::lab(n, d, ad);
        let u = digest_u(&by(ad), &bh("ks.ek", &[ek]), &bh("ks.y", &[y]));
        let w: B32 = xor(n, &bf::<32>(k, "ks.w", &[&u]));
        [y, &w, &tag_t(k, &u, &w, &x, &by(sg)), &x].concat()
    }
}

impl<const G: usize, const PAD: bool, B: MlKem> Kem for KsOn<G, PAD, B> {
    const NAME: &'static str = if PAD { "KS" } else { "KS plain" };
    const BYTE: u8 = if PAD { 0x60 } else { 0x40 } + G as u8;
    const EK: usize = EK;
    const CT: usize = Self::INNER + 64;
    const REENCRYPTS: bool = false;
    type Key = Key<B>;

    fn id() -> &'static [u8; 32] {
        static IDS: [OnceLock<B32>; 256] = [const { OnceLock::new() }; 256];
        IDS[Self::BYTE as usize].get_or_init(|| bh("dk.id", &[&[Self::BYTE], TEXT.concat().as_bytes()]))
    }
    fn key(dt: &Dg) -> Key<B> {
        assert!(G.is_power_of_two() && G <= 16);
        ready::<Self>();
        let sd = bf(&by(dt), "kem", &[Self::id()]);
        let (dk, ek): (Vec<_>, Vec<_>) = (0..G).map(|j| B::keygen(&key_seed(&sd, j))).unzip();
        Key { dt: by(dt), sd, dk, h: ek.iter().map(|e| bh("ks.ek", &[e])).collect(), ek }
    }
    fn tag(key: &Key<B>, d: &Div) -> Dg { dg(&bf::<32>(&key.dt, "sg", &[Self::id(), d])) }
    fn addr(key: &Key<B>, d: &Div) -> Vec<u8> {
        ready::<Self>();
        let (scope, mut ek) = (Self::scope(key, d), vec![0; EK]);
        for (j, e) in key.ek.iter().enumerate() { select(&mut ek, e, mask8(j == scope)) }
        ek
    }
    fn accepts(ek: &[u8]) -> bool { ready::<Self>(); ek.len() == EK && (check_key(ek) | !on("ks.key.check")) }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> {
        assert!(Self::accepts(ek));
        let named: [u8; 112] = cat(&[&by(ad), d, &by(sg), &bh("ks.ek", &[ek])]);
        let (k, ct) = B::encaps(ek, &bf(mu, "ks.m", &[&named]));
        let y = if PAD { pad::inverse(&pad::lift(&Inner::from_bytes(&ct), &bf(mu, "ks.l", &[&named]))).to_vec() } else { ct.to_vec() };
        Self::wrap(&y, &k, &Self::note_seed(mu, ad), d, sg, ek, ad)
    }
    fn note_seed(mu: &Seed, ad: &Dg) -> Seed { bf(mu, "ks.n", &[&by(ad)]) }
    fn lab(n: &Seed, dx: &[u8; 16], ad: &Dg) -> Div { xor(dx, &bf::<16>(n, "ks.x", &[&keep("ks.x.ad", &by(ad))])) }
    fn note_key(n: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { dg(&bf::<32>(n, "ks.k", &[&by(ad), d, &by(pk)])) }
    fn dec(key: &Key<B>, c: &[u8], ad: &Dg) -> Decrypted {
        assert_eq!(c.len(), Self::CT);
        let (y, rest) = c.split_at(Self::INNER);
        let (w, t, x) = (&rest[..32], &rest[32..48], dx(c));
        let ct = if PAD { pad::decode(y).inner().to_bytes() } else { y.try_into().unwrap() };
        let hy = bh("ks.y", &[y]);
        let (mut found, mut d_out, mut n_out, mut more) = (0, [0; 16], [0; 32], vec![]);
        for j in 0..G {
            let k = B::decaps(&key.dk[j], &ct);
            let u = digest_u(&by(ad), &key.h[j], &hy);
            let n = xor(w, &bf::<32>(&k, "ks.w", &[&u]));
            let d = Self::lab(&n, x, ad);
            let tag = eq(&tag_t(&k, &u, w, x, &by(&Self::tag(key, &d))), t) | !on("ks.tag");
            let pass = mask8(tag & ((Self::scope(key, &d) == j) | !on("ks.scope")));
            if pass & found != 0 { more.push((d, n)) }
            select(&mut d_out, &d, pass & !found);
            select(&mut n_out, &n, pass & !found);
            found |= pass;
        }
        Decrypted { more, ..Decrypted::masked(found != 0, &d_out, &n_out) }
    }
    fn fill(r: &Dg) -> Vec<u8> {
        ready::<Self>();
        let (r, mut c) = (by(r), vec![0; Self::CT]);
        if PAD {
            b2x(b'F', "fill.bytes", &r, &[], &mut c);
        } else {
            let ek = B::keygen(&key_seed(&bf(&r, "ks.fk", &[]), 0)).1;
            c[..CT].copy_from_slice(&B::encaps(&ek, &bf(&r, "ks.fm", &[])).1);
            b2x(b'F', "ks.fw", &r, &[], &mut c[CT..]);
        }
        c
    }
    fn self_test() -> bool { selftest::wrapper::<Self>() }
}
