//! Wrapped ML-KEM-1024 (A.6 of the sealed-cell design): the plain form MK and the padded form MKs.
//!
//! `Kem::dec` is form S. `Standard` has Dec as defined and form K, on an implementation that is called whole.
use crate::{hash::*, keccak::*, mlkem::*, pad, *};
use base::on;
use delivery::hash::pre;
use std::sync::OnceLock;

/// G scopes: a power of two up to 64. The design takes 8.
pub struct Wrapped<const G: usize, const PAD: bool>;
pub type Mk = Wrapped<8, false>;
pub type Mks = Wrapped<8, true>;

const TEXT: [&str; 3] = [include_str!("mk.txt"), include_str!("pad.txt"), include_str!("mks.txt")];

pub struct Key {
    dt: B32,
    sd: B32,
    pub ek: Vec<Vec<u8>>,
    h: Vec<B32>,
    /// Secret vectors, eight to a table.
    secrets: Vec<Box<Table>>,
    /// One encryption table for each scope.
    tables: Vec<Box<Table>>,
}

fn g8<const M: usize, const L: usize>(tag: &'static str, m: &[[u8; M]; 8]) -> [[u8; L]; 8] {
    read8(&absorb8(&pre(b'G', tag), 136, 4, m))
}
fn f8<const M: usize, const L: usize>(tag: &'static str, m: &[[u8; M]; 8]) -> [[u8; L]; 8] {
    read8(&absorb8(&pre(b'F', tag), 136, 4, m))
}
/// The point (mu, ad, d, sg), as G reads it under mk.coin and ms.lift.
fn point(mu: &Seed, ad: &B32, d: &Div, sg: &B32) -> [u8; 112] {
    cat(&[mu, &keep("mk.coin.ad", ad), d, &keep("mk.coin.sg", sg)])
}
fn wrap_input(k: &B32, ad: &B32) -> [u8; 64] { cat(&[k, &keep("mk.wrap.ad", ad)]) }
fn mask_input(mu: &Seed, ad: &B32) -> [u8; 64] { cat(&[mu, &keep("mk.mask.ad", ad)]) }
fn key_seed(sd: &B32, j: usize) -> [u8; 64] { fa(&dg(sd), "mk.key", &[&[j as u8]]) }

/// What one scope reads from a ciphertext.
#[derive(Clone, Copy)]
struct Reading { point: [u8; 112], d: Div, mu: Seed, m: B32, r: B32 }
impl Reading {
    fn take(&mut self, b: &Reading, mask: u8) {
        select(&mut self.point, &b.point, mask);
        select(&mut self.d, &b.d, mask);
        select(&mut self.mu, &b.mu, mask);
        select(&mut self.m, &b.m, mask);
        select(&mut self.r, &b.r, mask);
    }
}

impl<const G: usize, const PAD: bool> Wrapped<G, PAD> {
    const INNER: usize = if PAD { pad::LEN } else { CT };
    pub fn scope(key: &Key, d: &Div) -> usize { fa::<1>(&dg(&key.sd), "mk.scope", &[d])[0] as usize % G }
    fn coins(point: &[u8; 112]) -> pad::Coins { ga("ms.lift", &[Self::id(), point]) }
    /// Enc on any implementation of Encaps_internal.
    pub fn enc_on<B: MlKem>(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> {
        let (k, ct) = B::encaps(ek, &Self::coin(d, sg, mu, ad));
        Self::wrap(&ct, &k, d, sg, mu, ad)
    }
    /// m'
    pub fn coin(d: &Div, sg: &Dg, mu: &Seed, ad: &Dg) -> B32 { ga("mk.coin", &[&point(mu, &by(ad), d, &by(sg))]) }
    /// The part of Enc after Encaps.
    pub fn wrap(ct: &[u8; CT], k: &B32, d: &Div, sg: &Dg, mu: &Seed, ad: &Dg) -> Vec<u8> {
        let ad = by(ad);
        let p = point(mu, &ad, d, &by(sg));
        let mut c = if PAD { pad::inverse(&pad::lift(&Inner::from_bytes(ct), &Self::coins(&p))).to_vec() } else { ct.to_vec() };
        c.extend(xor::<32>(mu, &ga::<32>("mk.wrap", &[&wrap_input(k, &ad)])));
        c.extend(xor::<16>(d, &ga::<16>("mk.mask", &[&mask_input(mu, &ad)])));
        c
    }
    /// The inner ciphertext and, in the padded form, the triple (l, v, z) with Lift's bound.
    fn read(c: &[u8]) -> (Inner, Option<(pad::Word, [u64; 4])>) {
        assert_eq!(c.len(), Self::CT);
        if !PAD { return (Inner::from_bytes(c), None) }
        let (word, bound) = pad::unc(&c[..pad::LEN]);
        (word.inner(), Some((word, bound)))
    }
    /// Whether `ct`, lifted at this point, is what was read. Lift keeps v, so the bound that Unc gave serves if v agrees.
    fn lifts_to(ct: &Inner, point: &[u8; 112], read: &(Inner, Option<(pad::Word, [u64; 4])>)) -> bool {
        match &read.1 {
            Some((word, bound)) if on("ms.lift") => pad::lift_at(ct, &Self::coins(point), bound).same(word),
            _ => ct.same(&read.0),
        }
    }
}

impl<const G: usize, const PAD: bool> Kem for Wrapped<G, PAD> {
    const NAME: &'static str = if PAD { "MKs" } else { "MK" };
    const BYTE: u8 = if PAD { 0x80 } else { 0x20 } + G as u8;
    const EK: usize = EK;
    const CT: usize = Self::INNER + 48;
    type Key = Key;

    fn id() -> &'static [u8; 32] {
        static IDS: [OnceLock<B32>; 256] = [const { OnceLock::new() }; 256];
        let text = TEXT[..if PAD { 3 } else { 1 }].concat();
        IDS[Self::BYTE as usize].get_or_init(|| by(&hh("dk.id", &[&[Self::BYTE], text.as_bytes()])))
    }
    fn key(dt: &Dg) -> Key {
        assert!(G.is_power_of_two() && G <= 64);
        ready::<Self>();
        let sd = fa(dt, "kem", &[Self::id()]);
        let mut key = Key { dt: by(dt), sd, ek: vec![], h: vec![], secrets: vec![], tables: vec![] };
        for j in 0..G {
            let (ek, s) = pke_keygen(&key_seed(&sd, j)[..32]);
            if j % 8 == 0 { key.secrets.push(Table::zero()) }
            key.secrets[j / 8].set_secret(j % 8, &s);
            key.h.push(sha3_256(&ek));
            key.tables.push(Table::of_key(&ek));
            key.ek.push(ek);
        }
        key
    }
    fn tag(key: &Key, d: &Div) -> Dg { f(&dg(&key.dt), "sg", &[Self::id(), d]) }
    fn addr(key: &Key, d: &Div) -> Vec<u8> {
        ready::<Self>();
        let (scope, mut ek) = (Self::scope(key, d), vec![0; EK]);
        for (j, e) in key.ek.iter().enumerate() { select(&mut ek, e, mask8(j == scope)) }
        ek
    }
    fn accepts(ek: &[u8]) -> bool { ready::<Self>(); ek.len() == EK && (check_key(ek) | !on("mk.key.check")) }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> {
        assert!(Self::accepts(ek));
        Self::enc_on::<Own>(d, sg, ek, mu, ad)
    }
    fn lab(mu: &Seed, dx: &[u8; 16], ad: &Dg) -> Div { xor(dx, &ga::<16>("mk.mask", &[&mask_input(mu, &by(ad))])) }
    fn note_key(mu: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { delivery::note_key(mu, ad, d, pk) }
    /// Form S.
    fn dec(key: &Key, c: &[u8], ad: &Dg) -> Decrypted {
        use std::array::from_fn;
        let (read, ad) = (Self::read(c), by(ad));
        let (w, x) = (&c[Self::INNER..Self::INNER + 32], dx(c));
        let u = prepare(&read.0);
        let (test_coin, test_scope) = (on("mk.coin"), on("mk.scope"));
        let mut best = Reading { point: [0; 112], d: [0; 16], mu: [0; 32], m: [0; 32], r: [0; 32] };
        let (mut found, mut chosen) = (0, 0);
        for (t, secrets) in key.secrets.iter().enumerate() {
            let m = decrypt8(secrets, &u, &read.0);
            let kr: [[u8; 64]; 8] = read8(&absorb8::<64>(&[0; 25], 72, 6, &from_fn(|l| cat(&[&m[l], &key.h[(8 * t + l) % G]]))));
            let wrap: [B32; 8] = g8("mk.wrap", &from_fn(|l| wrap_input(kr[l][..32].try_into().unwrap(), &ad)));
            let mu: [Seed; 8] = from_fn(|l| xor(w, &wrap[l]));
            let mask: [Div; 8] = g8("mk.mask", &from_fn(|l| mask_input(&mu[l], &ad)));
            let d: [Div; 8] = from_fn(|l| xor(x, &mask[l]));
            let sg: [B32; 8] = f8::<80, 32>("sg", &from_fn(|l| cat(&[&key.dt, Self::id(), &d[l]])));
            let scope: [[u8; 1]; 8] = f8::<48, 1>("mk.scope", &from_fn(|l| cat(&[&key.sd, &d[l]])));
            let points: [[u8; 112]; 8] = from_fn(|l| point(&mu[l], &ad, &d[l], &sg[l]));
            let coin: [B32; 8] = g8("mk.coin", &points);
            for l in 0..8.min(G) {
                let j = 8 * t + l;
                let candidate = mask8((eq(&coin[l], &m[l]) | !test_coin) & ((scope[l][0] as usize % G == j) | !test_scope));
                let first = candidate & !found;
                let r = Reading { point: points[l], d: d[l], mu: mu[l], m: m[l], r: kr[l][32..].try_into().unwrap() };
                best.take(&r, first | mask8(j == 0));
                chosen |= first & j as u8;
                found |= candidate;
            }
        }
        let mut table = Table::zero();
        for (j, t) in key.tables.iter().enumerate() { table.or_masked(t, mask8(j == chosen as usize) as i8 as i16) }
        let again = encrypt(&table, &best.m, &best.r);
        let ok = (found != 0) & (Self::lifts_to(&again, &best.point, &read) | !on("mk.again"));
        Decrypted::masked(ok, &best.d, &best.mu)
    }
    fn fill(r: &Dg) -> Vec<u8> {
        ready::<Self>();
        let mut c = vec![0; Self::CT];
        if PAD {
            fo(r, "fill.bytes", &[], &mut c);
        } else {
            let ek = pke_keygen(&key_seed(&fa(r, "fill.key", &[]), 0)[..32]).0;
            c[..CT].copy_from_slice(&Own::encaps(&ek, &fa(r, "fill.m", &[])).1);
            fo(r, "fill.wx", &[], &mut c[CT..]);
        }
        c
    }
    fn self_test() -> bool { selftest::wrapper::<Self>() }
}

/// The decapsulation keys of an implementation that is called whole.
pub struct Standard<B: MlKem, const G: usize, const PAD: bool> { pub key: Key, dk: Vec<B::Dk> }
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Form { Defined, K }

impl<B: MlKem, const G: usize, const PAD: bool> Standard<B, G, PAD> {
    pub fn new(dt: &Dg) -> Self {
        let key = Wrapped::<G, PAD>::key(dt);
        let dk = (0..G).map(|j| B::keygen(&key_seed(&key.sd, j)).0).collect();
        Standard { key, dk }
    }
    /// Dec as defined, or form K.
    pub fn dec(&self, form: Form, c: &[u8], ad: &Dg) -> Decrypted {
        let (read, inner) = (Wrapped::<G, PAD>::read(c), Wrapped::<G, PAD>::INNER);
        let ct = read.0.to_bytes();
        let (mut found, mut d_out, mut mu_out) = (0, [0; 16], [0; 32]);
        for j in 0..G {
            let k = B::decaps(&self.dk[j], &ct);
            let mu = xor(&c[inner..], &ga::<32>("mk.wrap", &[&wrap_input(&k, &by(ad))]));
            let d = Wrapped::<G, PAD>::lab(&mu, dx(c), ad);
            let sg = Wrapped::<G, PAD>::tag(&self.key, &d);
            let pass = match form {
                Form::Defined => eq(&Wrapped::<G, PAD>::enc_on::<B>(&d, &sg, &self.key.ek[j], &mu, ad), c) | !on("mk.again"),
                Form::K => {
                    let p = point(&mu, &by(ad), &d, &by(&sg));
                    let own = sha3_512(&[&ga::<32>("mk.coin", &[&p]), &self.key.h[j]]);
                    (eq(&own[..32], &k) | !on("mk.k")) & Wrapped::<G, PAD>::lifts_to(&read.0, &p, &read)
                }
            };
            let pass = mask8(pass & ((Wrapped::<G, PAD>::scope(&self.key, &d) == j) | !on("mk.scope")));
            select(&mut d_out, &d, pass & !found);
            select(&mut mu_out, &mu, pass & !found);
            found |= pass;
        }
        Decrypted::masked(found != 0, &d_out, &mu_out)
    }
}
