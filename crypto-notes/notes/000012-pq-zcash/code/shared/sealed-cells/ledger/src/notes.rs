//! Addresses, notes on the wire and the trials of a scan (A.6).
use crate::{account::*, req, rules::*, tx::*, wire::*};
use base::{need, words, Dg, Z};
use kem::{Div, Kem, Seed};
use values::*;

/// The incoming viewing key, expanded.
pub struct Ivk<K: Kem> { pub su: Suite, pub ver: u8, pub tv: Dg, pub ow: Dg, dk: Dg, pub key: K::Key }
impl<K: Kem> Ivk<K> {
    pub fn new(su: Suite, tv: &Dg, f: &Fvk) -> Ivk<K> {
        let (dk, dt) = (su.f(&f.iv, "dk", &[&by(&f.ow)]), su.f(&f.iv, "dt", &[&by(&f.ow)]));
        Ivk { su, ver: f.ver, tv: *tv, ow: f.ow, dk, key: K::key(&dt) }
    }
    fn div(&self, key: &Dg, tag: &str, x: &[&[u8]]) -> Div { self.su.fnn(&by(key), tag, x, 16).try_into().unwrap() }
    pub fn default_div(&self) -> Div { self.div(&self.dk, "dflt", &[K::id()]) }
    pub fn random_div(&self, fresh: &Dg) -> Div { self.div(&self.dk, "rnd", &[K::id(), &by(fresh)]) }
    pub fn numbered_div(&self, index: u64) -> Div { self.div(&self.dk, "num", &[K::id(), &index.to_le_bytes()]) }
    pub fn blind(&self, d: &Div) -> Dg { self.su.f(&self.su.f(&self.dk, "bk", &[K::id(), d]), "bl", &[&by(&self.ow)]) }
    pub fn address(&self, d: &Div) -> Address {
        let pk = address_key(self.su, &self.ow, &self.blind(d));
        let mut a = Address { pk, ver: self.ver, net: NET, byte: K::BYTE, d: *d, sg: K::tag(&self.key, d), ek: K::addr(&self.key, d), check: [0; 16] };
        a.check = by(&a.fingerprint::<K>(self.su, &self.tv))[..16].try_into().unwrap();
        a
    }
}

#[derive(Clone, PartialEq, Debug)]
pub struct Address { pub pk: Dg, pub ver: u8, pub net: u8, pub byte: u8, pub d: Div, pub sg: Dg, pub ek: Vec<u8>, pub check: [u8; 16] }
impl Address {
    fn body(&self) -> Vec<u8> { [&[self.ver, self.net, self.byte][..], &self.d, &by(&self.sg), &self.ek].concat() }
    pub fn encode(&self) -> Vec<u8> { [&by(&self.pk)[..], &self.body(), &self.check].concat() }
    pub fn decode<K: Kem>(b: &[u8]) -> Option<Address> {
        let r = &mut Reader::new(b);
        let a = Address { pk: r.dg()?, ver: r.u8()?, net: r.u8()?, byte: r.u8()?, d: r.take(16)?.try_into().ok()?, sg: r.dg()?,
            ek: r.vec(K::EK)?, check: r.take(16)?.try_into().ok()? };
        (r.rest() == 0).then_some(a)
    }
    /// fp
    pub fn fingerprint<K: Kem>(&self, su: Suite, tv: &Dg) -> Dg { su.g("au", &[&by(&self.pk), &by(tv), K::id(), &self.body()]) }
    /// The short form adr.
    pub fn short(&self) -> Vec<u8> { [&by(&self.pk)[..], &self.check].concat() }
    /// tv gives the hash of a version's text if the branch lists the version as payable. Returns the fingerprint.
    pub fn payable<K: Kem>(&self, su: Suite, tv: impl Fn(u8) -> Option<Dg>) -> Result<Dg, E> {
        req!("address.net", self.net == NET);
        req!("address.kem", self.byte == K::BYTE);
        let t = tv(self.ver);
        req!("address.version", t.is_some());
        let fp = self.fingerprint::<K>(su, &t.unwrap_or(Z));
        req!("address.check", by(&fp)[..16] == self.check);
        if !K::accepts(&self.ek) { return Err("address.key"); }
        Ok(fp)
    }
}

pub fn action_label(nf: &Dg, rk: &Dg, j: usize) -> Dg { b2("SClabel", &[&[0][..], &cat(&[*nf, *rk]), &[j as u8]].concat()) }
pub fn mint_label(height: u64, prev: &Dg, rank: u64, vm: u64, nonce: &Dg) -> Dg {
    b2("SClabel", &[&[1][..], &height.to_le_bytes(), &by(prev), &rank.to_le_bytes(), &vm.to_le_bytes(), &by(nonce)].concat())
}

/// The 8 bytes that mask a note's value.
fn value_pad(su: Suite, k: &Dg, cm: &Dg) -> u64 { words(&su.fnn(&by(k), "pad", &[&by(cm)], 8))[0] }
/// The note that a note key makes, its commitment and its masked value.
pub fn make(su: Suite, k: &Dg, pk: &Dg, v: u64, rho: &Dg) -> (Note, Dg, u64) {
    let n = Note { v, rho: *rho, rcm: su.f(k, "rcm", &[&by(pk), &v.to_le_bytes(), &by(rho)]), pk: *pk };
    let cm = n.cm(su);
    (n, cm, v ^ value_pad(su, k, &cm))
}
fn pad(text: &[u8]) -> Vec<u8> {
    let mut p = text.to_vec();
    p.push(0x80);
    p.resize(MEMO, 0);
    p
}
/// SIV encryption of a text of at most 511 bytes.
pub fn memo(su: Suite, k: &Dg, ad: &Dg, cm: &Dg, text: &[u8]) -> Vec<u8> {
    assert!(text.len() < MEMO);
    let (km, p) = (by(&su.f(k, "mem", &[])), pad(text));
    let tag = su.fnn(&km, "mem.mac", &[&by(ad), &by(cm), &p], 16);
    let body = xor(&p, &su.fnn(&km, "mem.pad", &[&tag], MEMO));
    [tag, body].concat()
}
pub fn read_memo(su: Suite, k: &Dg, ad: &Dg, cm: &Dg, mem: &[u8]) -> Option<Vec<u8>> {
    let km = by(&su.f(k, "mem", &[]));
    let p = xor(&mem[16..], &su.fnn(&km, "mem.pad", &[&mem[..16]], MEMO));
    if !need("memo.tag", su.fnn(&km, "mem.mac", &[&by(ad), &by(cm), &p], 16) == mem[..16]) { return None; }
    let n = p.iter().rposition(|b| *b != 0)?;
    (p[n] == 0x80).then(|| p[..n].to_vec())
}

/// Where a note lies: its label, rho, commitment, masked value (None at a mint) and the leaf's public words.
pub struct Place { pub ad: Dg, pub rho: Dg, pub cm: Dg, pub hdr: Option<u64>, pub meta: Meta }
/// Open: the note, if k and pk open this place.
pub fn open(su: Suite, k: &Dg, pk: &Dg, p: &Place) -> Option<Note> {
    let v = p.hdr.map_or(0, |h| h ^ value_pad(su, k, &p.cm));
    let (n, cm, _) = make(su, k, pk, v, &p.rho);
    let ok = need("open.cm", cm == p.cm) && need("open.bits", v < MAX_VALUE) && need("open.amt", p.meta.mode == 1 || p.meta.amt <= v);
    ok.then_some(n)
}

/// The note key, blind and address key of an own output.
pub fn own_keys(su: Suite, f: &Fvk, ad: &Dg) -> (Dg, Dg, Dg) {
    let k = su.f(&f.chg, "note", &[&by(ad)]);
    let bl = su.f(&k, "bl", &[&by(&f.ow)]);
    (k, bl, address_key(su, &f.ow, &bl))
}
/// The note and blind of the home account's dummy at action j of the cell with this rk.
pub fn dummy(su: Suite, f: &Fvk, rk: &Dg, j: usize) -> (Note, Dg) {
    let x = su.fnn(&by(&f.chg), "dummy", &[&by(&f.ow), &by(rk), &[j as u8]], 96);
    let bl = dg(&x[64..]);
    (Note { v: 0, rho: dg(&x[..32]), rcm: dg(&x[32..64]), pk: address_key(su, &f.ow, &bl) }, bl)
}

pub fn payer_seed<K: Kem>(su: Suite, ovk: &Dg, ad: &Dg, adr: &[u8], fs: &Dg) -> Seed {
    K::seed(by(&su.f(ovk, "seed", &[K::id(), &by(ad), adr, &by(fs)])).try_into().unwrap())
}
/// The fields of a payment.
pub struct Paid { pub note: Note, pub cm: Dg, pub hdr: u64, pub ct: Vec<u8>, pub out: Vec<u8>, pub mem: Vec<u8>, pub seed: Seed }
/// v is 0 at a mint. The address must be payable.
pub fn pay<K: Kem>(su: Suite, ovk: &Dg, to: &Address, v: u64, ad: &Dg, rho: &Dg, fs: &Dg, text: &[u8]) -> Paid {
    let adr = to.short();
    let seed = payer_seed::<K>(su, ovk, ad, &adr, fs);
    let k = K::note_key(&K::note_seed(&seed, ad), ad, &to.d, &to.pk);
    let (note, cm, hdr) = make(su, &k, &to.pk, v, rho);
    let out = xor(&adr, &su.fnn(&by(ovk), "out", &[&by(ad), &by(&cm), &by(fs)], OUT));
    Paid { note, cm, hdr, ct: K::enc(&to.d, &to.sg, &to.ek, &seed, ad), out, mem: memo(su, &k, ad, &cm, text), seed }
}

/// A note found by a scan: the note, its blind and its key.
pub struct Found { pub note: Note, pub bl: Dg, pub k: Dg, pub d: Option<Div> }
/// The trial In.
pub fn trial_in<K: Kem>(ivk: &Ivk<K>, ct: &[u8], p: &Place) -> Option<Found> {
    let dec = K::dec(&ivk.key, ct, &p.ad);
    let attempt = |d: &Div, n: &Seed| {
        let bl = ivk.blind(d);
        let pk = address_key(ivk.su, &ivk.ow, &bl);
        let k = K::note_key(n, &p.ad, d, &pk);
        open(ivk.su, &k, &pk, p).map(|note| Found { note, bl, k, d: Some(*d) })
    };
    let first = attempt(&dec.d, &dec.n).filter(|_| need("in.dec", dec.ok));
    first.or_else(|| dec.more.iter().find_map(|(d, n)| attempt(d, n)))
}
/// The trial Own.
pub fn trial_own(su: Suite, f: &Fvk, p: &Place) -> Option<Found> {
    let (k, bl, pk) = own_keys(su, f, &p.ad);
    open(su, &k, &pk, p).map(|note| Found { note, bl, k, d: None })
}
/// A payer's record: the short address, the note and its key.
pub struct Record { pub adr: Vec<u8>, pub note: Note, pub k: Dg, pub seed: Seed }
/// The trial Out.
pub fn trial_out<K: Kem>(su: Suite, ovk: &Dg, ct: &[u8], out: &[u8], p: &Place) -> Option<Record> {
    let adr = xor(out, &su.fnn(&by(ovk), "out", &[&by(&p.ad), &by(&p.cm), &by(&Z)], OUT));
    let seed = payer_seed::<K>(su, ovk, &p.ad, &adr, &Z);
    let n = K::note_seed(&seed, &p.ad);
    let pk = dg(&adr[..32]);
    let k = K::note_key(&n, &p.ad, &K::lab(&n, kem::dx(ct), &p.ad), &pk);
    open(su, &k, &pk, p).map(|note| Record { adr, note, k, seed })
}
/// Credit, on a detection server's answer; dc is the digest of the ciphertext's bulk.
pub fn credit<K: Kem>(ivk: &Ivk<K>, mu: &Seed, dx: &[u8; 16], dc: &Dg, p: &Place) -> Option<Found> {
    if !K::REENCRYPTS || !K::canonical(mu) { return None; }
    let d = K::lab(mu, dx, &p.ad);
    let a = ivk.address(&d);
    let k = K::note_key(mu, &p.ad, &d, &a.pk);
    let again = split_ct(&K::enc(&d, &a.sg, &a.ek, mu, &p.ad));
    let note = open(ivk.su, &k, &a.pk, p)?;
    need("credit.bulk", again.1 == *dc && again.0 == dx).then(|| Found { note, bl: ivk.blind(&d), k, d: Some(d) })
}
/// An address and the payer's seed prove delivery. tv is as in payable, and shown is the fingerprint that the payee showed.
pub fn delivered<K: Kem>(su: Suite, tv: impl Fn(u8) -> Option<Dg>, shown: &Dg, to: &Address, seed: &Seed, ct: &[u8], p: &Place) -> Option<Note> {
    if !need("delivered.shown", to.payable::<K>(su, tv).ok()? == *shown) { return None; }
    if !K::canonical(seed) || !need("delivered.ct", K::enc(&to.d, &to.sg, &to.ek, seed, &p.ad) == ct) { return None; }
    open(su, &K::note_key(&K::note_seed(seed, &p.ad), &p.ad, &to.d, &to.pk), &to.pk, p)
}
