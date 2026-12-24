//! A coordinator that is played by hand, on ideal batches, and the key in the clear.
use super::{Fail, World};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use mldsa::encode::SecretParts;
use mldsa::{Poly, ring};
use nunatak_cores::ideal::{Clear, Twist};
use nunatak_cores::items::{Name, Order, Seen};
use nunatak_cores::party::{NEXT, REPLY, START};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Abort, Approval};
use seed_engine::fq::{self, F};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::name::Request;
use seed_engine::wire;

/// A world on ideal batches, with three stages, in which all leave out the same rules.
pub fn world(form: Form, f: usize, label: &'static str, twist: Twist, without: u64) -> World {
    let mut w = World::dealt(&Profile::row(form, f, 2 * f + 1, 3).unwrap(), Long::Aes, Seeds::Fixed(label));
    w.ideal = Some(twist);
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    w.coordinator.leave_out(without);
    w
}

/// The secret key of a dealt world.
pub fn secret(w: &World) -> SecretParts {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &w.seeds.get("key", 0, 0), &mut pk, &mut sk) && pk == w.pk());
    mldsa::encode::sk_decode(MlDsa65, &sk)
}

pub fn polys<const N: usize>(v: &[u32]) -> [Poly; N] {
    core::array::from_fn(|i| v[256 * i..256 * (i + 1)].try_into().unwrap())
}

/// FIPS 204's loop on the nonce y: the signature, or None.
pub fn stock(w: &World, mu: &[u8; 64], y: &[u32]) -> Option<Vec<u8>> {
    let (s, mut z, mut v) = (secret(w), polys::<5>(y), [[0; 256]; 6]);
    let inside = y.iter().all(|y| (-(1 << 19) + 1..=1 << 19).contains(&ring::centre(*y)));
    w.parties[0].group().matrix().times(&z, &mut v);
    let w1 = v.map(|v| mldsa::round::high_bits(MlDsa65, &v));
    let c_tilde = mldsa::hash::commitment_hash(MlDsa65, mu, &w1);
    let (c, mut h, mut low) = (mldsa::sample::challenge(MlDsa65, &c_tilde), [[false; 256]; 6], 0);
    (0..5).for_each(|i| ring::add_assign(&mut z[i], &ring::multiply(&c, &s.s1[i])));
    for i in 0..6 {
        ring::sub_assign(&mut v[i], &ring::multiply(&c, &s.s2[i]));
        low = low.max(ring::signed_norm(&mldsa::round::low_bits(MlDsa65, &v[i])));
        let before = mldsa::round::high_bits(MlDsa65, &v[i]);
        ring::add_assign(&mut v[i], &ring::multiply(&c, &s.t0[i]));
        h[i] = mldsa::round::differences(&mldsa::round::high_bits(MlDsa65, &v[i]), &before);
    }
    let mut sig = vec![0; MlDsa65.sig_len()];
    let short = inside && ring::vector_norm(&z, 5) < (1 << 19) - 196 && low < 261888 - 196;
    (short && mldsa::encode::sig_encode(MlDsa65, &c_tilde, &z, &h, &mut sig)).then_some(sig)
}

pub fn clear<'a>(w: &'a World, batch: &Digest, k: usize) -> &'a Clear {
    &w.clear.iter().find(|c| c.0 == *batch).unwrap().1[k]
}

pub fn mu(w: &World, message: &[u8]) -> [u8; 64] {
    mldsa::hash::mu(w.parties[0].group().tr(), b"", message).unwrap()
}

pub fn approval(w: &World, message: &[u8]) -> Approval {
    Approval::new(w.parties[0].group(), b"", message).unwrap()
}

pub fn set(ids: &[usize]) -> u32 {
    ids.iter().fold(0, |s, j| s | 1 << j)
}

/// A request for an order, on fresh salts.
pub fn request(w: &mut World, order: &Order) -> Request {
    let salts =
        w.salts(&mut Meter::new(w.terms.n)).unwrap().iter().map(|s| s[..].try_into().unwrap()).collect();
    let (kid, setup) = (w.parties[0].group().kid, w.parties[0].secrets().1.name);
    Request { kid, setup, preparers: set(&w.preparers), outsiders: 0, body: order.encode(), salts }
}

/// An ideal batch with these items.
pub fn batch(w: &mut World, attempts: Vec<Vec<Option<Name>>>) -> Result<Seen, Fail> {
    let order = Order { signers: set(&w.signers), approvers: 0, attempts };
    let request = request(w, &order).encode();
    w.run_ideal(&request, &order, w.ideal.unwrap())
}

/// The name of a new item, with three stages.
pub fn name(seen: &Seen, k: usize, part: usize) -> Option<Name> {
    Some(Name { batch: seen.digest, index: 4 * k + part })
}

pub fn entry(kind: u8, seen: &Seen, k: usize, reply: &[u8]) -> Vec<u8> {
    [&[kind], &seen.digest[..8], &[k as u8], reply].concat()
}

/// A reply, and the call for the next step.
pub fn on(seen: &Seen, k: usize, reply: &[u8]) -> Vec<u8> {
    [entry(REPLY, seen, k, reply), entry(NEXT, seen, k, &[])].concat()
}

/// The same entries to all signers.
pub fn ask(w: &mut World, message: &[u8], entries: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
    let a = approval(w, message);
    w.signers.clone().iter().map(|&j| w.parties[j].sign(&a, entries)).collect()
}

pub fn xor(all: &[Vec<u8>]) -> Vec<u8> {
    (0..all[0].len()).map(|i| all.iter().fold(0, |s, m| s ^ m[i])).collect()
}

pub fn residues(message: &[u8], count: usize) -> Vec<u32> {
    wire::take_residues(&message[..wire::bytes(count, 23)], count).unwrap()
}

pub fn add(all: &[Vec<u8>], count: usize) -> Vec<u32> {
    let each: Vec<_> = all.iter().map(|m| residues(m, count)).collect();
    (0..count).map(|l| each.iter().fold(0, |s, x| ring::add(s, x[l]))).collect()
}

pub fn bytes(values: &[u32]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_values(&mut out, values, 23);
    out
}

/// The private sums toward signer number v, from the answers to the nonce.
pub fn tags(all: &[Vec<u8>], v: usize) -> Vec<u8> {
    let (mut x, mut y, mut out) = (F::ZERO, K::ZERO, Vec::new());
    for j in (0..all.len()).filter(|j| *j != v) {
        let part = &all[j][3680 + 64 * (v - (v > j) as usize)..];
        (x, y) = (x.plus(&wire::take_f(&part[..32]).unwrap()), y.plus(&K::decode(&part[32..])));
    }
    wire::put_f(&mut out, &x);
    y.encode(&mut out);
    out
}

/// Starts an attempt, and gives the view after the true top.
pub fn top(w: &mut World, seen: &Seen, k: usize, message: &[u8]) -> Result<View, Abort> {
    let reply = xor(&ask(w, message, &entry(START, seen, k, &[]))?);
    Ok(view(w, seen, k, message, &reply))
}

pub fn view(w: &World, seen: &Seen, k: usize, message: &[u8], top: &[u8]) -> View {
    let limits = Limits::new(w.parties[0].group());
    let mut view = View::new(&limits, &seen.attempts[k].1, &mu(w, message));
    assert!(view.take(&limits, 0, top).unwrap());
    view
}

/// The s with first - second = factor (c1 - c2) s, polynomial by polynomial.
pub fn solve(first: &[u32], second: &[u32], factor: u32, c1: &Poly, c2: &Poly) -> Vec<Poly> {
    let mut gap = *c1;
    ring::sub_assign(&mut gap, c2);
    ring::ntt(&mut gap);
    let inverse = gap.map(|x| fq::inverse(ring::mul(x, factor)));
    let one = |i: usize| {
        let mut d: Poly = core::array::from_fn(|j| ring::sub(first[256 * i + j], second[256 * i + j]));
        ring::ntt(&mut d);
        ring::multiply_out(&d, &inverse)
    };
    (0..first.len() / 256).map(one).collect()
}
