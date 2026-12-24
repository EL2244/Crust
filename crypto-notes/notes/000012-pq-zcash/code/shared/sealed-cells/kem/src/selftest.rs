//! The self-test that gates key generation, Addr, the test of a key, Enc and Fill.
//!
//! It runs each arithmetic step against slow arithmetic written from the text, compares outputs with known answers
//! that `cross.py` computes on a second implementation, and tries ciphertexts that Dec must refuse.
use crate::{hash::*, keccak::*, mlkem::*, pad, *};
use std::{cell::Cell, sync::OnceLock};
use tiny_keccak::{Hasher, Sha3, Shake};

type Res = Result<(), &'static str>;
fn want(ok: bool, step: &'static str) -> Res { if ok { Ok(()) } else { Err(step) } }
thread_local!(static TESTING: Cell<bool> = const { Cell::new(false) });

/// Panics unless the instance's self-test passes. The test runs once per process, on a thread that sees no deleted check.
pub fn ready<K: Kem + ?Sized>() {
    static PASSED: [OnceLock<bool>; 256] = [const { OnceLock::new() }; 256];
    let cell = &PASSED[K::BYTE as usize];
    if cell.get() == Some(&true) || TESTING.get() { return }
    let run = || { TESTING.set(true); K::self_test() };
    let apart = || std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, run).unwrap().join().unwrap_or(false)
    });
    assert!(*cell.get_or_init(apart), "the self-test of {} failed", K::NAME);
}
/// Runs f on this thread without the self-test, to print known answers.
pub fn untested<T>(f: impl FnOnce() -> T) -> T { TESTING.set(true); let r = f(); TESTING.set(false); r }
fn report(r: Res) -> bool { r.inspect_err(|step| eprintln!("self-test: {step}")).is_ok() }
/// For MK, MKs and KS.
pub fn wrapper<K: Kem>() -> bool {
    static SHARED: OnceLock<Res> = OnceLock::new();
    let shared = || { hashes()?; residues()?; transform()?; samplers()?; standard()?; code_steps()?; code() };
    report(SHARED.get_or_init(shared).and_then(|_| answers::<K>()).and_then(|_| refusals::<K>()))
}
/// For D87, whose arithmetic is tested beside its C code.
pub fn known_answer<K: Kem>() -> bool { report(answers::<K>().and_then(|_| refusals::<K>())) }

fn stream(n: u64, len: usize) -> Vec<u8> {
    let (mut h, mut o) = (Shake::v256(), vec![0; len]);
    h.update(&n.to_le_bytes());
    h.finalize(&mut o);
    o
}
fn array<const L: usize>(n: u64) -> [u8; L] { stream(n, L).try_into().unwrap() }
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn known(name: &str) -> Option<&'static str> {
    include_str!("known.txt").lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
}

// ---- known answers

/// SHA3-256 of all that 32 payments and fillers give. Case n takes d, mu, ad and pk from SHAKE256 of 100 + n, and dt from SHAKE256 of n / 8.
pub fn answer<K: Kem>() -> String {
    let (mut h, mut o) = (Sha3::v256(), [0; 32]);
    h.update(K::id());
    for w in 0..4 {
        let key = K::key(&dg(&stream(w, 32)));
        for n in 8 * w..8 * w + 8 {
            let x = stream(100 + n, 112);
            let (d, mu, ad, pk) = (x[..16].try_into().unwrap(), K::seed(x[16..48].try_into().unwrap()), dg(&x[48..]), dg(&x[80..]));
            let (sg, ek) = (K::tag(&key, &d), K::addr(&key, &d));
            let seed = K::note_seed(&mu, &ad);
            for part in [&by(&sg)[..], &ek, &K::enc(&d, &sg, &ek, &mu, &ad), &seed, &by(&K::note_key(&seed, &ad, &d, &pk)), &K::fill(&pk)] {
                h.update(part)
            }
        }
    }
    h.finalize(&mut o);
    hex(&o)
}
fn answers<K: Kem>() -> Res { want(known(&format!("{:02x}", K::BYTE)) == Some(&answer::<K>()), "known answer") }
/// SHA3-256 of keys, ciphertexts, shared keys and rejection keys of ML-KEM-1024 on 16 seeds.
pub fn standard_answer<B: MlKem>() -> String {
    let (mut h, mut o) = (Sha3::v256(), [0; 32]);
    for n in 0..16 {
        let (dk, ek) = B::keygen(&array(n));
        let (k, mut ct) = B::encaps(&ek, &array(100 + n));
        for part in [&ek[..], &ct, &k, &B::decaps(&dk, &ct)] { h.update(part) }
        ct[n as usize * 104] ^= 1 << (n % 8);
        h.update(&B::decaps(&dk, &ct))
    }
    h.finalize(&mut o);
    hex(&o)
}
fn standard() -> Res {
    want(known("ml-kem") == Some(&standard_answer::<Own>()), "known answer of ML-KEM")?;
    let (dk, ek) = Own::keygen(&array(0));
    let (k, ct) = Own::encaps(&ek, &array(1));
    for p in 0..CT { let mut c = ct; c[p] ^= 1 << (p % 8); want(p % 7 > 0 || Own::decaps(&dk, &c) != k, "implicit rejection")? }
    for p in [0, 1, 511, 512, 1022, 1023] { for x in [Q as u16 - 1, Q as u16, 4095] {
        let mut e = ek.clone();
        let (at, shift) = (3 * (p / 2) + p % 2, 4 * (p % 2));
        let w = u16::from_le_bytes([e[at], e[at + 1]]) & !(4095 << shift) | x << shift;
        e[at..at + 2].copy_from_slice(&w.to_le_bytes());
        want(check_key(&e) == (x < Q as u16), "check of a key")?
    } }
    want(!check_key(&ek[1..]), "length of a key")
}

// ---- what Dec must accept and refuse

fn refusals<K: Kem>() -> Res {
    let (key, other) = (K::key(&[1; 4]), K::key(&[2; 4]));
    let refused = |c: &[u8], ad: &Dg| K::dec(&key, c, ad) == Decrypted::default();
    let mut addresses: Vec<(Div, Vec<u8>)> = vec![];
    for n in 0..if K::EK == EK { 64 } else { 4 } {
        let (d, mu, ad) = (array(n), K::seed(array(200 + n)), dg(&stream(300 + n, 32)));
        let (sg, ek) = (K::tag(&key, &d), K::addr(&key, &d));
        let (c, seed) = (K::enc(&d, &sg, &ek, &mu, &ad), K::note_seed(&mu, &ad));
        want(K::dec(&key, &c, &ad) == Decrypted { ok: true, d, n: seed, more: vec![] }, "Dec")?;
        want(K::lab(&seed, dx(&c), &ad) == d && c.len() == K::CT, "Lab")?;
        want(K::dec(&other, &c, &ad) == Decrypted::default(), "another wallet")?;
        want(refused(&c, &sg), "another label")?;
        want(refused(&K::enc(&d, &ad, &ek, &mu, &ad), &ad), "another tag")?;
        want(refused(&K::fill(&ad), &ad), "filler")?;
        for (_, e) in addresses.iter().rev().filter(|a| a.1 != ek).take(3) {
            want(refused(&K::enc(&d, &sg, e, &mu, &ad), &ad), "another scope")?
        }
        let step = if K::EK == EK { 64 } else { 512 };
        for p in (n as usize..K::CT).step_by(step).chain([K::CT - 1 - n as usize]) {
            let mut bad = c.clone();
            bad[p] ^= 1 << (p / 64 % 8);
            want(refused(&bad, &ad), "a flipped bit")?
        }
        if K::EK == EK && K::CT >= pad::LEN {
            let (word, again) = (pad::decode(&c[..pad::LEN]), pad::lift(&pad::decode(&c[..pad::LEN]).inner(), &array(n)));
            let one = (0..1024).map(|i| (i + 16 * n as usize) % 1024).find(|i| word.l[*i] != again.l[*i]).unwrap();
            let mut l = word.l;
            l[one] = again.l[one];
            let mut z = word.z;
            z[n as usize % 4] ^= 1;
            for w in [pad::Word { l, ..word.clone() }, pad::Word { z, ..word.clone() }, again] {
                want(refused(&[&pad::inverse(&w)[..], &c[pad::LEN..]].concat(), &ad), "another lift")?
            }
        }
        addresses.push((d, ek));
    }
    Ok(())
}

// ---- arithmetic

fn hashes() -> Res {
    fn lanes<const M: usize>() -> bool {
        let msg: [[u8; M]; 8] = std::array::from_fn(|l| array(l as u64));
        let got: [[u8; 64]; 8] = read8(&absorb8(&[0; 25], 136, 31, &msg));
        (0..8).all(|l| { let (mut h, mut o) = (Shake::v256(), [0; 64]); h.update(&msg[l]); h.finalize(&mut o); o == got[l] })
    }
    want(lanes::<33>() && lanes::<48>() && lanes::<64>() && lanes::<80>() && lanes::<112>() && lanes::<135>(), "eight sponges")?;
    let (a, mut b) = (stream(1, 64), stream(1, 64));
    for p in 0..64 { for x in 1..=255 { b[p] ^= x; want(!eq(&a, &b), "comparison")?; b[p] ^= x } }
    want(mask8(true) == 255 && mask8(false) == 0, "mask")
}
const QL: i64 = Q as i64;
fn residues() -> Res {
    for a in i16::MIN..=i16::MAX {
        want(barrett(a).abs() <= Q / 2 + 1 && freeze(a) as i64 == (a as i64).rem_euclid(QL), "Barrett reduction")?;
        for z in [1, -1, 17, 1353, 1441, Q / 2, -Q / 2, 758] {
            let r = mont(a, z);
            want(r.abs() < Q && ((r as i64) << 16).rem_euclid(QL) == (a as i64 * z as i64).rem_euclid(QL), "Montgomery product")?
        }
        for high in [0, 1, -1, 1000, -1000, 1663, -1664] {
            let x = (high << 16) + a as u16 as i32;
            let r = mont32(x);
            want(r.abs() < Q && ((r as i64) << 16).rem_euclid(QL) == (x as i64).rem_euclid(QL), "Montgomery reduction")?
        }
    }
    let round = |x: i64, d: u32| ((x << (d + 1)) + QL) / (2 * QL) % (1 << d);
    for x in 0..Q as u16 {
        want(compress::<11>(x) as i64 == round(x as i64, 11) && compress::<5>(x) as i64 == round(x as i64, 5), "Compress")?;
        want(message_bit(x as i16) as i64 == round(x as i64, 1), "Compress to one bit")?
    }
    for y in 0..2048u16 {
        want(decompress::<11>(y) as i64 == (QL * y as i64 + 1024) / 2048, "Decompress")?;
        want(decompress::<5>(y % 32) as i64 == (QL * (y % 32) as i64 + 16) / 32, "Decompress")?
    }
    let (c, bytes) = (Inner::from_bytes(&stream(2, CT)), stream(2, CT));
    let bits = |at: usize, n: usize| (0..n).map(|k| ((bytes[(at + k) / 8] >> ((at + k) % 8) & 1) as u16) << k).sum::<u16>();
    want((0..1024).all(|i| c.u[i] == bits(11 * i, 11)) && (0..256).all(|i| c.v[i] as u16 == bits(11264 + 5 * i, 5)), "unpacking")?;
    want(c.to_bytes()[..] == bytes, "packing")?;
    for p in 0..8 * CT { let mut b = bytes.clone(); b[p / 8] ^= 1 << (p % 8); want(!c.same(&Inner::from_bytes(&b)), "comparison of ciphertexts")? }
    Ok(())
}
/// The transform and its inverse on a basis and on vectors of extreme values, against FIPS 203's definition.
fn transform() -> Res {
    let power: Vec<i64> = (0..256).scan(1, |t, _| { let x = *t; *t = x * 17 % QL; Some(x) }).collect();
    let slow = |f: &[i64]| -> Vec<i64> { (0..256).map(|i| {
        let e = 2 * ((i as u8 / 2).reverse_bits() as usize >> 1) + 1;
        (0..128).map(|j| f[2 * j + i % 2] * power[e * j % 256]).sum::<i64>().rem_euclid(QL)
    }).collect() };
    let basis = (0..256).map(|p| (0..256).map(|i| (i == p) as i64 * (QL - 1)).collect::<Vec<_>>());
    let signs = (0..256usize).map(|m| (0..256).map(|i| if (i & m).count_ones() % 2 == 0 { QL - 1 } else { 1 - QL }).collect());
    for f in basis.chain(signs) {
        let (mut a, mut b) = (Batch([[0; 4]; 256]), Batch([[0; 8]; 256]));
        for i in 0..256 { a.0[i] = [f[i] as i16; 4]; b.0[i] = [f[i] as i16; 8] }
        ntt(&mut a);
        intt(&mut b);
        let lane = |x: &[i16]| x.iter().all(|y| *y == x[0]).then_some(x[0] as i64);
        let (Some(a), Some(b)) = (a.0.iter().map(|x| lane(x)).collect::<Option<Vec<_>>>(), b.0.iter().map(|x| lane(x)).collect::<Option<Vec<_>>>())
            else { return Err("lanes of the transform") };
        want(a.iter().zip(slow(&f)).all(|(x, y)| x.abs() <= QL / 2 + 1 && x.rem_euclid(QL) == y), "transform")?;
        want(b.iter().all(|x| x.abs() < QL) && slow(&b).iter().zip(&f).all(|(x, y)| *x == (y << 16).rem_euclid(QL)), "inverse transform")?
    }
    Ok(())
}
fn samplers() -> Res {
    for n in 0..8 {
        let seed = array(n);
        let e = noise8(&seed, n as u8);
        for l in 0..8 {
            let (mut h, mut b) = (Shake::v256(), [0; 128]);
            h.update(&seed);
            h.update(&[n as u8 + l as u8]);
            h.finalize(&mut b);
            let bit = |i: usize| (b[i / 8] >> (i % 8) & 1) as i16;
            let slow: [i16; 256] = std::array::from_fn(|i| bit(4 * i) + bit(4 * i + 1) - bit(4 * i + 2) - bit(4 * i + 3));
            want(noise1(&seed, n as u8 + l as u8) == slow && (0..256).all(|i| e.0[i][l] == slow[i]), "noise")?
        }
    }
    for n in 0..64 { // about one entry in a hundred needs a fourth block
        let rho = stream(n, 32);
        for (e, entry) in matrix(&rho).iter().enumerate() {
            let (mut h, mut b) = (Shake::v128(), [0; 840]);
            h.update(&rho);
            h.update(&[e as u8 % 4, e as u8 / 4]);
            h.finalize(&mut b);
            let all = b.chunks(3).flat_map(|c| [c[0] as i16 + 256 * (c[1] as i16 % 16), c[1] as i16 / 16 + 16 * c[2] as i16]);
            want(all.filter(|x| *x < Q).take(256).eq(entry.iter().copied()), "matrix")?
        }
    }
    Ok(())
}

/// Integers as little-endian digits of one byte.
mod slow {
    pub type Int = Vec<u8>;
    pub fn mul_add(a: &[u8], m: u64, mut c: u128) -> Int {
        let mut o: Int = a.iter().map(|x| { c += *x as u128 * m as u128; let y = c as u8; c >>= 8; y }).collect();
        o.extend(&c.to_le_bytes());
        while o.last() == Some(&0) { o.pop(); }
        o
    }
    pub fn div(a: &[u8], d: u64) -> (Int, u64) {
        let (mut o, mut r) = (vec![0; a.len()], 0u128);
        for i in (0..a.len()).rev() { r = r << 8 | a[i] as u128; o[i] = (r / d as u128) as u8; r %= d as u128 }
        (o, r as u64)
    }
    pub fn product(a: &[u8], b: &[u8]) -> Int {
        let mut columns = vec![0u32; a.len() + b.len()];
        for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { columns[i + j] += *x as u32 * *y as u32 } }
        let mut c = 0;
        columns.iter().map(|x| { c += x; let y = c as u8; c >>= 8; y }).collect()
    }
    pub fn state(a: &[u8]) -> [u64; 4] {
        assert!(a.iter().skip(32).all(|x| *x == 0));
        std::array::from_fn(|i| (0..8).map(|j| (*a.get(8 * i + j).unwrap_or(&0) as u64) << (8 * j)).sum())
    }
}
fn code_steps() -> Res {
    let (q, cp) = (Q as u64, |l: u64| (4096 * l + Q as u64) / (2 * Q as u64));
    for u in 0..=2048 { want(pad::lo(u) as u64 == (0..).find(|l| cp(*l) >= u as u64).unwrap(), "lo")? }
    for y in 0..q { want(pad::interval(y) == y.saturating_sub(1) / 104, "intervals of v")? }
    for k in (0..59).map(|b| (1u64 << b) / q).chain([q.pow(4) - 1, q.pow(3), q * q]) { for x in [k * q, k * q + 1, k * q + q - 1] {
        want(pad::div_q(x) == x / q, "division by q")?
    } }
    let edges = [0, 1, 2, 127, 128, (1 << 32) - 1, 1 << 32, (1 << 57) - 1, 1 << 57, (1 << 63) - 1, 1 << 63, !0 - 1, !0];
    for d in [q.pow(5) << 5, 104 << 57, 105 << 57] {
        let random = base::words(&stream(d, 8 << 16));
        let near = |k: u64, r: u64| k as u128 * d as u128 + r as u128;
        let cases = edges.iter().chain(&random).flat_map(|k| [0, 1, 2, d / 2, d - 2, d - 1, k % d].map(|r| near(*k, r)));
        for x in cases {
            let mut hi = (x >> 64) as u64;
            want(pad::div21(&mut hi, x as u64, d, pad::reciprocal(d)) as u128 == x / d as u128 && hi as u128 == x % d as u128, "division")?
        }
    }
    let ct = Inner::from_bytes(&stream(3, CT));
    for j in 0..4 { // three times 55..56 carries from the lowest word to the highest
        let (mut coins, mut b) = ([0x55; 184], [0; 4]);
        (coins[128], b[j]) = (0x56, 3);
        want(pad::lift_at(&ct, &coins, &b).z == slow::state(&slow::product(&coins[128..], &base::bytes(&b))[56..]), "longest carry")?
    }
    for n in 0..20000 { // limbs that make carries run
        let pick = |i: u64| { let r = base::words(&stream(n << 8 | i, 16)); if r[0] % 4 == 0 { r[1] } else { edges[r[0] as usize / 4 % edges.len()] } };
        let (tau, b): ([u64; 7], [u64; 4]) = (std::array::from_fn(|i| pick(i as u64)), std::array::from_fn(|i| pick(7 + i as u64)));
        let coins: pad::Coins = cat(&[&[0; 128], &base::bytes(&tau)]);
        want(pad::lift_at(&ct, &coins, &b).z == slow::state(&slow::product(&coins[128..], &base::bytes(&b))[56..]), "product of tau and B")?;
        let (o, top) = pad::mul_add(&b, tau[0], tau[1]);
        let mut e = slow::mul_add(&base::bytes(&b), tau[0], tau[1] as u128);
        e.resize(64, 0);
        want(o == slow::state(&e[..32]) && top == slow::state(&e[32..])[0], "product and sum")?
    }
    Ok(())
}
fn code() -> Res {
    let (q, f, s) = (Q as u64, |v: u64| 104 + (v == 0) as u64, |v: u64| if v == 0 { 0 } else { 104 * v + 1 });
    let flat = |n: usize| [0, 255, 0x55, 0xaa, 1, 0x80].map(|b| vec![b; n]);
    for x in flat(pad::LEN).into_iter().chain((0..24).map(|n| stream(n, pad::LEN))) {
        let (word, bound) = pad::unc(&x);
        let (mut z, mut b) = (x[..24].to_vec(), [vec![0; 24], vec![1]].concat());
        for i in 0..256 {
            let t: u64 = (0..52).map(|k| 192 + 52 * i + k).map(|p| ((x[p / 8] >> (p % 8) & 1) as u64) << (p - 192 - 52 * i)).sum();
            let (a, e) = slow::div(&slow::mul_add(&z, 1 << 52, t as u128), q.pow(5));
            let v = (0..32).find(|v| s(*v) <= e % q && e % q < s(*v) + f(*v)).unwrap();
            want(word.v[i] as u64 == v && (0..4).all(|j| word.l[4 * i + j] as u64 == e / q.pow(j as u32 + 1) % q), "Unc")?;
            z = slow::mul_add(&a, f(v), (e % q - s(v)) as u128);
            b = slow::mul_add(&slow::div(&slow::mul_add(&b, 1 << 52, 0), q.pow(5)).0, f(v), 0);
        }
        want(word.z == slow::state(&z) && word == pad::decode(&x), "Unc's state")?;
        want(bound == slow::state(&b) && bound == pad::bound(&word.v), "Lift's bound")?;
        want(pad::inverse(&word)[..] == x, "inverse of Unc")?
    }
    let pairs = flat(CT).into_iter().flat_map(|c| flat(184).map(|k| (c.clone(), k)));
    for (c, k) in pairs.chain((0..200).map(|n| (stream(n, CT), stream(1000 + n, 184)))) {
        let ct = Inner::from_bytes(&c);
        let word = pad::lift(&ct, k[..].try_into().unwrap());
        let heavy = |u: u16| pad::lo(u + 1) - pad::lo(u) == 2;
        want((0..1024).all(|i| word.l[i] == pad::lo(ct.u[i]) + (heavy(ct.u[i]) && k[i / 8] >> (i % 8) & 1 == 1) as u16), "Lift")?;
        want(pad::decode(&pad::inverse(&word)) == word && word.inner() == ct, "Unc after Lift")?
    }
    let word = pad::decode(&stream(4, pad::LEN));
    for p in 0..1024 + 256 + 256 { for bit in 0..12 {
        let mut w = word.clone();
        match p { 0..1024 => w.l[p] ^= 1 << bit, 1024..1280 => w.v[p - 1024] ^= 1 << (bit % 5), _ => w.z[p / 64 % 4] ^= 1 << (p % 64) }
        want(!word.same(&w), "comparison of triples")?
    } }
    Ok(())
}
