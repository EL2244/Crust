#![allow(unexpected_cfgs)] #![cfg(not(keyed))]
use base::*;
fn mul(a: u64, b: u64, p: u64) -> u64 { let (mut r, mut a) = (0, a); for i in 0..64 { if b >> i & 1 == 1 { r ^= a; } a = a << 1 ^ if a >> 63 == 1 { p } else { 0 }; } r }
fn kd(d: &str) -> [u8; 32] { blake3::derive_key(&format!("pq shielded test{d}"), b"") } fn kh(k: &[u8], x: &[u8]) -> Vec<u8> { blake3::keyed_hash(k.try_into().unwrap(), x).as_bytes().to_vec() }
fn com(d: &str, m: &[u8], s: &[u8]) -> Vec<u8> { let (a, p) = (words(&shake("pq shielded test std T", b"", 120)), prover::field::kmul(1 << 63, 2)); let (m, w) = (words(m), words(s)); assert!(m.len() == 4 && w.len() == 12); let y: Vec<u64> = (0..4).map(|q| (0..12).fold(m[q], |x, k| x ^ mul(a[q + k], w[k], p))).collect(); kh(&kd(d), &[&bytes(&y)[..], s].concat()) }
fn x(t: &str, v: &Dg) -> (Vec<u8>, Vec<u8>) { let o = shake(&format!("pq shielded test std X 96 {t}"), &bytes(v), 128); (o[..32].to_vec(), o[32..].to_vec()) }
#[test] fn kat() { let p = prover::field::kmul(1 << 63, 2); let mut y = 2; for i in 1..=64 { y = mul(y, y, p); assert_eq!(y == 2, i == 64); } println!("kat: poly x^64+{p:x}");
  let mut r = Rng::new(5); for _ in 0..50 { let [nk, pol, bl, rho, rcm, meta, sa, s1, s2] = [0; 9].map(|_| r.dg()); let b = |d: &Dg| bytes(d); let (xn, xb, xr, xs) = (x("ow", &nk), x("pk", &bl), x("cm", &rcm), x("lk", &sa));
    let ow = com("ow", &kh(&kd("ow"), &[xn.0.clone(), b(&pol)].concat()), &xn.1); let pk = com("pk", &kh(&kd("pk"), &[ow.clone(), xb.0.clone()].concat()), &xb.1);
    let cm = com("cm", &kh(&kd("cm"), &[bytes(&[0, 77]), b(&rho), xr.0.clone(), pk.clone()].concat()), &xr.1); let lam = kh(&kd("leaf"), &[cm.clone(), b(&meta)].concat());
    let mut k = [0u8; 32]; for (j, q) in [&xn.0, &xr.0, &xb.0].iter().enumerate() { for (a, c) in k.iter_mut().zip(kh(q, &[&lam[..], &[j as u8]].concat())) { *a ^= c; } } let mut s = [0; 96]; blake3::Hasher::new_keyed(&k).update(&lam).update(&[3]).finalize_xof().fill(&mut s); let nf = com("nf", &lam, &s);
    let o = hk("ow", &[nk, pol].concat()); let q = hk("pk", &[o, bl].concat()); let c = hk("cm", &[&[0, 77][..], &rho, &rcm, &q].concat()); let l = hk("leaf", &[c, meta].concat());
    assert!(b(&o) == ow && b(&q) == pk && b(&c) == cm && b(&l) == lam && b(&hk("nf", &[nk, rcm, l, bl].concat())) == nf); assert_eq!(b(&hk("lk", &[sa, s1, s2].concat())), com("lk", &kh(&kd("lk"), &[b(&s1), b(&s2)].concat()), &xs.1));
    assert_eq!(b(&node(&s1, &s2)), kh(&kd("nt"), &[b(&s1), b(&s2)].concat())); for (a, z) in [("plf", "pl"), ("empty", "leaf"), ("sn", "st"), ("cl", "st"), ("U", "st"), ("stmt", "st")] { assert_eq!(b(&kdom(a)), kd(z)); } } }
