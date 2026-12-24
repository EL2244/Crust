//! The protocol binds both proofs to everything public.
mod common;
use sylvanite_core::params::{DIGEST_BYTES, HW, REF_LEN};
use common::*;
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::phash::{statement, tweak, Tweak};
use sylvanite_core::wire::{body_words, ct_words};
use sylvanite_core::{client, keygen, server};

#[test]
fn keys_and_requests() {
    for (i, (_, s)) in suites().into_iter().enumerate() {
        let (cx, mut r) = (Ctx::new(&small(s)), Rng::new(i as u64));
        let (pk, _) = keygen::generate(&cx, &[1; HW]).unwrap();
        let (pk2, _) = keygen::generate(&cx, &[2; HW]).unwrap();
        let (key, key2) = (keygen::validate(&cx, &pk).unwrap(), keygen::validate(&cx, &pk2).unwrap());
        let nb = 2 + 8 * body_words(&cx);
        let mut at = vec![0, 1, 2, REF_LEN, 2 + DIGEST_BYTES, nb - 8, nb - 1, nb, pk.len() - 1];
        at.extend((0..24).map(|j| 2 + DIGEST_BYTES + j * (nb - 2 - DIGEST_BYTES) / 24 + r.w() as usize % 64));
        for p in at { let mut b = pk.clone(); b[p] ^= 1 << (r.w() % 8); assert!(keygen::validate(&cx, &b).is_err(), "pk byte {p}"); }
        assert!(keygen::validate(&cx, &[&pk[..nb], &pk2[nb..]].concat()).is_err());
        assert!(keygen::validate(&cx, &[&pk2[..2 + DIGEST_BYTES], &pk[2 + DIGEST_BYTES..]].concat()).is_err());
        let mut other = small(s);
        other.pd[0] ^= 1;
        assert!(keygen::validate(&Ctx::new(&other), &pk).is_err());

        let info: &[u8] = if s.tau == 2 { b"tag" } else { b"" };
        let blind = |n: u64| client::blind(&cx, &key, info, (0..s.n_main).map(|j| vec![j as u8]).collect(), &[n; HW]).unwrap().0;
        let (req, req2, nc) = (blind(1), blind(2), 8 * ct_words(&cx));
        let ok = |k, t: &[u8], q: &[u8]| server::verify_request(&cx, k, t, q).is_some();
        assert!(ok(&key, info, &req) && !ok(&key2, info, &req) && !ok(&key, b"tah", &req) && !ok(&key, b"tag\0", &req));
        assert!(!ok(&key, info, &[&req2[..nc], &req[nc..]].concat()));
        let mut at = vec![0, nc - 1, nc, req.len() - 1];
        at.extend((0..64).map(|j| j * nc / 64 + r.w() as usize % 32));
        for p in at { let mut b = req.clone(); b[p] ^= 1 << (r.w() % 8); assert!(!ok(&key, info, &b), "request byte {p}"); }
        for n in (0..64).chain([nc - 8, nc, nc + 8, req.len() - 8, req.len() - 1]) { assert!(!ok(&key, info, &req[..n])); }
        let mut renamed = keygen::validate(&cx, &pk).unwrap();
        renamed.kid[5] ^= 1;
        assert!(!ok(&renamed, info, &req));

        let tw = tweak(&cx, &key.kid, info).ok().unwrap();
        let h = |kid, t: &[u8], enc: &[u8], ct: &[u8]| statement(&cx, kid, t, &Tweak { h: tw.h, enc: enc.to_vec(), hh: vec![] }, ct);
        let mut hs = vec![h(&key.kid, b"ab", b"cd", b"ef"), h(&key2.kid, b"ab", b"cd", b"ef"), h(&key.kid, b"a", b"bcd", b"ef"), h(&key.kid, b"ab", b"c", b"def"),
            h(&key.kid, b"ac", b"cd", b"ef"), h(&key.kid, b"ab", b"ce", b"ef"), h(&key.kid, b"ab", b"cd", b"eg"), h(&key.kid, b"ab", b"cd", b"ef\0")];
        hs.sort();
        hs.dedup();
        assert_eq!(hs.len(), 8);
    }
}
