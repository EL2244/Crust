//! The protocol's hashes and coin streams (SPEC.md 3.1, 9.3).

use crate::params_ctx::{embed, Ctx, Error, F};
use crate::linalg::norm_sq;
use crate::params::{Ladder, FP_WORDS, MAX_INPUT_LEN, MAX_TAG_TRIES};
use crate::sample::{gauss, gauss_words};
use crate::tags::{tag, CHECK, H1, H2, KID, N_INIT, SYS_CLIENT, TAG_HASH};
use crate::transcript::Transcript;
use crate::wire::put_fp;
use crate::xof::{hash, hash2, Digest, Stream, Xof};
use alloc::vec::Vec;
use sylvanite_ct::{public64, public_bool};

/// The first n words of a stream.
pub fn coins(cx: &Ctx, kind: u8, seed: &Digest, sid: u64, n: usize) -> Vec<u64> {
    let mut x = Stream::new(tag(cx.s.id, kind, 0), seed, sid);
    let mut out = alloc::vec![0u64; n];
    x.fill(&mut out);
    out
}

/// n Gaussian samples from a stream.
pub fn gaussians(cx: &Ctx, lad: &Ladder, kind: u8, seed: &Digest, sid: u64, n: usize) -> Vec<i64> {
    let steps = &lad.steps[0..lad.len];
    let c = coins(cx, kind, seed, sid, gauss_words(steps, n));
    let mut out = alloc::vec![0i64; n];
    gauss(steps, &c, &mut out);
    out
}

/// The first FP_WORDS words of output as an integer mod p.
pub(crate) fn wide(cx: &Ctx, t: Transcript) -> F {
    let b = t.block();
    cx.fc.from_wide(&b[0..FP_WORDS])
}

/// A transcript that has absorbed the key id and the tag.
pub(crate) fn start(cx: &Ctx, kind: u8, index: u32, kid: &Digest, info: &[u8]) -> Transcript {
    let mut t = Transcript::new(tag(cx.s.id, kind, index));
    t.field_digest(kid);
    t.field(info);
    t
}

/// x(input). An input that is too long or has x = 0 is refused.
pub fn point(cx: &Ctx, kid: &Digest, info: &[u8], input: &[u8]) -> Result<F, Error> {
    if input.len() >= MAX_INPUT_LEN {
        return Err(Error::InvalidInput);
    }
    let mut t = start(cx, H1, 0, kid, info);
    t.field(input);
    let x = wide(cx, t);
    // The verdict is returned to the caller.
    if public64(cx.fc.is_zero(&x)) == 1 { Err(Error::InvalidInput) } else { Ok(x) }
}

/// The tag value h and its lift. In untagged suites h is zero and enc is empty.
pub struct Tweak {
    pub h: F,
    /// enc(h).
    pub enc: Vec<u8>,
    /// The lift of h in R_q, on values.
    pub hh: Vec<u64>,
}

fn tag_try(cx: &Ctx, kid: &Digest, info: &[u8], c: u32) -> Option<Tweak> {
    let t = start(cx, TAG_HASH, c, kid, info);
    let h = wide(cx, t);
    let a = cx.sl.round_lift(&cx.fc, &h);
    // A function of the key id and the tag.
    if public_bool(norm_sq(&a) <= cx.s.fh_sq as u128) {
        let mut enc = Vec::new();
        put_fp(cx, &h, &mut enc);
        Some(Tweak { h, enc, hh: embed(&cx.rg, cx.s.s, &a) })
    } else {
        None
    }
}

fn tag_lift(cx: &Ctx, kid: &Digest, info: &[u8]) -> Option<Tweak> {
    let mut r = None;
    let mut c = 0;
    while c < MAX_TAG_TRIES {
        match tag_try(cx, kid, info, c) {
            Some(t) => {
                r = Some(t);
                c = MAX_TAG_TRIES;
            }
            None => c += 1,
        }
    }
    r
}

/// Checks the tag and computes its value.
pub fn tweak(cx: &Ctx, kid: &Digest, info: &[u8]) -> Result<Tweak, Error> {
    if cx.s.tau == 1 {
        if info.len() != 0 {
            return Err(Error::InvalidInput);
        }
        return Ok(Tweak { h: cx.fc.zero(), enc: Vec::new(), hh: alloc::vec![0u64; cx.s.deg] });
    }
    if info.len() >= MAX_INPUT_LEN {
        return Err(Error::InvalidInput);
    }
    match tag_lift(cx, kid, info) {
        Some(t) => Ok(t),
        None => Err(Error::InvalidInput),
    }
}

/// h_0 of the client proof.
pub fn statement(cx: &Ctx, kid: &Digest, info: &[u8], tw: &Tweak, ct: &[u8]) -> Digest {
    let mut t = start(cx, SYS_CLIENT | N_INIT, 0, kid, info);
    t.field(&tw.enc);
    t.field(ct);
    t.digest()
}

/// The check hash over the encoded values Y || Z.
pub fn check(cx: &Ctx, kid: &Digest, info: &[u8], ct: &[u8], yz: &[u8]) -> Digest {
    let mut t = start(cx, CHECK, 0, kid, info);
    t.field(ct);
    t.field(yz);
    t.digest()
}

/// The PRF output for the unblinded value f.
pub fn output(cx: &Ctx, kid: &Digest, info: &[u8], input: &[u8], f: &F) -> Digest {
    let mut enc = Vec::new();
    put_fp(cx, f, &mut enc);
    let mut t = start(cx, H2, 0, kid, info);
    t.field(input);
    t.field(&enc);
    t.digest()
}

/// The digest of the key proof.
pub fn proof_digest(cx: &Ctx, proof: &[u64]) -> Digest {
    hash(tag(cx.s.id, KID, 2), proof)
}

/// The key id from the body and the digest of the key proof.
pub fn key_id(cx: &Ctx, body: &[u64], d_proof: &Digest) -> Digest {
    let d_body = hash(tag(cx.s.id, KID, 1), body);
    hash2(tag(cx.s.id, KID, 0), &d_body, d_proof)
}
