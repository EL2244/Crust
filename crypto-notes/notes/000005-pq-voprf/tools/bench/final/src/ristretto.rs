//! RFC 9497 ristretto255-SHA512, modes OPRF (0) and VOPRF (1), one element per request. For timing only.
pub use curve25519_dalek::Scalar;
use curve25519_dalek::ristretto::{CompressedRistretto, RistrettoPoint as Point};
use curve25519_dalek::traits::VartimeMultiscalarMul;
use sha2::{Digest, Sha512};

type E = [u8; 32];

fn sha(parts: &[&[u8]]) -> [u8; 64] {
    let mut h = Sha512::new();
    parts.iter().for_each(|p| h.update(p));
    h.finalize().into()
}

fn dst(label: &[u8], mode: u8) -> Vec<u8> {
    [label, b"OPRFV1-", &[mode], b"-ristretto255-SHA512"].concat()
}

/// expand_message_xmd to 64 bytes.
fn xmd(msg: &[u8], dst: &[u8]) -> [u8; 64] {
    let n = [dst.len() as u8];
    sha(&[&sha(&[&[0; 128], msg, &[0, 64, 0], dst, &n]), &[1], dst, &n])
}

fn to_group(mode: u8, x: &[u8]) -> Point {
    Point::from_uniform_bytes(&xmd(x, &dst(b"HashToGroup-", mode)))
}

fn to_scalar(mode: u8, x: &[u8]) -> Scalar {
    Scalar::from_bytes_mod_order_wide(&xmd(x, &dst(b"HashToScalar-", mode)))
}

fn parse(e: &E) -> Option<Point> {
    CompressedRistretto(*e).decompress().filter(|_| *e != [0; 32])
}

fn ser(p: &Point) -> E {
    p.compress().to_bytes()
}

fn weight(mode: u8, pk: &E, c: &E, d: &E) -> Scalar {
    let s = dst(b"Seed-", mode);
    let seed = sha(&[&[0, 32], pk, &[0, s.len() as u8], &s]);
    to_scalar(mode, &[&[0, 64][..], &seed, &[0, 0, 0, 32], c, &[0, 32], d, b"Composite"].concat())
}

fn challenge(mode: u8, pk: &E, p: [&Point; 4]) -> Scalar {
    let mut t = [&[0, 32][..], pk].concat();
    p.iter().for_each(|p| t.extend([&[0, 32][..], &ser(p)].concat()));
    t.extend(b"Challenge");
    to_scalar(mode, &t)
}

fn output(x: &[u8], p: &Point) -> [u8; 64] {
    sha(&[&(x.len() as u16).to_be_bytes(), x, &[0, 32], &ser(p), b"Finalize"])
}

pub fn public_key(sk: &Scalar) -> E {
    ser(&Point::mul_base(sk))
}

pub fn blind(mode: u8, x: &[u8], r: &Scalar) -> E {
    ser(&(to_group(mode, x) * r))
}

pub fn blind_evaluate(mode: u8, sk: &Scalar, pk: &E, blinded: &E, nonce: &Scalar) -> (E, [E; 2]) {
    let b = parse(blinded).unwrap();
    let e = ser(&(b * sk));
    if mode == 0 {
        return (e, [[0; 32]; 2]);
    }
    let m = b * weight(mode, pk, blinded, &e);
    let c = challenge(mode, pk, [&m, &(m * sk), &Point::mul_base(nonce), &(m * nonce)]);
    (e, [c.to_bytes(), (nonce - c * sk).to_bytes()])
}

pub fn finalize(mode: u8, x: &[u8], r: &Scalar, blinded: &E, e: &E, proof: &[E; 2], pk: &E) -> Option<[u8; 64]> {
    let d = parse(e)?;
    if mode == 1 {
        let c = Option::<Scalar>::from(Scalar::from_canonical_bytes(proof[0]))?;
        let s = Option::<Scalar>::from(Scalar::from_canonical_bytes(proof[1]))?;
        let w = weight(mode, pk, blinded, e);
        let (m, z) = (parse(blinded)? * w, d * w);
        let t2 = Point::vartime_double_scalar_mul_basepoint(&c, &parse(pk)?, &s);
        let t3 = Point::vartime_multiscalar_mul([s, c], [m, z]);
        if challenge(mode, pk, [&m, &z, &t2, &t3]) != c {
            return None;
        }
    }
    Some(output(x, &(d * r.invert())))
}

pub fn evaluate(mode: u8, sk: &Scalar, x: &[u8]) -> [u8; 64] {
    output(x, &(to_group(mode, x) * sk))
}

/// The start of the first output of RFC 9497 A.1.1.
pub fn self_test() {
    let sk = b"\x5e\xbc\xea\x5e\xe3\x70\x23\xcc\xb9\xfc\x2d\x20\x19\xf9\xd7\x73\x7b\xe8\x55\x91\xae\x86\x52\xff\xa9\xef\x0f\x4d\x37\x06\x3b\x0e";
    let out = evaluate(0, &Scalar::from_bytes_mod_order(*sk), &[0]);
    assert_eq!(out[..8], *b"\x52\x77\x59\xc3\xd9\x36\x6f\x27");
}
