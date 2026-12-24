//! RFC 9497 on RustCrypto, as a reference for timings only.

use alloc::vec::Vec;
use core::marker::PhantomData;
use elliptic_curve::{
    array::Array,
    consts::U72,
    ff::{Field, PrimeField},
    group::{Group, GroupEncoding},
    ops::Reduce,
    point::AffineCoordinates,
};
use hash2curve::{ExpandMsgXmd, hash_from_bytes, hash_to_scalar};
use sha2::{Digest, Sha384};
use subtle::{ConstantTimeEq, CtOption};
use sylvanite_ct::{public_bool, public_slice};
use zeroize::{Zeroize, Zeroizing};

/// Named after the RFC's errors (section references below are to RFC 9497).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    /// Bad element, scalar or proof encoding (a missing proof too), or the identity element.
    Deserialize,
    /// Input or info too long, empty or mismatched batch, or input maps to the identity.
    InvalidInput,
    /// The tweaked private key (POPRF) is zero.
    Inverse,
    /// The proof does not verify, or there is one in OPRF mode.
    Verify,
}

/// Protocol variant (RFC 9497 section 3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Oprf = 0,
    Voprf = 1,
    Poprf = 2,
}

mod sealed {
    pub trait Sealed {}
}

/// An RFC 9497 ciphersuite.
pub trait Curve: sealed::Sealed {
    const ID: &'static [u8];
    /// Bytes in an element.
    const NE: usize;
    /// Bytes in a scalar.
    const NS: usize;
    /// Bytes in an output.
    const NH: usize;
    /// Random bytes reduced to one scalar (section 4.7.2).
    const NWIDE: usize;
    type Scalar: PrimeField + Zeroize;
    type Point: Group<Scalar = Self::Scalar> + GroupEncoding + Zeroize;
    fn hash_to_group(msg: &[&[u8]], dst: &[&[u8]]) -> Self::Point;
    fn hash_to_scalar(msg: &[&[u8]], dst: &[&[u8]]) -> Self::Scalar;
    fn hash(msg: &[&[u8]]) -> Vec<u8>;
    fn reduce_wide(bytes: &[u8]) -> Option<Self::Scalar>;
    /// The encoding of a point other than the identity, with no branch or table on its sign.
    fn encode_secret(p: &Self::Point) -> Vec<u8>;
}

macro_rules! curve {
    ($name:ident, $doc:literal, $krate:ident, $c:ident, $h:ty, $l:ty, $id:literal, $ne:literal, $ns:literal, $nh:literal, $nw:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug)]
        pub struct $name;
        impl sealed::Sealed for $name {}
        impl Curve for $name {
            const ID: &'static [u8] = $id;
            const NE: usize = $ne;
            const NS: usize = $ns;
            const NH: usize = $nh;
            const NWIDE: usize = $nw;
            type Scalar = $krate::Scalar;
            type Point = $krate::ProjectivePoint;
            fn hash_to_group(msg: &[&[u8]], dst: &[&[u8]]) -> Self::Point {
                hash_from_bytes::<$krate::$c, ExpandMsgXmd<$h>>(msg, dst)
                    .expect("non-empty tag and fixed output length")
            }
            fn hash_to_scalar(msg: &[&[u8]], dst: &[&[u8]]) -> Self::Scalar {
                hash_to_scalar::<$krate::$c, ExpandMsgXmd<$h>, $l>(msg, dst)
                    .expect("non-empty tag and fixed output length")
            }
            fn hash(msg: &[&[u8]]) -> Vec<u8> {
                let mut h = <$h>::new();
                for m in msg {
                    h.update(m);
                }
                h.finalize().to_vec()
            }
            fn reduce_wide(bytes: &[u8]) -> Option<Self::Scalar> {
                let mut a = Array::<u8, $l>::try_from(bytes).ok()?;
                let s = <Self::Scalar as Reduce<Array<u8, $l>>>::reduce(&a);
                a.as_mut_slice().zeroize();
                Some(s)
            }
            fn encode_secret(p: &Self::Point) -> Vec<u8> {
                let mut a = p.to_affine();
                let out = [&[2 | a.y_is_odd().unwrap_u8()][..], &a.x()].concat();
                a.zeroize();
                out
            }
        }
    };
}
curve!(P384, "P384-SHA384.", p384, NistP384, Sha384, U72, b"P384-SHA384", 49, 48, 48, 72);

/// A non-zero secret scalar (private key, blind or proof nonce), wiped on drop.
pub(crate) struct Secret<C: Curve>(C::Scalar);

impl<C: Curve> Drop for Secret<C> {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl<C: Curve> Secret<C> {
    fn new(s: C::Scalar) -> Result<Self, Error> {
        // The verdict is returned to the caller.
        if public_bool(s.is_zero().into()) {
            return Err(Error::Deserialize);
        }
        Ok(Self(s))
    }
    /// From `C::NWIDE` uniform random bytes.
    pub fn from_random(bytes: &[u8]) -> Result<Self, Error> {
        Self::new(C::reduce_wide(bytes).ok_or(Error::Deserialize)?)
    }
    /// From the canonical `C::NS`-byte encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        Self::new(parse_scalar::<C>(bytes)?)
    }
    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        let mut r = self.0.to_repr();
        let v = Zeroizing::new(r.as_ref().to_vec());
        r.as_mut().zeroize();
        v
    }
    /// The public key for this private key.
    pub fn public_key(&self) -> Vec<u8> {
        ser::<C>(&(C::Point::generator() * self.0))
    }
}

/// Makes public only whether the scalar exists, which is returned to the caller.
fn verdict<C: Curve>(s: CtOption<C::Scalar>) -> Option<C::Scalar> {
    public_bool(s.is_some().into()).then(|| s.unwrap_or(C::Scalar::ZERO))
}

fn parse_scalar<C: Curve>(bytes: &[u8]) -> Result<C::Scalar, Error> {
    if bytes.len() != C::NS {
        return Err(Error::Deserialize);
    }
    let mut r = <C::Scalar as PrimeField>::Repr::default();
    r.as_mut().copy_from_slice(bytes);
    let s = verdict::<C>(C::Scalar::from_repr(r));
    r.as_mut().zeroize();
    s.ok_or(Error::Deserialize)
}

/// Accepts only a compressed point on the curve other than the identity.
fn parse_point<C: Curve>(bytes: &[u8]) -> Result<C::Point, Error> {
    if bytes.len() != C::NE || (bytes[0] != 2 && bytes[0] != 3) {
        return Err(Error::Deserialize);
    }
    let mut r = <C::Point as GroupEncoding>::Repr::default();
    r.as_mut().copy_from_slice(bytes);
    let p: C::Point = Option::from(C::Point::from_bytes(&r)).ok_or(Error::Deserialize)?;
    if bool::from(p.is_identity()) {
        return Err(Error::Deserialize);
    }
    Ok(p)
}

fn parse_points<C: Curve>(list: &[&[u8]]) -> Result<Vec<C::Point>, Error> {
    if list.is_empty() || list.len() > 0xffff {
        return Err(Error::InvalidInput);
    }
    list.iter().map(|b| parse_point::<C>(b)).collect()
}

/// The encoding of a point that is sent, or that the peer can compute.
fn ser<C: Curve>(p: &C::Point) -> Vec<u8> {
    if public_bool(p.is_identity().into()) {
        return alloc::vec![0; C::NE];
    }
    let out = C::encode_secret(p);
    public_slice(&out);
    out
}

/// Two-byte length prefix; section 5.1 requires lengths below 2^16 - 1.
fn len2(b: &[u8]) -> Result<[u8; 2], Error> {
    if b.len() >= 0xffff {
        return Err(Error::InvalidInput);
    }
    Ok((b.len() as u16).to_be_bytes())
}

/// Checks that `bytes` is a valid element encoding (for example a public key).
pub(crate) fn validate_element<C: Curve>(bytes: &[u8]) -> Result<(), Error> {
    parse_point::<C>(bytes).map(|_| ())
}

/// One ciphersuite in one mode. `info` must be empty outside POPRF mode.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Context<C: Curve> {
    mode: Mode,
    curve: PhantomData<C>,
}

impl<C: Curve> Context<C> {
    pub const fn new(mode: Mode) -> Self {
        Self { mode, curve: PhantomData }
    }

    pub const fn mode(&self) -> Mode {
        self.mode
    }

    /// Bytes in a proof: 0 in OPRF mode.
    pub const fn proof_len(&self) -> usize {
        match self.mode {
            Mode::Oprf => 0,
            _ => 2 * C::NS,
        }
    }

    fn to_scalar(&self, label: &[u8], msg: &[&[u8]]) -> C::Scalar {
        C::hash_to_scalar(msg, &[label, b"OPRFV1-", &[self.mode as u8], b"-", C::ID])
    }

    fn to_group(&self, input: &[u8]) -> Result<C::Point, Error> {
        len2(input)?;
        let dst: [&[u8]; 5] = [b"HashToGroup-", b"OPRFV1-", &[self.mode as u8], b"-", C::ID];
        let p = C::hash_to_group(&[input], &dst);
        // The verdict is returned to the caller.
        if public_bool(p.is_identity().into()) {
            return Err(Error::InvalidInput);
        }
        Ok(p)
    }

    /// The tweak m of POPRF mode; None in the other modes.
    fn tweak(&self, info: &[u8]) -> Result<Option<C::Scalar>, Error> {
        if self.mode != Mode::Poprf {
            return if info.is_empty() { Ok(None) } else { Err(Error::InvalidInput) };
        }
        Ok(Some(self.to_scalar(b"HashToScalar-", &[b"Info", &len2(info)?, info])))
    }

    /// The key the proof is checked against: pk, or pk + m*G in POPRF mode.
    fn proof_key(&self, pk: &[u8], info: &[u8]) -> Result<C::Point, Error> {
        let pk = parse_point::<C>(pk)?;
        let Some(m) = self.tweak(info)? else { return Ok(pk) };
        let t = C::Point::generator() * m + pk;
        if bool::from(t.is_identity()) {
            return Err(Error::InvalidInput);
        }
        Ok(t)
    }

    /// Returns (proof scalar k, multiplier): (sk, sk), or (t, 1/t) with t = sk + m.
    fn server_scalars(&self, sk: &Secret<C>, info: &[u8]) -> Result<(Secret<C>, Secret<C>), Error> {
        let Some(m) = self.tweak(info)? else { return Ok((Secret(sk.0), Secret(sk.0))) };
        let t = Secret::<C>(sk.0 + m);
        let inv = verdict::<C>(t.0.invert()).ok_or(Error::Inverse)?;
        Ok((t, Secret(inv)))
    }

    fn output(&self, input: &[u8], info: &[u8], n: &C::Point) -> Result<Zeroizing<Vec<u8>>, Error> {
        let e = Zeroizing::new(C::encode_secret(n));
        let (li, le) = (len2(input)?, len2(&e)?);
        Ok(Zeroizing::new(if self.mode == Mode::Poprf {
            C::hash(&[&li, input, &len2(info)?, info, &le, &e, b"Finalize"])
        } else {
            C::hash(&[&li, input, &le, &e, b"Finalize"])
        }))
    }

    /// Weights d_i of ComputeComposites (section 2.2).
    fn weights(&self, b: &C::Point, c: &[C::Point], d: &[C::Point]) -> Vec<C::Scalar> {
        let ne = (C::NE as u16).to_be_bytes();
        let dst_len = ((5 + 7 + 2 + C::ID.len()) as u16).to_be_bytes();
        let bm = ser::<C>(b);
        let seed = C::hash(&[&ne, &bm, &dst_len, b"Seed-", b"OPRFV1-", &[self.mode as u8], b"-", C::ID]);
        let nh = (C::NH as u16).to_be_bytes();
        let one = |(i, (ci, di)): (usize, (&C::Point, &C::Point))| {
            let (i, ci, di) = ((i as u16).to_be_bytes(), ser::<C>(ci), ser::<C>(di));
            self.to_scalar(b"HashToScalar-", &[&nh, &seed, &i, &ne, &ci, &ne, &di, b"Composite"])
        };
        c.iter().zip(d).enumerate().map(one).collect()
    }

    fn challenge(&self, pts: [&C::Point; 5]) -> C::Scalar {
        let mut t = Vec::with_capacity(5 * (2 + C::NE));
        for p in pts {
            t.extend_from_slice(&(C::NE as u16).to_be_bytes());
            t.extend(ser::<C>(p));
        }
        self.to_scalar(b"HashToScalar-", &[&t, b"Challenge"])
    }

    fn combine(w: &[C::Scalar], p: &[C::Point]) -> C::Point {
        w.iter().zip(p).fold(C::Point::identity(), |a, (w, p)| a + *p * *w)
    }

    /// Proves d_i = k*c_i and b = k*G.
    fn prove(&self, k: &Secret<C>, c: &[C::Point], d: &[C::Point], r: &Secret<C>) -> Vec<u8> {
        let g = C::Point::generator();
        let b = g * k.0;
        let m = Self::combine(&self.weights(&b, c, d), c);
        let z = m * k.0;
        let ch = self.challenge([&b, &m, &z, &(g * r.0), &(m * r.0)]);
        let s = r.0 - ch * k.0;
        [ch.to_repr().as_ref(), s.to_repr().as_ref()].concat()
    }

    fn verify(&self, b: &C::Point, c: &[C::Point], d: &[C::Point], proof: &[u8]) -> Result<(), Error> {
        if proof.len() != 2 * C::NS {
            return Err(Error::Deserialize);
        }
        let ch = parse_scalar::<C>(&proof[..C::NS])?;
        let s = parse_scalar::<C>(&proof[C::NS..])?;
        let w = self.weights(b, c, d);
        let (m, z) = (Self::combine(&w, c), Self::combine(&w, d));
        let t2 = C::Point::generator() * s + *b * ch;
        let t3 = m * s + z * ch;
        if bool::from(self.challenge([b, &m, &z, &t2, &t3]).ct_eq(&ch)) {
            Ok(())
        } else {
            Err(Error::Verify)
        }
    }

    /// Blind. In POPRF mode `pk` is required, to reject a tweaked key that is the identity;
    /// the other modes ignore it.
    pub fn blind(&self, input: &[u8], info: &[u8], pk: &[u8], blind: &Secret<C>) -> Result<Vec<u8>, Error> {
        if self.mode == Mode::Poprf {
            self.proof_key(pk, info)?;
        } else {
            self.tweak(info)?;
        }
        let mut p = self.to_group(input)?;
        let out = ser::<C>(&(p * blind.0));
        p.zeroize();
        Ok(out)
    }

    /// BlindEvaluate on a batch: the evaluated elements and one proof (empty in
    /// OPRF mode). `nonce` must be fresh for every call; OPRF mode ignores it.
    pub fn blind_evaluate(
        &self,
        sk: &Secret<C>,
        blinded: &[&[u8]],
        info: &[u8],
        nonce: &Secret<C>,
    ) -> Result<(Vec<Vec<u8>>, Vec<u8>), Error> {
        let b = parse_points::<C>(blinded)?;
        let (k, mul) = self.server_scalars(sk, info)?;
        // Erased: projective coordinates leak information about the scalar.
        let e = Zeroizing::new(b.iter().map(|p| *p * mul.0).collect::<Vec<_>>());
        let proof = match self.mode {
            Mode::Oprf => Vec::new(),
            Mode::Voprf => self.prove(&k, &b, &e, nonce),
            Mode::Poprf => self.prove(&k, &e, &b, nonce),
        };
        Ok((e.iter().map(ser::<C>).collect(), proof))
    }

    /// Finalize on a batch. OPRF mode ignores `pk` and `blinded` and requires an empty proof.
    #[allow(clippy::too_many_arguments)]
    pub fn finalize(
        &self,
        inputs: &[&[u8]],
        info: &[u8],
        blinds: &[&Secret<C>],
        blinded: &[&[u8]],
        evaluated: &[&[u8]],
        proof: &[u8],
        pk: &[u8],
    ) -> Result<Vec<Zeroizing<Vec<u8>>>, Error> {
        let e = parse_points::<C>(evaluated)?;
        if inputs.len() != e.len() || blinds.len() != e.len() {
            return Err(Error::InvalidInput);
        }
        if self.mode == Mode::Oprf {
            self.tweak(info)?;
            if !proof.is_empty() {
                return Err(Error::Verify);
            }
        } else {
            let b = parse_points::<C>(blinded)?;
            if b.len() != e.len() {
                return Err(Error::InvalidInput);
            }
            let key = self.proof_key(pk, info)?;
            match self.mode {
                Mode::Poprf => self.verify(&key, &e, &b, proof)?,
                _ => self.verify(&key, &b, &e, proof)?,
            }
        }
        let mut out = Vec::with_capacity(e.len());
        for i in 0..e.len() {
            let inv = Secret::<C>(verdict::<C>(blinds[i].0.invert()).ok_or(Error::Inverse)?);
            let mut n = e[i] * inv.0;
            let o = self.output(inputs[i], info, &n);
            n.zeroize();
            out.push(o?);
        }
        Ok(out)
    }

    /// Evaluate: the output computed directly from the private key.
    pub fn evaluate(&self, sk: &Secret<C>, input: &[u8], info: &[u8]) -> Result<Zeroizing<Vec<u8>>, Error> {
        let p = self.to_group(input)?;
        let (_, mul) = self.server_scalars(sk, info)?;
        let mut n = p * mul.0;
        let o = self.output(input, info, &n);
        n.zeroize();
        o
    }
}
