//! Which scheme a key reference names, and the form in which a client keeps a validated key.

use sylvanite_core::params::{DIGEST_BYTES, HW};
use crate::fail::{Error, check, need};
use crate::host::Shape;
use crate::strings::{eq, field8, put8, take};
use alloc::vec::Vec;
use sylvanite_core::scheme::shape;

/// The code of the scheme. Only tagged schemes with one output may harden passwords.
pub fn code(kref: &[u8]) -> Option<u8> {
    if kref.len() == 0 {
        return None;
    }
    let Some(s) = shape(kref[0]) else { return None };
    if s.tagged && s.outputs == 1 && s.key_ref == kref.len() { Some(kref[0]) } else { None }
}

pub fn lengths(kref: &[u8]) -> Option<Shape> {
    let Some(c) = code(kref) else { return None };
    let Some(s) = shape(c) else { return None };
    Some(Shape { verifiable: s.verifiable, min_request: s.min_request, max_request: s.max_request, response: s.response })
}

/// The digest of the suite's constants.
fn parameters(kref: &[u8]) -> Result<Vec<u8>, Error> {
    let s = need(Error::UnknownKey, shape(need(Error::UnknownKey, code(kref))?))?;
    let mut out = Vec::new();
    let mut i = 0;
    while i < HW {
        out.extend_from_slice(&s.parameters[i].to_le_bytes());
        i += 1;
    }
    Ok(out)
}

pub fn stored(kref: &[u8], short: &[u8]) -> Result<Vec<u8>, Error> {
    let mut b = Vec::new();
    put8(&mut b, kref)?;
    b.extend_from_slice(&parameters(kref)?);
    b.extend_from_slice(short);
    Ok(b)
}

/// The reference and the short key. Refuses a key that was validated under other parameters.
pub fn unstore(b: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (kref, b) = field8(b)?;
    let (digest, short) = take(b, DIGEST_BYTES)?;
    check(Error::UnknownKey, eq(digest, &parameters(kref)?))?;
    Ok((kref, short))
}
