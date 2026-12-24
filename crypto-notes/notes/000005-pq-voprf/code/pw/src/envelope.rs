//! The randomised password, and envelopes: nonce || encrypted secret || tag.

use crate::fail::{Error, check};
use crate::hashing::frame;
use crate::host::Host;
use crate::stretch::Stretch;
use crate::strings::{join, same};
use alloc::vec::Vec;
use sylvanite_core::params::DIGEST_BYTES;

pub const ENVELOPE: usize = 120;

/// The randomised password from the input `x` and the OPRF output `y`. Without it, nothing that is stored
/// can test a password.
pub fn rw<H: Host>(h: &mut H, c: Stretch, kref: &[u8], tag: &[u8], x: &[u8], y: &[u8]) -> Result<Vec<u8>, Error> {
    let salt = frame(b"salt").put(kref).put(tag).hash(32);
    let hard = h.hard(c, &salt, y)?;
    Ok(frame(b"rw").put(kref).put(tag).put(&c.bytes()).put(&salt).put(x).put(y).put(&hard).hash(DIGEST_BYTES))
}

fn mac(key: &[u8], head: &[u8], context: &[Vec<u8>]) -> Vec<u8> {
    frame(b"envelope tag").put(key).put(head).put_all(context).hash(DIGEST_BYTES)
}

/// For a secret of 32 bytes. No envelope opens under two keys unless SHAKE256 collides.
pub fn enclose<H: Host>(h: &mut H, key: &[u8], context: &[Vec<u8>], secret: &[u8]) -> Result<Vec<u8>, Error> {
    let nonce = h.rand(32)?;
    let head = join(&nonce, &frame(b"envelope pad").put(key).put(&nonce).mask(secret));
    Ok(join(&head, &mac(key, &head, context)))
}

pub fn disclose(key: &[u8], context: &[Vec<u8>], e: &[u8]) -> Result<Vec<u8>, Error> {
    check(Error::Denied, e.len() == ENVELOPE)?;
    check(Error::Denied, same(&mac(key, &e[..64], context), &e[64..]))?;
    Ok(frame(b"envelope pad").put(key).put(&e[..32]).mask(&e[32..64]))
}
