//! The inner hash (aggregate-proof-system.md, section 2). A call writes at most 16 words over lanes 0 to 15,
//! zero over lane 16, keeps lanes 17 to 24 and applies Keccak-p with 12 rounds.
use crate::Error;
pub use crate::shake::Digest;
use crate::shake::keccak12;

/// Words of a message that one call takes.
pub const MSG: usize = 16;
const IV_LANE: usize = 23;
const MODE_LANE: usize = 24;
/// The domain of transcripts. No hash takes it.
const TRANSCRIPT: u64 = 0x2c;
/// The bounds of the fields of the initial state. A field at or above its bound is refused.
pub const TAG_BOUND: u64 = 1 << 16;
pub const DOM_BOUND: u64 = 1 << 24;
pub const LEN_BOUND: usize = 1 << 24;

/// The domains of a key table's tree.
pub mod dom {
    use crate::Error;
    pub const KEY_ROW: u64 = 10;
    pub const KEY_NODE: u64 = 11;
    /// The domain base + 2^8 ln + 2^14 hb + 2^18 code.
    pub fn registry(base: u64, ln: u64, hb: u64, code: u64) -> Result<u64, Error> {
        if ln >= 64 || hb >= 16 || code >= 64 {
            return Err(Error::Encoding);
        }
        Ok(base + (ln << 8) + (hb << 14) + (code << 18))
    }
}

/// The word of lane 23: tag + 2^16 dom + 2^40 len.
pub fn iv_word(tag: u64, dom: u64, len: usize) -> Result<u64, Error> {
    if tag >= TAG_BOUND || dom >= DOM_BOUND || len >= LEN_BOUND {
        return Err(Error::Encoding);
    }
    Ok(tag + (dom << 16) + ((len as u64) << 40))
}
/// The initial state with no salt.
pub fn iv(tag: u64, dom: u64, len: usize) -> Result<[u64; 25], Error> {
    if dom == 0 || dom == TRANSCRIPT {
        return Err(Error::Encoding);
    }
    let mut s = [0u64; 25];
    s[IV_LANE] = iv_word(tag, dom, len)?;
    Ok(s)
}
/// The words of lanes 17 to 22 and 24 of an initial state.
pub type Salt = [u64; 7];
/// The initial state under a salt.
pub fn iv_salted(tag: u64, dom: u64, len: usize, salt: &Salt) -> Result<[u64; 25], Error> {
    let mut s = iv(tag, dom, len)?;
    s[IV_LANE - 6..IV_LANE].copy_from_slice(&salt[..6]);
    s[MODE_LANE] = salt[6];
    Ok(s)
}
/// The lane that each call sets to zero.
pub const ZERO_LANE: usize = 16;
/// The level word of an outer statement.
pub const OUTER_TAG: u64 = TAG_BOUND - 1;
/// The input of a call on the state y.
pub fn call_input(y: &[u64; 25], msg: &[u64]) -> [u64; 25] {
    debug_assert!(msg.len() <= MSG);
    let mut s = *y;
    s[..msg.len()].copy_from_slice(msg);
    for l in msg.len()..MSG {
        s[l] = 0
    }
    s[ZERO_LANE] = 0;
    s
}
pub fn call(y: &[u64; 25], msg: &[u64]) -> [u64; 25] {
    let mut s = call_input(y, msg);
    keccak12(&mut s);
    s
}

/// Hash(m, dom, tag), fed in pieces. The length is fixed at the start, since the initial state holds it.
pub struct Hasher<const D: usize> {
    s: [u64; 25],
    blk: [u64; MSG],
    n: usize,
    left: usize,
    len: usize,
}
impl<const D: usize> Hasher<D> {
    pub fn new(len: usize, dom: u64, tag: u64) -> Result<Self, Error> {
        Ok(Self { s: iv(tag, dom, len)?, blk: [0; MSG], n: 0, left: len, len })
    }
    #[inline]
    fn feed(&mut self, m: &[u64]) -> Result<(), Error> {
        if m.len() > self.left {
            return Err(Error::Encoding);
        }
        self.left -= m.len();
        for &w in m {
            self.blk[self.n] = w;
            self.n += 1;
            if self.n == MSG {
                self.s = call(&self.s, &self.blk);
                self.n = 0
            }
        }
        Ok(())
    }
    /// The digest. It refuses a message shorter than announced.
    pub fn finish(&self) -> Result<Digest<D>, Error> {
        if self.left != 0 {
            return Err(Error::Encoding);
        }
        let s = if self.len == 0 || self.n > 0 { call(&self.s, &self.blk[..self.n]) } else { self.s };
        Ok(Digest::new(&s[..hw::<D>()]))
    }
}
pub use crate::shake::hw;
/// Hash(m, dom, tag) with no salt.
pub fn hash<const D: usize>(m: &[u64], dom: u64, tag: u64) -> Result<Digest<D>, Error> {
    hash_words::<D>(m, dom, tag)
}
pub fn hash_words<const D: usize>(m: &[u64], dom: u64, tag: u64) -> Result<Digest<D>, Error> {
    let mut h = Hasher::<D>::new(m.len(), dom, tag)?;
    h.feed(m)?;
    h.finish()
}

/// The thresholds of the eighths of a bit of grinding.
pub const EIGHTHS: [u64; 8] = [256, 234, 215, 197, 181, 165, 152, 139];
fn mask(bits: u32) -> u64 {
    if bits >= 64 { u64::MAX } else { (1u64 << bits) - 1 }
}
/// Whether a word passes the grinding value g + 64 e: its low g bits are zero, and the next byte is below
/// threshold e.
pub fn passes(w: u64, grind: u32) -> bool {
    let g = grind & 63;
    let e = (grind >> 6) as usize;
    w & mask(g) == 0 && (e == 0 || (e < 8 && (w >> g) & 255 < EIGHTHS[e]))
}

#[cfg(test)]
mod tests;
