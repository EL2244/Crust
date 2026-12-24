//! Letters: what the coordinator and a holder send each other in one round, in parts.
use crate::Abort;

/// A call for a salt.
pub const SALT: u8 = 0;
/// The request for a batch.
pub const JOIN: u8 = 1;
/// A reply in the batch or in its run for u.
pub const STEP: u8 = 2;
/// The call for the sums on audited attempts.
pub const SUMS: u8 = 3;
/// The call for the points of single keys of audited attempts.
pub const KEYS: u8 = 4;
/// The commitments, which end the audit.
pub const TAKE: u8 = 5;
/// The batch in work is given up.
pub const ABANDON: u8 = 6;
/// An item or a batch is spent.
pub const SPEND: u8 = 7;
/// The start of a list.
pub const LIST: u8 = 8;
/// A reply in a list, and a number of positions.
pub const NEXT: u8 = 9;
/// An accept key is shown.
pub const SHOW: u8 = 10;
/// A list closes, and is held.
pub const CLOSE: u8 = 11;
/// A held list is erased.
pub const DISMISS: u8 = 12;
/// (Z1).
pub const LANES: u8 = 13;
/// (Z2).
pub const PLACES: u8 = 14;
/// (D1) and (D2).
pub const DISPUTE: u8 = 15;
/// The call for the signature on a sketch.
pub const SKETCH: u8 = 16;
/// The call for the points of the key and the mask of a pair.
pub const PAIR: u8 = 17;
/// A call for an account.
pub const ACCOUNT: u8 = 18;
/// A call for the values on accounts.
pub const ANSWER: u8 = 19;
/// A question in a dead batch.
pub const QUESTION: u8 = 20;
/// A call for the point of a key of a dead batch.
pub const KEY: u8 = 21;
/// A call for a signed value or point, for a certificate.
pub const SEAL: u8 = 22;
/// The most parts of a letter.
pub const MOST_PARTS: usize = 256;
/// The most parts of a letter that have an answer.
pub const MOST_ANSWERED: usize = 2;

/// Whether a part of this kind has an answer.
pub fn answered(kind: u8) -> bool {
    !matches!(kind, TAKE | ABANDON | SPEND | SHOW | CLOSE | DISMISS)
}

/// The place of a reader in some bytes. It must start inside them, and all calls must take the same bytes. It refuses
/// (Malformed) to pass their end.
pub struct Reader(pub usize);

impl Reader {
    /// The next bytes.
    pub fn take<'a>(&mut self, b: &'a [u8], len: usize) -> Result<&'a [u8], Abort> {
        let from = self.0;
        if from > b.len() || len > b.len() - from {
            return Err(Abort::Malformed);
        }
        self.0 = from + len;
        Ok(&b[from..from + len])
    }

    /// A number of up to four bytes.
    pub fn number(&mut self, b: &[u8], len: usize) -> Result<usize, Abort> {
        let (x, mut out) = (self.take(b, len)?, 0);
        for i in 0..len {
            out |= (x[i] as usize) << (8 * i);
        }
        Ok(out)
    }

    /// A digest.
    pub fn digest(&mut self, b: &[u8]) -> Result<[u8; 64], Abort> {
        let mut out = [0; 64];
        out.copy_from_slice(self.take(b, 64)?);
        Ok(out)
    }

    /// The bytes that are left.
    pub fn rest<'a>(&self, b: &'a [u8]) -> &'a [u8] {
        &b[self.0..]
    }

    /// Malformed unless all is read.
    pub fn end(&self, b: &[u8]) -> Result<(), Abort> {
        if self.0 == b.len() { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// The next part, after its length if more follow.
    fn part(&mut self, b: &[u8], more: bool) -> Result<Vec<u8>, Abort> {
        let len = if more { self.number(b, 3)? } else { b.len() - self.0 };
        Ok(self.take(b, len)?.to_vec())
    }
}

/// The coordinator's letter. Each part but the last has the top bit of its kind set and gives its length.
pub fn seal(parts: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        let more = i + 1 < parts.len();
        out.push(parts[i].0 | (more as u8) << 7);
        if more {
            out.extend_from_slice(&(parts[i].1.len() as u32).to_le_bytes()[..3]);
        }
        out.extend_from_slice(&parts[i].1);
    }
    out
}

/// The first byte of the next part, and its body.
fn next(letter: &[u8], r: &mut Reader) -> Result<(u8, Vec<u8>), Abort> {
    let kind = r.number(letter, 1)? as u8;
    Ok((kind, r.part(letter, kind >> 7 == 1)?))
}

/// Its parts.
pub fn open(letter: &[u8]) -> Result<Vec<(u8, Vec<u8>)>, Abort> {
    let (mut r, mut out, mut more, mut asked, mut good) = (Reader(0), Vec::new(), true, 0, true);
    while more {
        match next(letter, &mut r) {
            Ok((kind, body)) => {
                out.push((kind & 127, body));
                asked += answered(kind & 127) as usize;
                good = out.len() <= MOST_PARTS && asked <= MOST_ANSWERED;
                more = good && kind >> 7 == 1;
            }
            Err(_) => (good, more) = (false, false),
        }
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// Byte strings, each but the last after its length.
pub fn join(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        if i + 1 < parts.len() {
            out.extend_from_slice(&(parts[i].len() as u32).to_le_bytes()[..3]);
        }
        out.extend_from_slice(&parts[i]);
    }
    out
}

/// These strings, whose count is known.
pub fn split(bytes: &[u8], count: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let (mut r, mut out, mut good) = (Reader(0), Vec::with_capacity(count), true);
    for i in 0..count {
        if good {
            match r.part(bytes, i + 1 < count) {
                Ok(part) => out.push(part),
                Err(_) => good = false,
            }
        }
    }
    if good && r.0 == bytes.len() { Ok(out) } else { Err(Abort::Malformed) }
}
