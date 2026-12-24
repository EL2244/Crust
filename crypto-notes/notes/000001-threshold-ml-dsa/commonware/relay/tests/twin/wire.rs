//! The bytes of the relay's four messages, and the subject at the front of votes and certificates.

use bytes::{BufMut, Bytes, BytesMut};

/// First bytes of the relay's messages. Simplex's certificates begin with 0, 1 or 2.
const ANNOUNCE: u8 = 0x80;
const ASK: u8 = 0x81;
const FILL: u8 = 0x82;
const REFUSE: u8 = 0x83;

/// Length of the salt in an ask.
pub const SALT: usize = 16;
/// Length of one fingerprint in an ask.
pub const PRINT: usize = 8;

/// What a vote or a certificate says about a view, in Simplex's numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Notarize = 0,
    Nullify = 1,
    Finalize = 2,
}

/// A view and a kind. An engine keeps one certificate for each slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Slot {
    pub view: u64,
    pub kind: Kind,
}

impl Slot {
    /// Whether a holder of this slot's certificate has no further use for that of `other`.
    pub fn covers(&self, other: &Slot) -> bool {
        self == other || (self.kind == Kind::Finalize && self.view >= other.view)
    }
}

/// The statement that votes sign: the same bytes open a vote and its certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Subject {
    pub epoch: u64,
    pub slot: Slot,
    /// How many bytes the subject takes.
    pub len: usize,
}

/// Reads a variable-length integer at `at`, and returns it with the position after it.
pub fn read_varint(bytes: &[u8], at: usize) -> Option<(u64, usize)> {
    let mut value = 0u64;
    for i in 0..10 {
        let byte = *bytes.get(at + i)?;
        let low = u64::from(byte & 0x7f);
        if i == 9 && low > 1 {
            return None;
        }
        value |= low << (7 * i);
        if byte & 0x80 == 0 {
            let minimal = i == 0 || byte != 0;
            return minimal.then_some((value, at + i + 1));
        }
    }
    None
}

pub fn write_varint(out: &mut impl BufMut, mut value: u64) {
    while value >= 0x80 {
        out.put_u8(value as u8 | 0x80);
        value >>= 7;
    }
    out.put_u8(value as u8);
}

/// Reads the subject at the front of a vote or certificate whose block digests have `payload` bytes.
pub fn read_subject(bytes: &[u8], payload: usize) -> Option<Subject> {
    let kind = match *bytes.first()? {
        0 => Kind::Notarize,
        1 => Kind::Nullify,
        2 => Kind::Finalize,
        _ => return None,
    };
    let (epoch, at) = read_varint(bytes, 1)?;
    let (view, mut len) = read_varint(bytes, at)?;
    if kind != Kind::Nullify {
        len = read_varint(bytes, len)?.1 + payload;
    }
    (len <= bytes.len()).then_some(Subject { epoch, slot: Slot { view, kind }, len })
}

/// Writes one bit for each position, lowest bit first.
pub fn write_bits(out: &mut impl BufMut, bits: &[bool]) {
    for chunk in bits.chunks(8) {
        let mut byte = 0u8;
        for (i, bit) in chunk.iter().enumerate() {
            byte |= u8::from(*bit) << i;
        }
        out.put_u8(byte);
    }
}

/// Reads `len` bits from the front of `bytes`. Unused bits must be zero.
pub fn read_bits(bytes: &[u8], len: usize) -> Option<Vec<bool>> {
    let bytes = bytes.get(..len.div_ceil(8))?;
    let bits: Vec<bool> = (0..bytes.len() * 8).map(|i| bytes[i / 8] >> (i % 8) & 1 == 1).collect();
    bits[len..].iter().all(|bit| !bit).then(|| bits[..len].to_vec())
}

/// A message of the relay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// "I hold a certificate on `subject`. This is all of it but the signatures."
    Announce { subject: Bytes, frame: Bytes, digest: Bytes },
    /// "Send me the signatures that I lack." `held` is a bitmap over the list's positions, then one
    /// fingerprint for each position that is set.
    Ask { digest: Bytes, salt: Bytes, held: Bytes },
    /// The answer. `parts` is a bitmap over the list's positions, then the signatures that are set.
    Fill { digest: Bytes, parts: Bytes },
    /// "Ask someone else."
    Refuse { digest: Bytes },
}

/// Whether the first byte marks a message of the relay, well formed or not.
pub fn is_relay(bytes: &[u8]) -> bool {
    matches!(bytes.first(), Some(&(ANNOUNCE..=REFUSE)))
}

impl Message {
    pub fn encode(&self) -> Bytes {
        let mut out = BytesMut::new();
        match self {
            Self::Announce { subject, frame, digest } => {
                out.put_u8(ANNOUNCE);
                out.put_slice(digest);
                out.put_slice(subject);
                out.put_slice(frame);
            }
            Self::Ask { digest, salt, held } => {
                out.put_u8(ASK);
                out.put_slice(digest);
                out.put_slice(salt);
                out.put_slice(held);
            }
            Self::Fill { digest, parts } => {
                out.put_u8(FILL);
                out.put_slice(digest);
                out.put_slice(parts);
            }
            Self::Refuse { digest } => {
                out.put_u8(REFUSE);
                out.put_slice(digest);
            }
        }
        out.freeze()
    }

    /// Reads a message whose digests have `digest` bytes and whose block digests have `payload` bytes.
    pub fn decode(bytes: &Bytes, digest: usize, payload: usize) -> Option<Self> {
        if bytes.len() < 1 + digest {
            return None;
        }
        let rest = bytes.slice(1 + digest..);
        let digest = bytes.slice(1..1 + digest);
        match bytes[0] {
            ANNOUNCE => {
                let len = read_subject(&rest, payload)?.len;
                Some(Self::Announce { subject: rest.slice(..len), frame: rest.slice(len..), digest })
            }
            ASK if rest.len() >= SALT => {
                Some(Self::Ask { digest, salt: rest.slice(..SALT), held: rest.slice(SALT..) })
            }
            FILL => Some(Self::Fill { digest, parts: rest }),
            REFUSE if rest.is_empty() => Some(Self::Refuse { digest }),
            _ => None,
        }
    }
}
