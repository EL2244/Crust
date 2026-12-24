//! The public part of a session: its terms, its keys and one entry for each view.
use crate::setting::Setting;
use crate::{Abort, Digest, PK_LEN, label};
use mldsa::{PublicKey, Set};
use nilas::vector::{K, VecK, get_vector, put_polys};

/// The bytes of an entry: the number of the nonce, the shift and the high bits of the commitment.
pub const ENTRY_LEN: usize = 4 + 2 + 768;
/// The number that marks a view with no nonce.
pub const NONE: u32 = u32::MAX;
/// The number of shifts.
pub const SHIFTS: u16 = 8192;

/// The number in len bytes from place at, high end first.
pub fn number(bytes: &[u8], at: usize, len: usize) -> u64 {
    let mut x: u64 = 0;
    for i in 0..len {
        x = (x << 8) | bytes[at + i] as u64;
    }
    x
}

/// The views of a session and their keys. Key k serves the span views from first + k span on.
#[derive(Clone)]
pub struct Terms {
    /// What the application binds to the keys, such as the chain and the epoch. Each message repeats it.
    pub note: Vec<u8>,
    /// The first view.
    pub first: u64,
    /// The number of views.
    pub views: usize,
    /// The views of one key.
    pub span: usize,
    /// The encoded keys, one after the other.
    pub keys: Vec<u8>,
}

impl Terms {
    /// The length of the note (255 at most, which makers of terms test), the note, three numbers in eight, four and two bytes, and the keys.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(self.note.len() as u8);
        out.extend_from_slice(&self.note);
        out.extend_from_slice(&self.first.to_be_bytes());
        out.extend_from_slice(&(self.views as u32).to_be_bytes());
        out.extend_from_slice(&(self.span as u16).to_be_bytes());
        out.extend_from_slice(&self.keys);
        out
    }

    /// The number of keys that these views need, if the numbers fit: up to 16 keys, and no view past the last.
    pub fn count(setting: &Setting, first: u64, views: usize, span: usize) -> Result<usize, Abort> {
        if views == 0
            || span == 0
            || span > setting.span
            || views > 16 * span
            || first > u64::MAX - views as u64
        {
            return Err(Abort::Malformed);
        }
        Ok((views + span - 1) / span)
    }

    /// Reads terms from place at, and gives the place after them.
    pub fn decode(setting: &Setting, bytes: &[u8], at: usize) -> Result<(Terms, usize), Abort> {
        if bytes.len() <= at || bytes[at] == 0 || bytes.len() - at < 15 + bytes[at] as usize {
            return Err(Abort::Malformed);
        }
        let from = at + 1 + bytes[at] as usize;
        let first = number(bytes, from, 8);
        let views = number(bytes, from + 8, 4) as usize;
        let span = number(bytes, from + 12, 2) as usize;
        let end = from + 14 + PK_LEN * Terms::count(setting, first, views, span)?;
        if end > bytes.len() {
            return Err(Abort::Malformed);
        }
        let note = bytes[at + 1..from].to_vec();
        Ok((Terms { note, first, views, span, keys: bytes[from + 14..end].to_vec() }, end))
    }

    /// The place of a view among the views of the session.
    pub fn place(&self, view: u64) -> Result<usize, Abort> {
        if view < self.first || view - self.first >= self.views as u64 {
            return Err(Abort::View);
        }
        Ok((view - self.first) as usize)
    }

    /// The view of a message, which begins with the view in eight bytes, the length of the note and the note.
    pub fn view_of(&self, message: &[u8]) -> Result<u64, Abort> {
        let end = 9 + self.note.len();
        if message.len() < end || message[8] as usize != self.note.len() || message[9..end] != self.note[..] {
            return Err(Abort::Message);
        }
        Ok(number(message, 0, 8))
    }

    /// The expanded keys.
    pub fn expand(&self) -> Result<Vec<PublicKey>, Abort> {
        let mut out = Vec::new();
        let mut good = true;
        for k in 0..self.keys.len() / PK_LEN {
            match PublicKey::expand(Set::MlDsa65, &self.keys[PK_LEN * k..PK_LEN * (k + 1)]) {
                Some(key) => out.push(key),
                None => good = false,
            }
        }
        if good { Ok(out) } else { Err(Abort::Malformed) }
    }
}

/// What the table fixes for one view.
pub struct Entry {
    /// The number of the nonce.
    pub nonce: u32,
    /// The exponent a of the shift in the low nine bits, and b above them.
    pub shift: u16,
    /// The high bits of the shifted commitment.
    pub w1: VecK,
}

impl Entry {
    /// Appends the entry.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.nonce.to_be_bytes());
        out.extend_from_slice(&self.shift.to_be_bytes());
        put_polys(out, &self.w1, K, 4);
    }

    /// Appends the entry of a view with no nonce.
    pub fn put_none(out: &mut Vec<u8>) {
        out.extend_from_slice(&NONE.to_be_bytes());
        out.extend_from_slice(&[0; ENTRY_LEN - 4]);
    }
}

/// A table: the digest of the plan, the terms, the T parties of the base and the entries.
pub struct Table {
    /// The parameters.
    pub setting: Setting,
    /// The digest of the bytes.
    pub tab: Digest,
    /// The terms.
    pub terms: Terms,
    /// The parties at whose points columns are stored.
    pub base: Vec<u32>,
    /// The expanded keys.
    pub keys: Vec<PublicKey>,
    /// For X = 0 to N, the weights that carry a column from the base to X. They are empty for a party of the base.
    pub(crate) extend: Vec<Vec<u32>>,
    bytes: Vec<u8>,
    entries: usize,
}

/// The base, if it holds rising numbers of parties.
fn read_base(setting: &Setting, bytes: &[u8]) -> Result<Vec<u32>, Abort> {
    let mut base = Vec::new();
    let mut last = 0;
    let mut good = true;
    for j in 0..bytes.len() {
        if bytes[j] <= last || bytes[j] as usize > setting.n {
            good = false;
        }
        last = bytes[j];
        base.push(last as u32);
    }
    if good { Ok(base) } else { Err(Abort::Malformed) }
}

/// Whether the numbers rise, each lies in the block of its key, and each shift is in range.
fn entries_fit(terms: &Terms, bytes: &[u8]) -> bool {
    let mut least = 0;
    let mut good = true;
    for v in 0..terms.views {
        let nonce = number(bytes, ENTRY_LEN * v, 4);
        if nonce != NONE as u64 {
            if nonce < least
                || nonce as usize / terms.span != v / terms.span
                || number(bytes, ENTRY_LEN * v + 4, 2) >= SHIFTS as u64
            {
                good = false;
            }
            least = nonce + 1;
        }
    }
    good
}

/// For X = 0 to N, the weights from the base to X, and none for a party of the base.
pub fn extension(setting: &Setting, base: &[u32]) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    let mut next = 0;
    for x in 0..setting.n + 1 {
        if next < base.len() && base[next] == x as u32 {
            out.push(Vec::new());
            next += 1;
        } else {
            out.push(setting.weights(base, x as u32));
        }
    }
    out
}

impl Table {
    /// Joins the parts of a table.
    pub fn encode(plan: &Digest, terms: &Terms, base: &[u8], entries: &[u8]) -> Vec<u8> {
        let mut out = plan.to_vec();
        out.extend_from_slice(&terms.encode());
        out.extend_from_slice(base);
        out.extend_from_slice(entries);
        out
    }

    /// Reads a table and tests its form and the numbers of its nonces.
    pub fn decode(setting: &Setting, bytes: &[u8]) -> Result<Table, Abort> {
        let (terms, at) = Terms::decode(setting, bytes, 64)?;
        let entries = at + setting.t;
        if bytes.len() != entries + ENTRY_LEN * terms.views {
            return Err(Abort::Malformed);
        }
        let base = read_base(setting, &bytes[at..entries])?;
        if !entries_fit(&terms, &bytes[entries..]) {
            return Err(Abort::Nonces);
        }
        let keys = terms.expand()?;
        let extend = extension(setting, &base);
        let tab = label::table(setting.n, bytes);
        Ok(Table { setting: setting.clone(), tab, terms, base, keys, extend, bytes: bytes.to_vec(), entries })
    }

    /// The encoded table.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The number of the nonce at this place among the views, or [NONE].
    pub fn nonce(&self, place: usize) -> u32 {
        number(&self.bytes, self.entries + ENTRY_LEN * place, 4) as u32
    }

    /// The place of a view that has a nonce.
    pub fn place(&self, view: u64) -> Result<usize, Abort> {
        let place = self.terms.place(view)?;
        if self.nonce(place) == NONE { Err(Abort::View) } else { Ok(place) }
    }

    /// The entry at a place that [Table::place] gave.
    pub(crate) fn entry(&self, place: usize) -> Entry {
        let at = self.entries + ENTRY_LEN * place;
        let shift = number(&self.bytes, at + 4, 2) as u16;
        Entry { nonce: self.nonce(place), shift, w1: get_vector(&self.bytes, at + 6, 4) }
    }
}
