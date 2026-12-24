//! Messages, their digest and their tables (scheme 4 and 7; tools 8; variants 1).
use crate::inner_hash::{Seven, hash_counted};
use crate::{Checked, Refusal};
use shared::binary::{E, E4, eq_at, eq_table};
use shared::boolean::{message_row, message_words};
use shared::words_of;

/// The identifiers of the three hashes, but for their last byte.
const OID: [u8; 10] = [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02];

/// M' from a context and a body, in the pure form or under the identifier that ends in this byte. Another identifier
/// or length of digest is refused Unsupported.
pub fn formed(hash: Option<u8>, context: &[u8], body: &[u8]) -> Checked<Vec<u8>> {
    let length = u8::try_from(context.len()).or(Err(Refusal::TooLong))?;
    let identifier = hash.map_or(vec![], |last| [&OID[..], &[last]].concat());
    let message = [&[hash.is_some().into(), length], context, &identifier, body].concat();
    if has_form(&message) { Ok(message) } else { Err(Refusal::Unsupported) }
}

/// Whether a string has the pure or the pre-hashed form, at any length.
pub fn has_form(m: &[u8]) -> bool {
    let [form, length, rest @ ..] = m else { return false };
    let Some(body) = rest.get(usize::from(*length)..) else { return false };
    let hashed = body.len() == 75 && body[..10] == OID && [0x03, 0x0a, 0x0c].contains(&body[10]);
    *form == 0 || *form == 1 && hashed
}

/// Whether a string is a message: one of the two forms, in at most 207 bytes.
pub fn is_message(m: &[u8]) -> bool {
    m.len() <= 207 && has_form(m)
}

/// Pairs of an index and a message.
pub type PairList<'a> = &'a [(usize, &'a [u8])];

/// Whether a list is not empty, its indices rise strictly, and its strings are messages.
pub fn is_pair_list(list: PairList) -> bool {
    !list.is_empty() && list.is_sorted_by(|a, b| a.0 < b.0) && list.iter().all(|pair| is_message(pair.1))
}

/// md, on the code of the messages.
pub fn digest(salt: &Seven, messages: &[&[u8]]) -> Seven {
    let mut code = Vec::new();
    for run in messages.chunk_by(|a, b| a == b) {
        code.push(run.len() as u64 + ((run[0].len() as u64) << 16));
        code.extend(words_of(&[run[0], &[0; 7]].concat()));
    }
    hash_counted(salt, &code, 0x29, 1)
}

/// MM at (zo, zc) of the table whose 16 spare rows hold the first message.
pub fn mm(zo: &[E4], zc: &[E4], messages: &[&[u8]]) -> E4 {
    let (slots, mut next, mut total) = (eq_table(zo), 16, E::ZERO);
    for run in messages.chunk_by(|a, b| a == b) {
        let from = if next == 16 { 0 } else { next };
        next += run.len();
        total += slots[from..next].iter().copied().sum::<E4>() * message_row(zc, &message_words(run[0]));
    }
    total
}

/// Msg(A), for the messages of each inner proof.
pub fn msg(a: &[E4], [mu, mr]: [usize; 2], nu: usize, lists: &[Vec<&[u8]>]) -> E4 {
    let (col, row, sel, tab) = (&a[..mu], &a[mu..mu + mr], &a[mu + mr..mu + mr + 2], &a[mu + mr + 2..]);
    let zc = [&row[..4], sel, &row[4..18]].concat();
    let one = |(c, list): (usize, &Vec<&[u8]>)| eq_at(&col[..2], c) * mm(&col[2..nu + 2], &zc, list);
    eq_at(tab, 14) * eq_at(&col[nu + 2..], 0) * eq_at(&row[18..], 0) * lists.iter().enumerate().map(one).sum()
}
