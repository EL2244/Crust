//! What the provers read of the verifier. No application needs it.

use crate::api::*;
use crate::field::E;
use crate::messages;
use crate::messages::MessageList;
use crate::register::PK_BYTES;
use crate::register::signature::SIG_BYTES;

pub use crate::pins::SystemPin;

/// The header's form.
pub fn version(c: &Header) -> Version {
    c.version()
}
/// The count of keys.
pub fn indices(c: &Header) -> u32 {
    c.n()
}
/// A shard has 2^ln slots.
pub fn ln(c: &Header) -> u8 {
    c.ln()
}
/// The class has 2^(lc - ln) shards.
pub fn lc(c: &Header) -> u8 {
    c.lc()
}
/// The keys of a full shard.
pub fn keys_a_shard(c: &Header) -> u32 {
    c.keys_a_shard()
}
/// The shards that hold keys.
pub fn used_shards(c: &Header) -> u32 {
    c.used_shards()
}
/// The top of the tree of shards.
pub fn root(c: &Header) -> &[u64] {
    c.root()
}
/// The salt as drawn.
pub fn sigma(c: &Header) -> [u64; 7] {
    c.sigma()
}
/// The identifier's words.
pub fn id_words(c: &Header) -> &[u64; 8] {
    c.id_ref().words()
}
/// The key at an index.
pub fn key(r: &KeyList, index: u32) -> Option<&[u8; PK_BYTES]> {
    r.key(index).map(|k| k.as_bytes())
}
/// The siblings on the path of shard t to the top, lowest first.
pub fn path(r: &KeyList, t: u32) -> Option<alloc::vec::Vec<&[u64]>> {
    r.path(t)
}
/// The identifier under which a signature was checked.
pub fn checked_id(v: &Checked) -> &Id {
    v.id()
}
/// The message of a checked signature.
pub fn checked_message(v: &Checked) -> &Message {
    v.message()
}
/// The string M'.
pub fn bytes_of(m: &Message) -> &[u8] {
    m.mprime()
}
/// The 27 words of a message.
pub fn words_of(m: &Message) -> &[u64; 27] {
    m.words()
}
/// The index of a checked signature.
pub fn checked_index(v: &Checked) -> u32 {
    v.index()
}
/// The bytes of a checked signature.
pub fn checked_signature(v: &Checked) -> &[u8; SIG_BYTES] {
    v.sig()
}
/// The pinned systems of the form near category 3.
pub fn pins() -> &'static [SystemPin] {
    &crate::pins::LEVEL3_PINS
}
/// The pinned outer systems of the tree.
pub fn pins_tree() -> &'static [SystemPin] {
    &crate::pins::TREE_OUTER
}
/// The spare slots of an inner proof.
pub const fn spare(s: Version) -> usize {
    s.spare()
}
/// The message digest of an inner proof's messages. None if they pass its slots.
pub fn message_digest(c: &Header, messages: &[impl AsRef<Message>]) -> Option<[u64; 7]> {
    if messages.len() + c.version().spare() > 1 << c.ln() {
        return None;
    }
    messages::digests(&c.salt(), &[MessageList::each(messages)])?.pop()
}
/// The message table of an inner proof at a point. None if the point or the list does not fit.
pub fn message_table_value(
    s: Version,
    messages: &[impl AsRef<Message>],
    slot: &[[u64; 4]],
    row: &[[u64; 4]],
) -> Option<[u64; 4]> {
    if slot.len() > crate::header::LARGE_LN.into() || messages.len() + s.spare() > 1 << slot.len() {
        return None;
    }
    if row.len() != messages::ROW {
        return None;
    }
    let point = |x: &[[u64; 4]]| x.iter().map(|&e| E(e)).collect::<alloc::vec::Vec<_>>();
    Some(
        messages::value_with(s.spare(), &[E::ONE], &[MessageList::each(messages)], &point(slot), &point(row))
            .0,
    )
}
/// The messages that a pair list gives these indices. None if it lacks one, or if they do not rise.
pub fn messages_in(
    s: &crate::api::PairList,
    indices: impl Iterator<Item = u32>,
) -> Option<alloc::vec::Vec<Message>> {
    let mut from = 0;
    let message = |index: u32| {
        let at = s.places(&[index])?.pop().filter(|&i| i >= from)?;
        from = at + 1;
        s.messages().message(at)
    };
    indices.map(message).collect()
}
/// The pinned systems on the ring digest.
pub fn pins_ring() -> &'static [SystemPin] {
    &crate::pins::RING
}
/// The pinned systems on the module digest.
pub fn pins_module() -> &'static [SystemPin] {
    &crate::pins::TWO_LAYER
}
/// The class (lc, ln) of a list of n keys.
pub fn class_of(s: Version, n: u32) -> Option<(u8, u8)> {
    crate::header::class_of(s, n.into())
}
/// The pinned middle systems of the tree.
pub fn pins_middle() -> &'static [crate::pins::pin::Pin] {
    &crate::pins::TREE_MIDDLE
}
/// The term list of a pinned system in the plain file form.
pub fn plain_terms(pin: &crate::pins::pin::Pin) -> Option<alloc::vec::Vec<u8>> {
    Some(crate::table::plain::plain(&crate::table::decode::decode(pin.terms()).ok()?))
}

pub use crate::register::fast::base_from_rows_module;
pub use crate::register::fast::base_from_rows_ring;
/// The rank of the module digest.
pub const MODULE_RANK: usize = crate::register::matrix::RANK;
/// The digits that one row of a key's matrix multiplies.
pub const MODULE_WIDTH: usize = crate::register::matrix::WIDTH;
pub use crate::register::fast::base_from_pairs;

/// The pairs of the keys with these addresses, key after key, or the place of the first short pair.
pub fn ring_pairs(addresses: &[u64], runner: &dyn Runner) -> Result<alloc::vec::Vec<u64>, usize> {
    crate::register::draws::pairs(addresses, runner)
}

/// The matrices of the keys with these addresses, key after key, or the place of the first short matrix.
pub fn module_matrices(addresses: &[u64], runner: &dyn Runner) -> Result<alloc::vec::Vec<u64>, usize> {
    crate::register::matrix::matrices(addresses, runner)
}
/// The constant salt of the form for unregistered keys.
pub fn any_salt() -> [u64; 7] {
    crate::oracle::any_salt()
}
/// The pairs of these slots of the pair table.
pub fn table_pairs(
    sigma: &[u64; 7],
    slots: &[u64],
    runner: &dyn Runner,
) -> Result<alloc::vec::Vec<u64>, usize> {
    crate::register::draws::pairs_under(sigma, slots, runner)
}
/// The same for unregistered keys.
pub mod any {
    use crate::api::any_keys::*;
    use crate::field::E;
    use crate::forms::any_keys;
    use crate::forms::any_keys::records;
    use crate::pins::TABLE_DIGESTS;
    use alloc::vec::Vec;

    /// The words of a record.
    pub type Row = [u64; records::ROW];
    fn parted(rows: &[Row]) -> Option<(Vec<records::Row<'_>>, Vec<u32>)> {
        Some((records::rows_of(rows), (0..rows.len() as u32).collect()))
    }
    /// The records of the entries, in the given order.
    pub fn rows(entries: &[(&Key, &Message)]) -> Vec<Row> {
        records::rows(&plain(entries)).iter().map(records::Row::words).collect()
    }
    /// Whether entries with these messages keep the cap on blocks.
    pub fn within_cap<'a>(messages: impl Iterator<Item = &'a Message>) -> bool {
        messages.fold(0usize, |sum, m| sum.saturating_add(records::blocks(m.as_bytes().len()))) <= MOST_BLOCKS
    }
    /// The order of records.
    pub fn order(a: &Row, b: &Row) -> core::cmp::Ordering {
        (&a[records::KEY..], &a[..records::KEY]).cmp(&(&b[records::KEY..], &b[..records::KEY]))
    }
    /// The digest of a list of records. None if they pass an inner proof's slots.
    pub fn message_digest(salt: &[u64; 7], rows: &[Row]) -> Option<[u64; 7]> {
        let (rows, all) = parted(rows)?;
        records::digests(&[*salt], &rows, &[all])?.pop()
    }
    /// The record table of a list at a point.
    pub fn key_table_value(rows: &[Row], slot: &[[u64; 4]], at: &[[u64; 4]]) -> Option<[u64; 4]> {
        let ((rows, all), at) = (parted(rows)?, <[_; records::ADDR]>::try_from(at).ok()?);
        records::value(&rows, &[all], &[E::ONE], &slot.iter().map(|&e| E(e)).collect::<Vec<_>>(), &at.map(E))
            .map(|x| x.0)
    }
    /// The salt of the pair table.
    pub fn sigma() -> [u64; 7] {
        crate::pins::TABLE_SALT
    }
    /// The salt of a list with these keys.
    pub fn inner_salt<'a>(keys: impl Iterator<Item = &'a Key>) -> [u64; 7] {
        records::sigma_of_keys(keys)
    }
    /// The identifier and the salt of the fold, from the salts of the lists.
    pub fn named(leaves: &[[u64; 7]]) -> ([u64; 8], [u64; 7]) {
        records::named(leaves)
    }
    /// The tops of the pair tables.
    pub fn roots() -> &'static any_keys::TableDigests {
        TABLE_DIGESTS
    }
    /// The pinned systems of the form.
    pub fn pins() -> &'static [crate::pins::SystemPin] {
        &crate::pins::ANY_KEYS
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_come_for_rising_indices_alone() {
        let m = |i: u8| Message::new(&[], &[i]).unwrap();
        let list = PairList::new([(2, m(2)), (5, m(5)), (9, m(9))].into_iter()).unwrap();
        let found = |at: &[u32]| messages_in(&list, at.iter().copied());
        assert_eq!(found(&[2, 9]), Some(alloc::vec![m(2), m(9)]));
        assert!(found(&[2, 2]).is_none() && found(&[5, 2]).is_none() && found(&[3]).is_none())
    }
}
