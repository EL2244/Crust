//! Verify and VerifyEach of the two-layer forms (scheme, section 9).

use crate::Check;
use crate::api::Message;
use crate::api::Need;
use crate::api::Refusal;
use crate::bytes;
use crate::domains::OUTER_LEVEL;
use crate::field::E;
use crate::forms::one_message::named;
use crate::forms::one_message::weight_met;
use crate::header::Header;
use crate::header::Version;
use crate::layout::Stack;
use crate::messages;
use crate::messages::MessageList;
use crate::outer::steps::Claimed;
use crate::pair_list::PairList;
use crate::pins::SystemPin;
use crate::signers::Signers;
use crate::systems;
use crate::systems::ED;
use crate::systems::Source;
use crate::systems::pinned::Decoded;
use crate::systems::system::System;
use crate::table::accumulator;
use alloc::vec;
use alloc::vec::Vec;
use core::borrow::Borrow;

/// The most inner proofs of an aggregate, and the most pair lists of a check.
const MOST: usize = 4;
const HW: usize = crate::inner_hash::hw::<ED>();

/// The tests of the evaluators at loading.
pub(crate) fn test(p: &SystemPin, sys: &System<ED>) -> Option<()> {
    crate::check(above(&sys.params, p.pin.ln()), Check::UnusedCode).ok()?;
    sys.own.as_ref()?.test(p.pin.key(), &sys.terms)?;
    sys.accumulator.as_ref()?.test(&sys.terms, p.pin.key())?;
    messages::test_with(Version::from_byte(p.pin.version())?.spare(), p.pin.key(), p.pin.ln())
}
/// Whether the one entry of the unused table 14 lies above the columns of the message tables.
pub(crate) fn above(kinds: &[crate::outer::params::Params], ln: u8) -> bool {
    for i in 0..kinds.len() {
        let lay = &kinds[i].lay;
        if lay.top().saturating_sub(1 << lay.sl) >> ln.min(32) < MOST as u64 {
            return false;
        }
    }
    true
}

/// The inner proofs under this system byte, if it belongs to the header's class.
fn proofs_of(c: &Header, class: u8) -> Option<usize> {
    let (one, four) = match (c.version() == Version::Module, c.lc()) {
        (false, 8) => (17, 21),
        (false, 10) => (113, 117),
        (false, _) => (25, 121),
        (true, 8) => (16, 20),
        (true, 10) => (24, 28),
        (true, _) => (48, 52),
    };
    if class == one || class == one + 2 {
        Some(1)
    } else if class == four || class == four + 2 {
        Some(MOST)
    } else {
        None
    }
}
fn bitmap_bytes(c: &Header) -> usize {
    c.keys_a_shard().min(c.n()).div_ceil(8) as usize
}
/// The bytes before the accumulator. An unknown byte counts as the longest form.
pub(crate) fn head(c: &Header, class: u8) -> usize {
    1 + proofs_of(c, class).unwrap_or(MOST) * (1 + bitmap_bytes(c))
}

/// An inner proof as the aggregate names it.
#[derive(PartialEq)]
struct Entry {
    shard: u8,
    pair_list: usize,
    /// One bit for each slot of the shard.
    bits: Vec<u64>,
    count: usize,
}
impl Entry {
    /// Step 4.
    fn read(c: &Header, b: &[u8]) -> Result<Self, Refusal> {
        let (&first, map) = b.split_first().ok_or(Refusal::Length)?;
        let (shard, full, places) = (first & 15, c.keys_a_shard() as usize, 1usize << c.ln());
        let indices = (c.n() as usize).saturating_sub(usize::from(shard) * full).min(full);
        let (bits, count) = bytes::bits(map, indices, places / 64)?;
        crate::demand(count <= places - c.version().spare(), Refusal::Bitmap)?;
        Ok(Self { shard, pair_list: (first >> 4).into(), bits, count })
    }
    /// Appends the binary digits of the shard's number, lowest first.
    fn put_digits(&self, c: &Header, out: &mut Vec<u64>) {
        for l in 0..c.lc() - c.ln() {
            out.push(u64::from(self.shard >> l & 1))
        }
    }
    fn indices(&self, c: &Header) -> Vec<u32> {
        let first = u32::from(self.shard) * c.keys_a_shard();
        let mut out = Vec::with_capacity(self.count);
        for j in 0..self.bits.len() {
            put_indices(self.bits[j], first + 64 * j as u32, &mut out)
        }
        out
    }
    /// Adds the entry's indices to a union. A full shard holds a whole number of bytes of keys.
    fn add_to(&self, bits: &mut [u64], full: usize) {
        for i in 0..full {
            let (byte, at) = (self.bits[i / 8] >> (8 * (i % 8)) & 255, usize::from(self.shard) * full + i);
            if at / 8 < bits.len() {
                bits[at / 8] |= byte << (8 * (at % 8))
            }
        }
    }
}
/// Appends first + k for each set bit k of the word.
pub(crate) fn put_indices(word: u64, first: u32, out: &mut Vec<u32>) {
    let mut rest = word;
    while rest != 0 {
        out.push(first + rest.trailing_zeros());
        rest &= rest - 1
    }
}
fn read_entries(c: &Header, b: &[u8], count: usize, len: usize) -> Result<Vec<Entry>, Refusal> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(Entry::read(c, &b[i * len..(i + 1) * len])?)
    }
    Ok(out)
}
/// The union of the entries that name this pair list, or of all entries.
fn union(c: &Header, entries: &[Entry], pair_list: Option<usize>) -> Vec<u64> {
    let (mut bits, full) = (vec![0u64; (1 << c.lc()) / 64], c.keys_a_shard() as usize / 8);
    for i in 0..entries.len() {
        let taken = match pair_list {
            Some(r) => entries[i].pair_list == r,
            None => true,
        };
        if taken {
            entries[i].add_to(&mut bits, full)
        }
    }
    bits
}
fn indices_below(all: &[PairList], n: u32) -> bool {
    for r in 0..all.len() {
        if let Some(&last) = all[r].indices().last() {
            if last >= n {
                return false;
            }
        }
    }
    true
}
fn lists_below(entries: &[Entry], count: usize) -> bool {
    for i in 0..entries.len() {
        if entries[i].pair_list >= count {
            return false;
        }
    }
    true
}
fn bits_of(indices: &[u32], words: usize) -> Vec<u64> {
    let mut bits = vec![0u64; words];
    for k in 0..indices.len() {
        bits[indices[k] as usize / 64] |= 1 << (indices[k] % 64)
    }
    bits
}
/// Whether each bit of x is set in y.
fn within(x: &[u64], y: &[u64]) -> bool {
    for i in 0..x.len() {
        if x[i] & !y[i] != 0 {
            return false;
        }
    }
    true
}
fn weight_of(c: &Header, indices: &[u32]) -> u64 {
    let mut weight = 0;
    for k in 0..indices.len() {
        weight += c.weight(indices[k] as usize)
    }
    weight
}
/// Step 5 for pair list r.
fn list_covered(c: &Header, entries: &[Entry], r: usize, pair_list: &PairList) -> Result<Signers, Refusal> {
    let named = union(c, entries, Some(r));
    let bits = bits_of(pair_list.indices(), named.len());
    crate::demand(within(&bits, &named), Refusal::Cover)?;
    crate::demand(within(&named, &bits), Refusal::Cover)?;
    let weight = weight_of(c, pair_list.indices());
    Ok(Signers::of_pair_list(c.id(), pair_list, bits, weight, c.total()))
}
fn lists_covered(c: &Header, entries: &[Entry], all: &[PairList]) -> Result<Vec<Signers>, Refusal> {
    let mut out = Vec::with_capacity(all.len());
    for r in 0..all.len() {
        out.push(list_covered(c, entries, r, &all[r])?)
    }
    Ok(out)
}

/// The messages of an entry: all those of a pair list, or a list of their own.
pub(crate) enum Picked {
    Whole(PairList),
    Own(MessageList),
}
impl Borrow<MessageList> for Picked {
    fn borrow(&self) -> &MessageList {
        match self {
            Self::Whole(pair_list) => pair_list.messages(),
            Self::Own(list) => list,
        }
    }
}
fn picked_in(all: &[PairList], c: &Header, e: &Entry) -> Option<Picked> {
    let pair_list = all.get(e.pair_list)?;
    let indices = e.indices(c);
    if indices[..] == *pair_list.indices() {
        return Some(Picked::Whole(pair_list.clone()));
    }
    Some(Picked::Own(MessageList::picked(pair_list.messages(), &pair_list.places(&indices)?)?))
}
/// The first entry before number i that equals it.
fn earlier(entries: &[Entry], i: usize) -> Option<usize> {
    for j in 0..i {
        if entries[j] == entries[i] {
            return Some(j);
        }
    }
    None
}
/// Msg at a point.
fn table_of(
    spare: usize,
    stack: Stack,
    ln: usize,
    picked_lists: &[Picked],
    of: &[usize],
    point: &[E<ED>],
) -> Option<E<ED>> {
    messages::table_with(spare, stack, ln, picked_lists, of, point)
}
/// The payload of the statement: shard, bitmap and message digest of each entry.
fn payload_of(
    c: &Header,
    entries: &[Entry],
    of: &[usize],
    digests: &[[u64; HW]],
    stated: usize,
) -> Result<Vec<u64>, Refusal> {
    let mut payload = Vec::with_capacity(stated);
    for i in 0..entries.len() {
        entries[i].put_digits(c, &mut payload);
        payload.extend_from_slice(&entries[i].bits);
        payload.extend_from_slice(digests.get(of[i]).ok_or(Refusal::Unsupported)?)
    }
    Ok(payload)
}

/// What a caller asks: signers of one message that meet a need, or the pairs of some lists.
#[derive(Clone, Copy)]
pub(crate) enum Asked<'a> {
    One(&'a Message, Need),
    PairLists(&'a [PairList]),
}
impl<'a> Asked<'a> {
    /// The caller's part of step 1.
    fn valid(self, c: &Header) -> bool {
        match self {
            Self::One(_, need) => need.valid(),
            Self::PairLists(all) => 1 <= all.len() && all.len() <= MOST && indices_below(all, c.n()),
        }
    }
    /// Step 5. It gives the values that step 11 returns.
    fn covered(self, c: &Header, entries: &[Entry]) -> Result<Vec<Signers>, Refusal> {
        let count = if let Self::PairLists(all) = self { all.len() } else { 1 };
        crate::demand(lists_below(entries, count), Refusal::Cover)?;
        match self {
            Self::One(m, need) => {
                let bits = union(c, entries, None);
                let weight = weight_met(c, &bits, need)?;
                Ok(vec![Signers::new(c.id(), m, bits, weight, c.total())])
            }
            Self::PairLists(all) => lists_covered(c, entries, all),
        }
    }
    fn picked_for(self, c: &Header, e: &Entry) -> Option<Picked> {
        match self {
            Self::One(m, _) => Some(Picked::Own(MessageList::one(m, e.count))),
            Self::PairLists(all) => picked_in(all, c, e),
        }
    }
    /// The messages of each entry, once for an entry that repeats, and the number of each entry's list.
    fn picked_lists(self, c: &Header, entries: &[Entry]) -> Result<(Vec<Picked>, Vec<usize>), Refusal> {
        let (mut picked_lists, mut of) = (Vec::new(), Vec::new());
        for i in 0..entries.len() {
            if let Some(j) = earlier(entries, i) {
                of.push(of[j])
            } else {
                of.push(picked_lists.len());
                picked_lists.push(self.picked_for(c, &entries[i]).ok_or(Refusal::Cover)?)
            }
        }
        Ok((picked_lists, of))
    }
}

/// The check under the form "entry". It gives one value for one message, and one for each pair list.
pub(crate) fn verify_as(
    entry: Version,
    s: &impl Source,
    c: &Header,
    asked: Asked,
    b: &[u8],
) -> Result<Vec<Signers>, Refusal> {
    verify_with(entry, s, c, asked, b, |picked_lists| match messages::digests(&c.salt(), picked_lists) {
        Some(digests) => digests,
        None => Vec::new(),
    })
}
/// Steps 1 to 5, then the proof.
pub(crate) fn verify_with(
    entry: Version,
    s: &impl Source,
    c: &Header,
    asked: Asked,
    b: &[u8],
    digests: impl FnOnce(&[Picked]) -> Vec<[u64; HW]>,
) -> Result<Vec<Signers>, Refusal> {
    crate::demand(c.version() == entry, Refusal::Unsupported)?;
    let max_len = systems::max_len_in(s, c);
    if max_len == 0 || !asked.valid(c) {
        return Err(Refusal::Unsupported);
    }
    if b.len() > max_len {
        return Err(Refusal::Length);
    }
    let (&class, rest) = b.split_first().ok_or(Refusal::Length)?;
    let k = proofs_of(c, class).ok_or(Refusal::Proof(crate::Error::Check(crate::Check::SystemByte)))?;
    let len = head(c, class) - 1;
    if rest.len() < len || !(rest.len() - len).is_multiple_of(8) {
        return Err(Refusal::Length);
    }
    let (entries, words) = rest.split_at(len);
    let entries = read_entries(c, entries, k, 1 + bitmap_bytes(c))?;
    let signers = asked.covered(c, &entries)?;
    let Ok((p, there)) = named(s, c, class) else {
        return Err(Refusal::Unsupported);
    };
    proved(p, there, c, asked, class, &entries, words, digests)?;
    Ok(signers)
}
/// Steps 6 to 10.
fn proved(
    p: &SystemPin,
    there: &Decoded<ED>,
    c: &Header,
    asked: Asked,
    class: u8,
    entries: &[Entry],
    words: &[u8],
    digests: impl FnOnce(&[Picked]) -> Vec<[u64; HW]>,
) -> Result<(), Refusal> {
    let (sys, kinds) = there;
    let Some(&Some(kind)) = kinds.first() else {
        return Err(Refusal::Unsupported);
    };
    let (ln, height) = (usize::from(c.ln()), usize::from(c.lc() - c.ln()));
    let stated = entries.len() * (height + (1 << ln) / 64 + HW);
    let fits = kind < sys.params.len() && sys.params[kind].payload == stated;
    crate::demand(fits, Refusal::Unsupported)?;
    let cols = accumulator::columns(c.ln());
    let (acc, proof) = bytes::acc_and_proof(words, 1, accumulator::words(cols) - 1)?;
    let (picked_lists, of) = asked.picked_lists(c, entries)?;
    let digests = digests(&picked_lists);
    let payload = payload_of(c, entries, &of, &digests, stated)?;
    let salt = c.salt();
    let acc = accumulator::expand_at(sys.stack, cols, &acc);
    let stmt =
        crate::statement::build::statement::<ED>(OUTER_LEVEL, p.pin.key(), c.root(), &salt, &acc, &payload);
    let claimed = Claimed { class, id: c.id_ref().words(), ty: 0, stmt: &stmt };
    let (spare, stack, picked_lists, of) = (c.version().spare(), sys.stack, &picked_lists[..], &of[..]);
    let table = move |point: &[E<ED>]| table_of(spare, stack, ln, picked_lists, of, point);
    sys.check_with_accumulator(kind, &claimed, &proof, table).map_err(|e| Refusal::Proof(e))
}
