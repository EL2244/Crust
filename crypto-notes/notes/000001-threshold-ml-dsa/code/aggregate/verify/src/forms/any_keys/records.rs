//! Keys, records and their order (unregistered keys, section 3). The code calls a record a row.

pub(crate) mod check;
pub(crate) mod table;
use crate::api::any_keys::Message;
use crate::field::E;
use crate::header::SaltWords;
use crate::keccak::add_eight;
use crate::keccak::add_one;
use crate::keccak::permute_wide;
use crate::register::PK_BYTES;
use crate::systems::ED;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;

pub(crate) use crate::forms::any_keys::records::check::test;
pub(crate) use crate::forms::any_keys::records::table::*;

type F = E<ED>;
/// Eight states side by side, word by word.
type States = crate::keccak::Wide;
/// The words of a key, of mu and of a record.
pub(crate) const KEY: usize = PK_BYTES / 8;
pub(crate) const MU: usize = 8;
pub(crate) const ROW: usize = KEY + MU;
/// The spare slots, the slots of the largest class as a power of two, and its most entries.
pub(crate) const SPARE: usize = 16;
pub(crate) const LN: usize = 10;
pub(crate) const HELD: usize = (1 << LN) - SPARE;
/// The most inner proofs of an aggregate.
pub(crate) const LEAVES: usize = 4;
/// The bits of a coefficient of t1, and the groups of 64 coefficients with their bytes.
const PLANES: usize = 10;
pub(crate) const GROUPS: usize = 24;
pub(crate) const GROUP_BYTES: usize = 8 * PLANES;

/// A public key in the form that a check reads: its 244 words and tr.
#[derive(Clone, PartialEq, Eq)]
pub struct Key {
    words: [u64; KEY],
    tr: [u8; TR],
}
/// A key has another length than 1,952 bytes. It names the first such key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyLength(pub usize);
impl Key {
    /// The key with these bytes.
    pub fn new(pk: &[u8]) -> Result<Self, KeyLength> {
        match Self::many(&[pk])?.pop() {
            Some(key) => Ok(key),
            None => Err(KeyLength(0)),
        }
    }
    /// Several keys, hashed side by side.
    pub fn many(pks: &[impl AsRef<[u8]>]) -> Result<Vec<Self>, KeyLength> {
        let other = first_other(pks);
        if other < pks.len() {
            return Err(KeyLength(other));
        }
        let (mut out, mut from) = (Vec::with_capacity(pks.len()), 0);
        let (mut copies, mut words) = ([[0; PK_BYTES]; 8], [[0; KEY]; 8]);
        while from < pks.len() {
            let count = (pks.len() - from).min(8);
            let done = copied(pks, from, count, &mut copies);
            if done < count {
                return Err(KeyLength(from + done));
            }
            put_keys(&copies, count, &mut words, &mut out);
            from += count
        }
        Ok(out)
    }
}
/// The place of the first key of another length, or the count of keys.
fn first_other(pks: &[impl AsRef<[u8]>]) -> usize {
    for i in 0..pks.len() {
        if pks[i].as_ref().len() != PK_BYTES {
            return i;
        }
    }
    pks.len()
}
/// Copies keys up to the first of another length. The hash and the words then read one copy.
fn copied(pks: &[impl AsRef<[u8]>], from: usize, count: usize, copies: &mut [[u8; PK_BYTES]; 8]) -> usize {
    for i in 0..count {
        let pk = pks[from + i].as_ref();
        if pk.len() != PK_BYTES {
            return i;
        }
        copies[i].copy_from_slice(pk)
    }
    count
}
fn put_keys(eight: &[[u8; PK_BYTES]; 8], count: usize, words: &mut [[u64; KEY]; 8], out: &mut Vec<Key>) {
    let tr = tr_of(eight, count);
    for i in 0..count {
        words_of(&eight[i], &mut words[i])
    }
    for i in 0..count {
        out.push(Key { words: words[i], tr: tr_in(&tr, i) })
    }
}
#[inline(always)]
fn each<T>(x: &[T; 8]) -> [&T; 8] {
    [&x[0], &x[1], &x[2], &x[3], &x[4], &x[5], &x[6], &x[7]]
}
/// The bits of the first "count" of eight states.
#[inline(always)]
fn first_states(count: usize) -> u8 {
    ((1u16 << count) - 1) as u8
}
impl core::fmt::Debug for Key {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Key({:016x}..)", self.words[0].swap_bytes())
    }
}
const TR: usize = 64;
const BLOCK: usize = 8 * crate::shake::RATE;
#[inline(always)]
fn block_at(b: &[u8], t: usize) -> &[u8; BLOCK] {
    &b.as_chunks().0[t]
}
#[inline(always)]
fn key_blocks(k: &[[u8; PK_BYTES]; 8], t: usize) -> [&[u8; BLOCK]; 8] {
    [
        block_at(&k[0], t),
        block_at(&k[1], t),
        block_at(&k[2], t),
        block_at(&k[3], t),
        block_at(&k[4], t),
        block_at(&k[5], t),
        block_at(&k[6], t),
        block_at(&k[7], t),
    ]
}
/// The states that hold tr of up to eight keys.
fn tr_of(keys: &[[u8; PK_BYTES]; 8], count: usize) -> States {
    let (mut s, live) = ([[0; 8]; 25], first_states(count));
    for t in 0..PK_BYTES / BLOCK {
        add_eight(&mut s, key_blocks(keys, t));
        permute_wide(&mut s, live, 24)
    }
    let mut last = [[0; BLOCK]; 8];
    for k in 0..8 {
        last[k][..PK_BYTES % BLOCK].copy_from_slice(&keys[k][PK_BYTES - PK_BYTES % BLOCK..]);
        (last[k][PK_BYTES % BLOCK], last[k][BLOCK - 1]) = (0x1f, 0x80)
    }
    add_eight(&mut s, each(&last));
    permute_wide(&mut s, live, 24);
    s
}
fn tr_in(s: &States, k: usize) -> [u8; TR] {
    let mut tr = [0; TR];
    for j in 0..8 {
        tr[8 * j..8 * j + 8].copy_from_slice(&s[j][k].to_le_bytes())
    }
    tr
}
#[inline(always)]
fn le(b: &[u8]) -> u128 {
    let mut x = [0; 16];
    x[..b.len()].copy_from_slice(b);
    u128::from_le_bytes(x)
}
/// The words of a key, on the fastest path that the processor has.
fn words_of(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) {
    for i in 0..4 {
        out[i] = le(&pk[8 * i..8 * i + 8]) as u64
    }
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if crate::fast::planes::wide(pk, out) || crate::fast::planes::narrow(pk, out) {
        return;
    }
    planes_portable(pk, out)
}
/// Exchanges the bits under the mask with those "shift" places above.
#[inline(always)]
fn swapped(x: u64, shift: u32, mask: u64) -> u64 {
    let t = (x ^ x >> shift) & mask;
    x ^ (t ^ t << shift)
}
/// Transposes a word as a matrix of 8 by 8 bits.
#[inline(always)]
fn turned(x: u64) -> u64 {
    swapped(
        swapped(swapped(x, 7, 0x00aa_00aa_00aa_00aa), 14, 0x0000_cccc_0000_cccc),
        28,
        0x0000_0000_f0f0_f0f0,
    )
}
/// The low bytes and the two high bits of eight coefficients.
#[inline(always)]
fn parted(x: u128) -> (u64, u64) {
    let (mut low, mut high) = (0, 0);
    for i in 0..8 {
        let t = (x >> (PLANES * i)) as u64;
        low |= (t & 255) << (8 * i);
        high |= (t >> 8 & 3) << (8 * i)
    }
    (low, high)
}
#[inline(always)]
fn spread(planes: &mut [u64; PLANES], low: u64, q: usize) {
    for e in 0..8 {
        planes[e] |= (low >> (8 * e) & 255) << (8 * q)
    }
}
/// The ten words of group g.
#[inline(always)]
fn group_planes(pk: &[u8; PK_BYTES], g: usize) -> [u64; PLANES] {
    let mut planes = [0; PLANES];
    for q in 0..8 {
        let at = 32 + GROUP_BYTES * g + PLANES * q;
        let (low, high) = parted(le(&pk[at..at + PLANES]));
        let (low, high) = (turned(low), turned(high));
        spread(&mut planes, low, q);
        planes[8] |= (high & 255) << (8 * q);
        planes[9] |= (high >> 8 & 255) << (8 * q)
    }
    planes
}
fn planes_portable(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) {
    for g in 0..GROUPS {
        out[4 + PLANES * g..4 + PLANES * g + PLANES].copy_from_slice(&group_planes(pk, g))
    }
}
fn bits_plain(pk: &[u8; PK_BYTES], n: usize, out: &mut [u64; KEY]) {
    for e in 0..PLANES {
        let bit = PLANES * n + e;
        out[4 + PLANES * (n / 64) + e] |= u64::from(pk[32 + bit / 8] >> (bit % 8) & 1) << (n % 64)
    }
}
/// The words of t1 by their definition.
fn planes_plain(pk: &[u8; PK_BYTES], out: &mut [u64; KEY]) {
    for n in 0..64 * GROUPS {
        bits_plain(pk, n, out)
    }
}

/// A holder of a key's words.
pub(crate) trait Words: Copy {
    fn get(&self) -> &[u64; KEY];
}
impl Words for &[u64; KEY] {
    #[inline(always)]
    fn get(&self) -> &[u64; KEY] {
        self
    }
}
/// A key with its message.
pub(crate) trait Entry {
    type Held: Words;
    fn key(&self) -> &Key;
    fn text(&self) -> &[u8];
    fn held(&self) -> Self::Held;
}
impl<'a> Entry for (&'a Key, &Message) {
    type Held = &'a [u64; KEY];
    fn key(&self) -> &Key {
        self.0
    }
    fn text(&self) -> &[u8] {
        self.1.as_bytes()
    }
    fn held(&self) -> &'a [u64; KEY] {
        &self.0.words
    }
}
/// A record.
#[derive(Clone, Copy)]
pub(crate) struct RowOf<W> {
    pub(crate) key: W,
    pub(crate) mu: [u64; MU],
    /// tr of the key, or zeros in a record made from its words alone.
    tr: [u8; TR],
}
pub(crate) type Row<'a> = RowOf<&'a [u64; KEY]>;
impl<W: Words> RowOf<W> {
    pub(crate) fn words(&self) -> [u64; ROW] {
        let mut words = [0; ROW];
        words[..KEY].copy_from_slice(self.key.get());
        words[KEY..].copy_from_slice(&self.mu);
        words
    }
    /// The order of records.
    pub(crate) fn order(&self, o: &Self) -> Ordering {
        match self.mu.cmp(&o.mu) {
            Ordering::Equal => self.key.get().cmp(o.key.get()),
            decided => decided,
        }
    }
}
/// The blocks that an entry counts against the cap.
pub(crate) fn blocks(len: usize) -> usize {
    PK_BYTES / BLOCK + 1 + len.saturating_add(64) / BLOCK + 1
}
/// A block of SHAKE256, padded if room is left.
#[inline(always)]
fn filled(head: &[u8], rest: &[u8]) -> [u8; BLOCK] {
    let (mut block, held) = ([0; BLOCK], head.len());
    let count = rest.len().min(BLOCK - held);
    block[..held].copy_from_slice(head);
    block[held..held + count].copy_from_slice(&rest[..count]);
    if held + count < BLOCK {
        block[held + count] = 0x1f;
        block[BLOCK - 1] |= 0x80
    }
    block
}
/// Adds block t of tr, message and padding to state k.
#[inline(always)]
fn add_mu_block(s: &mut States, k: usize, tr: &[u8; TR], text: &[u8], t: usize) {
    if t == 0 {
        return add_one(s, k, &filled(tr, text));
    }
    let rest = &text[BLOCK * t - TR..];
    if rest.len() >= BLOCK { add_one(s, k, block_at(rest, 0)) } else { add_one(s, k, &filled(&[], rest)) }
}
/// The entry and the next block of each live state, and the next entry.
struct Jobs {
    entry: [usize; 8],
    block: [usize; 8],
    live: u8,
    next: usize,
}
#[inline(always)]
fn first_words<const N: usize>(s: &States, k: usize) -> [u64; N] {
    let mut words = [0; N];
    for i in 0..N {
        words[i] = s[i][k]
    }
    words
}
#[inline(always)]
fn put(s: &mut States, k: usize, words: &[u64; 25]) {
    for i in 0..25 {
        s[i][k] = words[i]
    }
}
/// Gives state k its next block, or takes its mu and starts the next entry.
#[inline(always)]
fn feed(entries: &[impl Entry], k: usize, s: &mut States, jobs: &mut Jobs, mu: &mut [[u64; MU]]) {
    if jobs.live >> k & 1 == 1 {
        let (entry, t) = (&entries[jobs.entry[k]], jobs.block[k]);
        if t <= (TR + entry.text().len()) / BLOCK {
            add_mu_block(s, k, &entry.key().tr, entry.text(), t);
            jobs.block[k] = t + 1;
            return;
        }
        mu[jobs.entry[k]] = first_words(s, k);
        jobs.live &= !(1 << k)
    }
    start_next(entries, k, s, jobs)
}
#[inline(always)]
fn start_next(entries: &[impl Entry], k: usize, s: &mut States, jobs: &mut Jobs) {
    if jobs.next < entries.len() {
        let entry = &entries[jobs.next];
        put(s, k, &[0; 25]);
        add_mu_block(s, k, &entry.key().tr, entry.text(), 0);
        (jobs.entry[k], jobs.block[k]) = (jobs.next, 1);
        jobs.live |= 1 << k;
        jobs.next += 1
    }
}
fn feed_all(entries: &[impl Entry], s: &mut States, jobs: &mut Jobs, mu: &mut [[u64; MU]]) {
    for k in 0..8 {
        feed(entries, k, s, jobs, mu)
    }
}
/// mu of each entry, eight at a time.
fn mus(entries: &[impl Entry]) -> Vec<[u64; MU]> {
    let (mut s, mut mu) = ([[0; 8]; 25], vec![[0; MU]; entries.len()]);
    let mut jobs = Jobs { entry: [0; 8], block: [0; 8], live: 0, next: 0 };
    feed_all(entries, &mut s, &mut jobs, &mut mu);
    while jobs.live != 0 {
        permute_wide(&mut s, jobs.live, 24);
        feed_all(entries, &mut s, &mut jobs, &mut mu)
    }
    mu
}
/// The records of the entries, in the given order.
pub(crate) fn rows<T: Entry>(entries: &[T]) -> Vec<RowOf<T::Held>> {
    let (mu, mut out) = (mus(entries), Vec::with_capacity(entries.len()));
    for i in 0..entries.len() {
        out.push(RowOf { key: entries[i].held(), mu: mu[i], tr: entries[i].key().tr })
    }
    out
}
/// The salt of a list.
pub(crate) fn sigma<K: Words>(rows: &[RowOf<K>]) -> SaltWords {
    let mut trs = Vec::with_capacity(rows.len() * TR / 8);
    for i in 0..rows.len() {
        trs.extend_from_slice(&crate::whole_words(&rows[i].tr))
    }
    crate::oracle::list_salt(crate::forms::any_keys::VERSION, &trs)
}
pub(crate) fn sigma_of_keys<'a>(keys: impl Iterator<Item = &'a Key>) -> SaltWords {
    crate::oracle::list_salt(
        crate::forms::any_keys::VERSION,
        &keys.flat_map(|k| crate::whole_words(&k.tr)).collect::<Vec<_>>(),
    )
}
/// The identifier, and its first seven words, which salt the fold.
pub(crate) fn named(leaves: &[SaltWords]) -> ([u64; 8], SaltWords) {
    let x = crate::oracle::any_id(leaves.as_flattened());
    (x, [x[0], x[1], x[2], x[3], x[4], x[5], x[6]])
}
/// The keys of "count" records, repeated to fill eight places.
fn eight_keys<W: Words>(rows: &[RowOf<W>], from: usize, count: usize) -> [W; 8] {
    [
        rows[from].key,
        rows[from + 1 % count].key,
        rows[from + 2 % count].key,
        rows[from + 3 % count].key,
        rows[from + 4 % count].key,
        rows[from + 5 % count].key,
        rows[from + 6 % count].key,
        rows[from + 7 % count].key,
    ]
}
pub(crate) fn rows_of(words: &[[u64; ROW]]) -> Vec<Row<'_>> {
    let mut out = Vec::with_capacity(words.len());
    for i in 0..words.len() {
        let mut mu = [0; MU];
        mu.copy_from_slice(&words[i][KEY..]);
        out.push(RowOf { key: &words[i].as_chunks().0[0], mu, tr: [0; TR] })
    }
    out
}
/// Orders by the records, then by their places.
#[inline(always)]
fn ranked(rows: &[RowOf<impl Words>], a: &(u64, u32), b: &(u64, u32)) -> Ordering {
    match a.0.cmp(&b.0) {
        Ordering::Equal => {}
        decided => return decided,
    }
    match rows[a.1 as usize].order(&rows[b.1 as usize]) {
        Ordering::Equal => {}
        decided => return decided,
    }
    a.1.cmp(&b.1)
}
#[inline(always)]
fn sort_by<T>(x: &mut [T], order: impl Fn(&T, &T) -> Ordering) {
    x.sort_unstable_by(order)
}
/// The records in order.
pub(crate) fn sorted<W: Words>(rows: &[RowOf<W>]) -> Vec<RowOf<W>> {
    let (mut by, mut out) = (Vec::with_capacity(rows.len()), Vec::with_capacity(rows.len()));
    for i in 0..rows.len() {
        by.push((rows[i].mu[0], i as u32))
    }
    sort_by(&mut by, |a, b| ranked(rows, a, b));
    for i in 0..by.len() {
        out.push(rows[by[i].1 as usize])
    }
    out
}
