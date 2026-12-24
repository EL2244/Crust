//! The message digest and the message tables (scheme, section 7; outer proof, section 8). A table is valued
//! from its first message, which fills all slots in use, and from the differences of the other messages to
//! it.

use crate::api::Message;
use crate::field::E;
use crate::field::Wide;
use crate::field::eq_at;
use crate::field::eq_table;
use crate::forms::two_layer::Picked;
use crate::header::MODULE_SPARE;
use crate::header::RING_SPARE;
use crate::inner_hash::MSG as RATE;
use crate::inner_hash::Salt;
use crate::inner_hash::iv_salted;
use crate::keccak::permute_four;
use crate::keccak::permute_one;
use crate::layout::Stack;
use crate::padding::padded;
use crate::systems::ED;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::borrow::Borrow;

pub(crate) const WORDS: usize = 27;
type Words = [u64; WORDS];
/// The words of the first block of the hash of a message.
const SHORT: usize = 9;
/// The words of both blocks. One selector word follows them.
const LONG: usize = 26;
/// The longest run that a code can count. An inner proof has fewer slots.
const MOST: u64 = (1 << 16) - 1;

/// A list of messages as its code.
#[derive(Clone, Debug, Default)]
pub(crate) struct MessageList {
    count: usize,
    code: Vec<u64>,
    /// Where the run of each message starts. Empty if the code has one run.
    starts: Vec<usize>,
    /// The most words of a message.
    pub(crate) most: usize,
    /// Whether the lengths differ.
    mixed: bool,
}
impl PartialEq for MessageList {
    fn eq(&self, other: &Self) -> bool {
        (self.count, &self.code) == (other.count, &other.code)
    }
}
impl Eq for MessageList {}
impl MessageList {
    pub(crate) fn new(all: impl Iterator<Item = impl AsRef<Message>>) -> Self {
        let room = all.size_hint().0;
        let mut l = Self::open(room);
        all.for_each(|m| l.add(m.as_ref(), room));
        l.ended()
    }
    pub(crate) fn each(all: &[impl AsRef<Message>]) -> Self {
        Self::new(all.iter())
    }
    /// An empty list, which "add" fills and "ended" closes.
    pub(crate) fn open(room: usize) -> Self {
        Self { count: 0, code: Vec::new(), starts: Vec::with_capacity(room), most: 0, mixed: false }
    }
    #[inline(always)]
    pub(crate) fn add(&mut self, m: &Message, room: usize) {
        self.push(m.mprime().len(), m.words(), room)
    }
    /// The list of "count" equal messages.
    pub(crate) fn one(m: &Message, count: usize) -> Self {
        let mut l = Self::open(1);
        if count > 0 {
            l.add(m, 1);
            l.code[0] += (count as u64).min(MOST) - 1
        }
        l = l.ended();
        l.count = count;
        l
    }
    /// The messages at these places of a list. None if a place lies past its end.
    pub(crate) fn picked(from: &Self, places: &[usize]) -> Option<Self> {
        let mut l = Self::open(places.len());
        for &i in places {
            let start = from.start(i)?;
            l.push(from.run(start).0, &from.code[start + 1..], places.len())
        }
        Some(l.ended())
    }
    /// Appends a message of len bytes. The first call reserves room.
    #[inline(always)]
    fn push(&mut self, len: usize, words: &[u64], room: usize) {
        let (at, n) = (self.code.len(), len.div_ceil(8));
        if at == 0 {
            self.code.reserve(room * (1 + n) + WORDS)
        }
        self.code.push(1 + ((len as u64) << 16));
        if n <= 8 && words.len() >= 8 {
            self.code.extend_from_slice(&words[..8])
        } else if words.len() >= LONG {
            self.code.extend_from_slice(&words[..LONG])
        } else {
            self.code.extend_from_slice(words)
        }
        self.code.truncate(at + 1 + n);
        if !len.is_multiple_of(8) {
            let last = self.code.len() - 1;
            self.code[last] &= (1 << (8 * (len % 8))) - 1
        }
        let seen = self.starts.len();
        if seen > 0 && self.same(self.starts[seen - 1], at, len) {
            let s = self.starts[seen - 1];
            self.code.truncate(at);
            self.code[s] += 1;
            self.starts.push(s)
        } else {
            self.most = self.most.max(n);
            self.mixed = self.mixed || self.code[0] >> 16 != len as u64;
            self.starts.push(at)
        }
    }
    /// Whether the run at s can count one more, and holds the message that starts at "at".
    #[inline(always)]
    fn same(&self, s: usize, at: usize, len: usize) -> bool {
        if self.code[s] >> 16 != len as u64 || self.code[s] & MOST >= MOST {
            return false;
        }
        let (old, new) = (&self.code[s + 1..at], &self.code[at + 1..]);
        for i in 0..old.len().min(new.len()) {
            if old[i] != new[i] {
                return false;
            }
        }
        true
    }
    pub(crate) fn ended(mut self) -> Self {
        self.count = self.starts.len();
        if self.count > 0 && self.starts[self.count - 1] == 0 {
            self.starts = Vec::new()
        }
        self
    }
    /// Where the run of message i starts.
    fn start(&self, i: usize) -> Option<usize> {
        if i >= self.count {
            None
        } else if i < self.starts.len() {
            Some(self.starts[i])
        } else {
            Some(0)
        }
    }
    /// The length and the words of the message of the run that starts here.
    pub(crate) fn run(&self, start: usize) -> (usize, &[u64]) {
        let len = (self.code[start] >> 16) as usize;
        (len, &self.code[start + 1..][..len.div_ceil(8)])
    }
    pub(crate) fn message(&self, i: usize) -> Option<Message> {
        let (len, body) = self.run(self.start(i)?);
        Some(Message::again(len, body))
    }
    /// Whether the list has messages, and each is m.
    pub(crate) fn all_equal(&self, m: &Message) -> bool {
        match self.message(0) {
            Some(first) => self.starts.is_empty() && first == *m,
            None => false,
        }
    }
}

const DIGEST: usize = crate::inner_hash::hw::<ED>();
pub(crate) type Digest = [u64; DIGEST];
/// The tag and the domain of a message digest.
const TAG: u64 = 1;
const MESSAGE_DIGEST: u64 = 0x29;
const ROUNDS: usize = 12;

/// The first call of the hash: the count of the code's words, then its first words.
fn counted_block(code: &[u64]) -> [u64; RATE] {
    let (mut words, n) = ([0; RATE], code.len().min(RATE - 1));
    words[0] = code.len() as u64;
    words[1..1 + n].copy_from_slice(&code[..n]);
    words
}
/// The words of call t, filled with zeros.
#[inline(always)]
fn block(code: &[u64], t: usize) -> [u64; RATE] {
    if t == 0 {
        return counted_block(code);
    }
    let (mut words, from) = ([0; RATE], RATE * t - 1);
    if from + RATE <= code.len() {
        words.copy_from_slice(&code[from..from + RATE])
    } else if from < code.len() {
        words[..code.len() - from].copy_from_slice(&code[from..])
    }
    words
}
/// The first state and the count of calls. The length stands in the first call, so all lists start from one
/// state.
fn started(salt: &Salt, l: &MessageList) -> Option<([u64; 25], usize)> {
    let iv = iv_salted(TAG, MESSAGE_DIGEST, 0, salt).ok()?;
    Some((iv, l.code.len() / RATE + 1))
}
fn digest_one(salt: &Salt, l: &MessageList) -> Option<Digest> {
    let (mut s, calls) = started(salt, l)?;
    for t in 0..calls {
        s[..RATE].copy_from_slice(&block(&l.code, t));
        s[RATE] = 0;
        permute_one(&mut s, ROUNDS)
    }
    let mut d = [0; DIGEST];
    d.copy_from_slice(&s[..DIGEST]);
    Some(d)
}
/// Eight states side by side, word by word.
type States = [[u64; 8]; 25];
#[inline(always)]
fn put(s: &mut States, k: usize, words: &[u64]) {
    for i in 0..words.len() {
        s[i][k] = words[i]
    }
}
fn started_four(salt: &Salt, four: &[impl Borrow<MessageList>]) -> Option<(States, [usize; 4])> {
    let (mut s, mut calls) = ([[0; 8]; 25], [0; 4]);
    for k in 0..four.len() {
        let (iv, n) = started(salt, four[k].borrow())?;
        put(&mut s, k, &iv);
        calls[k] = n
    }
    Some((s, calls))
}
/// Writes block t of each list that has one, and gives the bits of those lists.
#[inline(always)]
fn put_blocks(s: &mut States, four: &[impl Borrow<MessageList>], calls: &[usize; 4], t: usize) -> u8 {
    let mut live = 0;
    for k in 0..four.len() {
        if calls[k] > t {
            put(s, k, &block(&four[k].borrow().code, t));
            live |= 1 << k
        }
    }
    live
}
fn digest_in(s: &States, k: usize) -> Digest {
    let mut d = [0; DIGEST];
    for i in 0..DIGEST {
        d[i] = s[i][k]
    }
    d
}
/// Reads the digest of each list whose last call is t.
#[inline(always)]
fn take_digests(s: &States, calls: &[usize; 4], t: usize, out: &mut [Digest; 4]) {
    for k in 0..4 {
        if calls[k] == t + 1 {
            out[k] = digest_in(s, k)
        }
    }
}
fn digest_four(salt: &Salt, four: &[impl Borrow<MessageList>]) -> Option<[Digest; 4]> {
    let (mut s, calls) = started_four(salt, four)?;
    let mut out = [[0; DIGEST]; 4];
    for t in 0..calls[0].max(calls[1]).max(calls[2]).max(calls[3]) {
        let live = put_blocks(&mut s, four, &calls, t);
        s[RATE] = [0; 8];
        permute_four(&mut s, live, ROUNDS);
        take_digests(&s, &calls, t, &mut out)
    }
    Some(out)
}
/// The message digest of each list, up to four side by side.
pub(crate) fn digests(salt: &Salt, leaves: &[impl Borrow<MessageList>]) -> Option<Vec<Digest>> {
    let (mut out, mut at) = (Vec::with_capacity(leaves.len()), 0);
    while at < leaves.len() {
        let n = (leaves.len() - at).min(4);
        if n == 1 {
            out.push(digest_one(salt, leaves[at].borrow())?)
        } else {
            out.extend_from_slice(&digest_four(salt, &leaves[at..at + n])?[..n])
        }
        at += n
    }
    Some(out)
}

type F = E<ED>;
/// The coordinates of a row point: six for the bit, one selector and 13 for the place.
pub(crate) const ROW: usize = 20;
/// The low coordinates of a slot. A block is the slots that share the others.
pub(crate) const LOW: usize = 6;

/// The weights of a row point: bit b of word i weighs `words[i] bits[b]`.
pub(crate) struct Row {
    pub(crate) bits: Vec<F>,
    pub(crate) words: [F; WORDS],
}
impl Row {
    /// Missing coordinates read as zero.
    fn new(row: &[F]) -> Self {
        let mut r = [F::ZERO; ROW];
        for i in 0..row.len().min(ROW) {
            r[i] = row[i]
        }
        let (c, idx) = (r[6], eq_table(&r[7..13], eq_at(&r[13..], 0)));
        let mut words = [(F::ONE + c) * idx[2]; WORDS];
        for i in 0..LONG {
            words[i] = c * idx[if i < SHORT { 8 + i } else { 32 + i - SHORT }]
        }
        Self { bits: eq_table(&r[..6], F::ONE), words }
    }
    /// The sum of the weights of the set bits.
    #[inline(always)]
    fn word(&self, mut w: u64) -> F {
        let mut s = F::ZERO;
        while w != 0 {
            s += self.bits[w.trailing_zeros() as usize];
            w &= w - 1
        }
        s
    }
    /// The value of one message.
    fn at(&self, words: &Words) -> F {
        let mut sum = Wide::zero();
        for i in 0..WORDS {
            if words[i] != 0 {
                sum.add_mul(self.words[i], self.word(words[i]))
            }
        }
        sum.reduce()
    }
}
/// The value by its definition, for lists of places in a pool of messages.
fn value_placed(
    spare: usize,
    weights: &[F],
    pool: &[Message],
    lists: &[Vec<usize>],
    slot: &[F],
    row: &[F],
) -> F {
    let row = Row::new(row);
    let mut sum = F::ZERO;
    for c in 0..weights.len().min(lists.len()) {
        sum += leaf_placed(spare, weights[c], pool, &lists[c], slot, &row)
    }
    sum
}
/// The part of one inner proof. Its first message also fills the spare slots.
fn leaf_placed(spare: usize, weight: F, pool: &[Message], at: &[usize], slot: &[F], row: &Row) -> F {
    let e = eq_table(slot, weight);
    let slots = if at.is_empty() { 0 } else { e.len().min(spare + at.len()) };
    let mut sum = F::ZERO;
    for j in 0..slots {
        let place = at[j.saturating_sub(spare)];
        sum += e[j] * row.at(pool[place].words())
    }
    sum
}

/// The sum of eq(slot, j) over j < t.
fn below(slot: &[F], t: usize) -> F {
    if slot.len() < usize::BITS as usize && t >> slot.len() != 0 {
        return F::ONE;
    }
    let (mut sum, mut path, mut k) = (F::ZERO, F::ONE, slot.len());
    while k > 0 {
        k -= 1;
        let low = path * (F::ONE + slot[k]);
        if t >> k & 1 == 1 {
            sum += low;
            path += low
        } else {
            path = low
        }
    }
    sum
}
/// An inner proof whose messages differ, with its weight times eq over the high coordinates of the slot.
struct Part {
    list: usize,
    spare: usize,
    high: Vec<F>,
}
// The vector forms read slots in groups of eight, so the first signer starts a group.
const _: () = assert!(RING_SPARE % 8 == 0 && MODULE_SPARE % 8 == 0);
/// The first block that holds a signer.
fn first_block(spare: usize) -> usize {
    spare >> LOW
}
/// The count of blocks up to the last that holds a signer.
fn blocks(spare: usize, list: &MessageList, high: &[F]) -> usize {
    (spare + list.starts.len()).div_ceil(1 << LOW).min(high.len())
}
/// The runs of the signers in block b, and the low index of the first.
#[inline(always)]
fn block_of(spare: usize, list: &MessageList, b: usize) -> (&[usize], usize) {
    let from = spare.saturating_sub(b << LOW);
    let first = (b << LOW) + from - spare;
    (&list.starts[first..(first + (1 << LOW) - from).min(list.starts.len())], from)
}
/// A part with its list, as the vector forms read it.
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
pub(crate) struct Varied<'a> {
    pub(crate) list: &'a MessageList,
    spare: usize,
    high: &'a [F],
}
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
impl Varied<'_> {
    pub(crate) fn blocks(&self) -> impl Iterator<Item = (&[usize], usize, F)> {
        let block = |b| {
            let (runs, from) = block_of(self.spare, self.list, b);
            (runs, from, self.high[b])
        };
        (first_block(self.spare)..blocks(self.spare, self.list, self.high)).map(block)
    }
}
fn widened(slot: &[F]) -> Vec<F> {
    let mut slot = slot.to_vec();
    while slot.len() < LOW {
        slot.push(F::ZERO)
    }
    slot
}
/// The value. "portable" keeps the differences off the vector forms.
fn value_by(
    spare: usize,
    weights: &[F],
    lists: &[impl Borrow<MessageList>],
    slot: &[F],
    row: &[F],
    portable: bool,
) -> F {
    let slot = widened(slot);
    let (row, mut sum, mut parts) = (Row::new(row), F::ZERO, Vec::new());
    for c in 0..weights.len().min(lists.len()) {
        let list = lists[c].borrow();
        if list.count > 0 {
            let (len, body) = list.run(0);
            sum += weights[c] * below(&slot, list.count.saturating_add(spare)) * row.at(&padded(len, body));
            if !list.starts.is_empty() {
                parts.push(Part { list: c, spare, high: eq_table(&slot[LOW..], weights[c]) })
            }
        }
    }
    if parts.is_empty() {
        return sum;
    }
    let low = eq_table(&slot[..LOW], F::ONE);
    let padding = pads(&row, &low, lists, &parts);
    sum + padding
        + if portable { rest_portable(&row, &low, lists, &parts) } else { rest(&row, &low, lists, &parts) }
}
/// The values of the paddings met so far, by length.
type Known = [Option<F>; 8 * LONG];
fn pad_at(row: &Row, known: &mut Known, list: &MessageList, start: usize) -> F {
    let len = list.run(start).0;
    let seen = known[len];
    if let Some(x) = seen {
        return x;
    }
    let x = row.at(&padded(len, &[]));
    known[len] = Some(x);
    x
}
/// The differences of a block's paddings from the first message's.
fn pad_columns(row: &Row, known: &mut Known, list: &MessageList, block: &[usize], first: F) -> Vec<F> {
    let mut columns = Vec::with_capacity(block.len());
    for r in 0..block.len() {
        columns.push(pad_at(row, known, list, block[r]) + first)
    }
    columns
}
fn pads_of(row: &Row, low: &[F], list: &MessageList, part: &Part, known: &mut Known, sum: &mut Wide<ED>) {
    let (first, high) = (pad_at(row, known, list, 0), &part.high);
    for b in first_block(part.spare)..blocks(part.spare, list, high) {
        let (block, from) = block_of(part.spare, list, b);
        let columns = pad_columns(row, known, list, block, first);
        sum.add_mul(high[b], F::dot(&columns, &low[from..from + block.len()]))
    }
}
/// The part of the paddings, which follow from the lengths.
fn pads(row: &Row, low: &[F], lists: &[impl Borrow<MessageList>], parts: &[Part]) -> F {
    let (mut known, mut sum) = ([None; 8 * LONG], Wide::zero());
    for c in 0..parts.len() {
        let list = lists[parts[c].list].borrow();
        if list.mixed {
            pads_of(row, low, list, &parts[c], &mut known, &mut sum)
        }
    }
    sum.reduce()
}
/// The weight of each value of four bits, at each place of a word.
type Table = [[F; 16]; 16];
fn nibble(row: &Row, i: usize, p: usize) -> [F; 16] {
    let mut t = [F::ZERO; 16];
    for b in 0..4 {
        let x = row.words[i] * row.bits[4 * p + b];
        for v in 0..1 << b {
            t[(1 << b) + v] = t[v] + x
        }
    }
    t
}
fn table(row: &Row, i: usize) -> Table {
    let mut t = [[F::ZERO; 16]; 16];
    for p in 0..16 {
        t[p] = nibble(row, i, p)
    }
    t
}
/// Where the words of a message start in its code, and their count.
type Body = (usize, usize);
fn body(list: &MessageList, start: usize) -> Body {
    (start + 1, list.run(start).1.len())
}
#[inline(always)]
fn word(code: &[u64], body: Body, i: usize) -> u64 {
    if i < body.1 { code[body.0 + i] } else { 0 }
}
/// Whether word i of each message is this one.
#[inline(always)]
fn common(code: &[u64], bodies: &[Body], i: usize, first: u64) -> bool {
    for r in 0..bodies.len() {
        if word(code, bodies[r], i) != first {
            return false;
        }
    }
    true
}
#[inline(always)]
fn weighed(t: &Table, w: u64, mut sum: F) -> F {
    for p in 0..16 {
        sum += t[p][(w >> (4 * p) & 15) as usize]
    }
    sum
}
/// Adds the difference of word i to each message's value.
#[inline(always)]
fn add_word(columns: &mut [F; 1 << LOW], t: &Table, code: &[u64], bodies: &[Body], i: usize, first: u64) {
    for r in 0..bodies.len().min(1 << LOW) {
        columns[r] = weighed(t, word(code, bodies[r], i) ^ first, columns[r])
    }
}
fn bodies(list: &MessageList, block: &[usize]) -> Vec<Body> {
    let mut all = Vec::with_capacity(block.len());
    for r in 0..block.len() {
        all.push(body(list, block[r]))
    }
    all
}
/// The tables made so far, by word.
type Tables = Vec<Option<Box<Table>>>;
/// The differences of a block's messages from the first message of their list.
fn columns(row: &Row, tables: &mut Tables, list: &MessageList, block: &[usize]) -> [F; 1 << LOW] {
    let (bodies, mut columns) = (bodies(list, block), [F::ZERO; 1 << LOW]);
    for i in 0..list.most.min(tables.len()) {
        let first = word(&list.code, body(list, 0), i);
        if !common(&list.code, &bodies, i, first) {
            if tables[i].is_none() {
                tables[i] = Some(Box::new(table(row, i)))
            }
            if let Some(t) = &tables[i] {
                add_word(&mut columns, t, &list.code, &bodies, i, first)
            }
        }
    }
    columns
}
fn rest_of(row: &Row, low: &[F], list: &MessageList, part: &Part, tables: &mut Tables, sum: &mut Wide<ED>) {
    let high = &part.high;
    for b in first_block(part.spare)..blocks(part.spare, list, high) {
        let (block, from) = block_of(part.spare, list, b);
        let columns = columns(row, tables, list, block);
        sum.add_mul(high[b], F::dot(&columns[..block.len()], &low[from..from + block.len()]))
    }
}
/// The differences by tables of four bits, a word at a time, so that one table stays in the cache.
fn rest_portable(row: &Row, low: &[F], lists: &[impl Borrow<MessageList>], parts: &[Part]) -> F {
    let (mut tables, mut sum) = (Vec::with_capacity(LONG), Wide::zero());
    for _ in 0..LONG {
        tables.push(None)
    }
    for c in 0..parts.len() {
        rest_of(row, low, lists[parts[c].list].borrow(), &parts[c], &mut tables, &mut sum)
    }
    sum.reduce()
}
/// The differences on the fastest path that the processor has.
fn rest(row: &Row, low: &[F], lists: &[impl Borrow<MessageList>], parts: &[Part]) -> F {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    {
        let leaves: Vec<_> = parts
            .iter()
            .map(|x| Varied { list: lists[x.list].borrow(), spare: x.spare, high: &x.high })
            .collect();
        if let Some(v) = crate::fast::messages::rest(row, low, &leaves)
            .or_else(|| crate::fast::messages_narrow::rest(row, low, &leaves))
            .or_else(|| crate::fast::messages_quarter::rest(row, low, &leaves))
        {
            return v;
        }
    }
    rest_portable(row, low, lists, parts)
}
/// The sum over the lists of the weight times MM at (slot, row).
pub(crate) fn value_with(
    spare: usize,
    weights: &[F],
    lists: &[impl Borrow<MessageList>],
    slot: &[F],
    row: &[F],
) -> F {
    value_by(spare, weights, lists, slot, row, false)
}

/// The number of the table that holds the message tables.
const CODE: usize = 14;
/// The column coordinates that name an inner proof.
const LEAF: usize = 2;
/// x times eq(r, 0).
pub(crate) fn zeros(mut x: F, r: &[F]) -> F {
    for i in 0..r.len() {
        x = x * (F::ONE + r[i])
    }
    x
}
/// The weight of each list: the sum over the inner proofs that name it.
fn weights(of: &[usize], leaf: &[F]) -> Option<[F; 1 << LEAF]> {
    let mut sums = [F::ZERO; 1 << LEAF];
    for c in 0..of.len().min(leaf.len()) {
        if of[c] >= 1 << LEAF {
            return None;
        }
        sums[of[c]] += leaf[c]
    }
    Some(sums)
}
/// The parts of a point: the weights of the lists, the slot point and the row point.
fn table_by<'a>(st: Stack, ln: usize, of: &[usize], p: &'a [F]) -> Option<([F; 1 << LEAF], &'a [F], Vec<F>)> {
    let (cols, rest) = p.split_at_checked(st.mu_max)?;
    let (rows, rest) = rest.split_at_checked(st.m_max)?;
    let (selector, code) = rest.split_at_checked(2)?;
    if code.len() != 4 {
        return None;
    }
    let (leaf, cols) = cols.split_at_checked(LEAF)?;
    let (slot, above) = cols.split_at_checked(ln)?;
    let (rows, higher) = rows.split_at_checked(ROW - 2)?;
    let scale = zeros(zeros(eq_at(code, CODE), above), higher);
    let mut row = rows[..4].to_vec();
    row.extend_from_slice(selector);
    row.extend_from_slice(&rows[4..]);
    Some((weights(of, &eq_table(leaf, scale))?, slot, row))
}
fn named(of: &[usize], lists: usize) -> bool {
    for c in 0..of.len() {
        if of[c] >= lists {
            return false;
        }
    }
    true
}
/// Msg at a point. None if the point lacks a coordinate or a list is missing.
pub(crate) fn table_with(
    spare: usize,
    st: Stack,
    ln: usize,
    lists: &[impl Borrow<MessageList>],
    of: &[usize],
    p: &[F],
) -> Option<F> {
    if of.len() > 1 << LEAF || !named(of, lists.len()) {
        return None;
    }
    let (weights, slot, row) = table_by(st, ln, of, p)?;
    Some(value_with(spare, &weights, lists, slot, &row))
}

/// The label of the point of the test at loading.
const TIE_TAG: &[u8] = b"aggregate/message-point";
const TIE_STACK: Stack = Stack { mu_max: 22, m_max: 21, lty: 4 };
/// Known digests of two fixed lists under a fixed salt.
const TIE_DIGESTS: [Digest; 2] = [
    [
        0x66f5f6e7465002fe,
        0xbb934fa344c912d0,
        0x3f8bf840d06d8ee7,
        0x8dbc99962f479a10,
        0x1922a49be346074f,
        0xdc76b640711fd596,
        0x6ea649bec8190445,
    ],
    [
        0x6cf6127c1486b126,
        0xe5dae4ea041decfc,
        0x6e1b3a8337b56469,
        0x3a2fc733bb152ff8,
        0x592203ed303fddd0,
        0x5ee3f4387645c769,
        0x700af238eaf03be9,
    ],
];
/// Known values of a fixed table, for 16 and for 64 spare slots. Names in TIE and tie belong to the test at
/// loading.
const TIE_VALUE: F = E([0x74fb6d6408cb1f23, 0x43540da43f47610f, 0x6fdb6e774c1fb0f2, 0x244275bc573d2771]);
const TIE_VALUE_64: F = E([0x58f794dc298a2f01, 0x6a78ff74606a31c5, 0x88bfde41796abd84, 0xb2e094692feb9b12]);
const _: () =
    assert!(RING_SPARE == 16 && MODULE_SPARE == 64, "another count of spare slots needs its own known value");
fn known_value(spare: usize) -> Option<F> {
    if spare == 16 {
        Some(TIE_VALUE)
    } else if spare == 64 {
        Some(TIE_VALUE_64)
    } else {
        None
    }
}
/// The bytes 0 to 55, with the low five bits of word 5 cleared.
const TIE_SALT: Salt = [
    0x0706050403020100,
    0x0f0e0d0c0b0a0908,
    0x1716151413121110,
    0x1f1e1d1c1b1a1918,
    0x2726252423222120,
    0x2f2e2d2c2b2a2920,
    0x3736353433323130,
];
/// Four lists of places in a pool of messages.
type Places = [Vec<usize>; 4];
fn tie_bytes() -> [u8; 340] {
    let mut bytes = [0; 340];
    for i in 0..340 {
        bytes[i] = (i + 1 + i / 256) as u8
    }
    bytes
}
/// The message of len bytes whose body starts at "from".
fn counting(bytes: &[u8; 340], from: usize, len: usize) -> Option<Message> {
    Message::new(&[], &bytes[from..from + len - 2]).ok()
}
fn listed(pool: &[Message], at: &[usize]) -> MessageList {
    let mut l = MessageList::open(at.len());
    for i in 0..at.len() {
        l.add(&pool[at[i]], at.len())
    }
    l.ended()
}
fn picked_of(pool: &[Message], at: &[usize]) -> Picked {
    Picked::Own(listed(pool, at))
}
/// Msg of four lists by its definition.
fn table_plain(spare: usize, pool: &[Message], lists: &Places, ln: usize, p: &[F]) -> Option<F> {
    let (w, slot, row) = table_by(TIE_STACK, ln, &[0, 1, 2, 3], p)?;
    Some(value_placed(spare, &w, pool, lists, slot, &row))
}
fn flat(all: &[Digest]) -> Vec<u64> {
    let mut words = Vec::new();
    for i in 0..all.len() {
        words.extend_from_slice(&all[i])
    }
    words
}
fn gives(lists: &[Picked], want: &[Digest]) -> Option<bool> {
    let got = flat(&digests(&TIE_SALT, lists)?);
    Some(got[..] == flat(want)[..])
}
/// Tests the path for one state and, in two orders, the path for four.
fn hashed(pool: &[Message], short: &[usize], long: &[usize]) -> Option<bool> {
    let (x, y) = (TIE_DIGESTS[0], TIE_DIGESTS[1]);
    let mixed =
        [picked_of(pool, short), picked_of(pool, long), picked_of(pool, short), picked_of(pool, long)];
    if !gives(&mixed, &[x, y, x, y])? {
        return Some(false);
    }
    let paired =
        [picked_of(pool, short), picked_of(pool, short), picked_of(pool, long), picked_of(pool, long)];
    if !gives(&paired, &[x, x, y, y])? {
        return Some(false);
    }
    gives(&[picked_of(pool, long)], &[y])
}
fn coordinate(i: u64) -> F {
    if i >= 19 && i < 22 || i >= 40 && i < 43 {
        E([0, 0, 0, 0])
    } else if i == 48 {
        E([1, 0, 0, 0])
    } else {
        E([4 * i + 2, 4 * i + 3, 4 * i + 4, 4 * i + 5])
    }
}
fn tie_point() -> Vec<F> {
    let mut p = Vec::new();
    for i in 0..49usize {
        p.push(coordinate(i as u64))
    }
    p
}
/// The count of messages of the test on a full list, and their lengths in turn.
const MADE: usize = 133;
const LENGTHS: [usize; 7] = [48, 207, 63, 64, 71, 72, 2];
fn made(bytes: &[u8; 340]) -> Option<Vec<Message>> {
    let mut pool = Vec::new();
    for i in 0..MADE {
        pool.push(counting(bytes, i, LENGTHS[i % 7])?)
    }
    Some(pool)
}
/// A full list, in which each length meets each place in a group of eight, with some runs of three.
fn full(indices: usize) -> Vec<usize> {
    let mut at = Vec::new();
    for i in 0..indices {
        let back = if i % 13 < 3 { i % 13 } else { 0 };
        at.push((i - back) % MADE)
    }
    at
}
/// Appends the places of the messages of 48 to "most" bytes.
fn upto(mut at: Vec<usize>, pool: &[Message], most: usize) -> Vec<usize> {
    for i in 0..pool.len() {
        let len = pool[i].mprime().len();
        if len >= 48 && len <= most {
            at.push(i)
        }
    }
    at
}
/// Whether the evaluator that a check uses meets the definition at p.
fn meets(
    spare: usize,
    lists: &[Picked],
    pool: &[Message],
    given: &Places,
    ln: usize,
    p: &[F],
) -> Option<bool> {
    let got = table_with(spare, TIE_STACK, ln, lists, &[0, 1, 2, 3], p)?;
    Some(got == table_plain(spare, pool, given, ln, p)?)
}
fn fixed_pool(bytes: &[u8; 340]) -> Option<[Message; 4]> {
    let a = Message::new(b"ab", b"x").ok()?;
    Some([a, counting(bytes, 0, 71)?, counting(bytes, 0, 72)?, counting(bytes, 0, 207)?])
}
fn fixed_places() -> Places {
    [[0, 0, 1, 0].to_vec(), [2, 3].to_vec(), [1].to_vec(), [3, 0, 0].to_vec()]
}
fn meets_full(spare: usize, bytes: &[u8; 340], ln: usize, p: &[F]) -> Option<bool> {
    let made = made(bytes)?;
    let indices = (1usize << ln).checked_sub(spare)?;
    let given = [full(indices), upto([4].to_vec(), &made, 64), upto(Vec::new(), &made, 48), [1; 77].to_vec()];
    let one = Picked::Own(MessageList::one(&made[1], 77));
    let lists = [picked_of(&made, &given[0]), picked_of(&made, &given[1]), picked_of(&made, &given[2]), one];
    meets(spare, &lists, &made, &given, ln, p)
}
fn meets_fixed(spare: usize, four: &[Message], fixed: &Places, ln: usize, p: &[F]) -> Option<bool> {
    let lists = [
        picked_of(four, &fixed[0]),
        picked_of(four, &fixed[1]),
        picked_of(four, &fixed[2]),
        picked_of(four, &fixed[3]),
    ];
    meets(spare, &lists, four, fixed, ln, p)
}
/// The test at loading: known digests, a known value, and the evaluator against the definition at a point
/// drawn from the key.
pub(crate) fn test_with(spare: usize, key: &[u64], ln: u8) -> Option<()> {
    let bytes = tie_bytes();
    let (four, fixed) = (fixed_pool(&bytes)?, fixed_places());
    let hashed = hashed(&four, &fixed[0], &fixed[1])?;
    let sum = table_plain(spare, &four, &fixed, 8, &tie_point())?;
    let ln = usize::from(ln.min(crate::header::LARGE_LN));
    let point = crate::systems::pinned::table_point::<ED>(key, 49, TIE_TAG);
    if !meets_full(spare, &bytes, ln, &point)? {
        return None;
    }
    let valued = meets_fixed(spare, &four, &fixed, ln, &point)?;
    (hashed && sum == known_value(spare)? && valued).then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Equal messages with one other message of the same length, at each slot in turn, the first of each block among them.
    #[test]
    fn one_other_message_counts_at_each_slot() {
        let bytes = tie_bytes();
        let pool = [0, 1].map(|from| counting(&bytes, from, 48).unwrap());
        let point = crate::systems::pinned::table_point::<ED>(&[7], 49, TIE_TAG);
        for spare in [RING_SPARE, MODULE_SPARE] {
            for other in 0..256 - spare {
                let at: Vec<usize> = (0..256 - spare).map(|i| usize::from(i == other)).collect();
                let given = [at, [0].to_vec(), [1].to_vec(), [0].to_vec()];
                let lists = given.each_ref().map(|at| picked_of(&pool, at));
                assert_eq!(meets(spare, &lists, &pool, &given, 8, &point), Some(true), "{spare} {other}")
            }
        }
    }
}
