//! The digest of a list of records, and its record table (unregistered keys, sections 3 and 4).

use crate::field::Wide;
use crate::field::eq_at;
use crate::field::eq_table;
use crate::forms::any_keys::records::*;
use crate::inner_hash::MSG as RATE;
use crate::inner_hash::Salt;
use crate::inner_hash::iv_salted;
use crate::keccak::overwrite_eight;
use crate::keccak::overwrite_four;
use crate::keccak::permute_one;
use crate::layout::Stack;
use crate::messages::zeros;
use crate::systems::ED;
use alloc::vec;
use alloc::vec::Vec;

pub(crate) const DIGEST: usize = crate::inner_hash::hw::<ED>();
pub(crate) type Digest = [u64; DIGEST];
/// The tag, the domain of a list and the domain of a key's words.
pub(crate) const TAG: u64 = 1;
pub(crate) const LIST: u64 = 0x2a;
pub(crate) const WORDS: u64 = 0x2b;
pub(crate) const ROUNDS: usize = 12;

#[inline(always)]
pub(crate) fn call_at(words: &[u64], t: usize) -> &[u64; RATE] {
    &words.as_chunks().0[t]
}
#[inline(always)]
pub(crate) fn key_calls(k: &[impl Words; 8], t: usize) -> [&[u64; RATE]; 8] {
    [
        call_at(k[0].get(), t),
        call_at(k[1].get(), t),
        call_at(k[2].get(), t),
        call_at(k[3].get(), t),
        call_at(k[4].get(), t),
        call_at(k[5].get(), t),
        call_at(k[6].get(), t),
        call_at(k[7].get(), t),
    ]
}
/// kd of up to eight keys.
pub(crate) fn key_digests(salt: &Salt, keys: [impl Words; 8], count: usize) -> Option<[Digest; 8]> {
    let (iv, mut s, live) = (iv_salted(TAG, WORDS, KEY, salt).ok()?, [[0; 8]; 25], first_states(count));
    for i in 0..25 {
        s[i] = [iv[i]; 8]
    }
    for t in 0..KEY / RATE {
        overwrite_eight(&mut s, key_calls(&keys, t), live, ROUNDS)
    }
    let mut last = [[0; RATE]; 8];
    for k in 0..8 {
        last[k][..KEY % RATE].copy_from_slice(&keys[k].get()[KEY - KEY % RATE..])
    }
    overwrite_eight(&mut s, each(&last), live, ROUNDS);
    let mut out = [[0; DIGEST]; 8];
    for k in 0..8 {
        out[k] = first_words(&s, k)
    }
    Some(out)
}
/// The records at these places. None if one lies past the end.
pub(crate) fn picked<W: Words>(rows: &[RowOf<W>], leaf: &[u32]) -> Option<Vec<RowOf<W>>> {
    let mut out = Vec::with_capacity(leaf.len());
    for r in 0..leaf.len() {
        out.push(*rows.get(leaf[r] as usize)?)
    }
    Some(out)
}
/// Writes kd and mu of up to eight records.
pub(crate) fn put_pairs(words: &mut [u64], digests: &[Digest; 8], rows: &[RowOf<impl Words>]) {
    for r in 0..rows.len() {
        let at = (DIGEST + MU) * r;
        words[at..at + DIGEST].copy_from_slice(&digests[r]);
        words[at + DIGEST..at + DIGEST + MU].copy_from_slice(&rows[r].mu)
    }
}
/// The first state of a list's hash, and the words of its calls.
pub(crate) fn started(
    salt: &Salt,
    rows: &[RowOf<impl Words>],
    leaf: &[u32],
) -> Option<([u64; 25], Vec<u64>)> {
    let len = (DIGEST + MU) * leaf.len();
    let mut words = vec![0; RATE * (len / RATE + 1)];
    words[0] = len as u64;
    let (own, mut from) = (picked(rows, leaf)?, 0);
    while from < own.len() {
        let count = (own.len() - from).min(8);
        let digests = key_digests(salt, eight_keys(&own, from, count), count)?;
        put_pairs(&mut words[1 + (DIGEST + MU) * from..], &digests, &own[from..from + count]);
        from += count
    }
    Some((iv_salted(TAG, LIST, 0, salt).ok()?, words))
}
pub(crate) fn digest_one(salt: &Salt, rows: &[RowOf<impl Words>], leaf: &[u32]) -> Option<Digest> {
    let (mut s, words) = started(salt, rows, leaf)?;
    for t in 0..words.len() / RATE {
        s[..RATE].copy_from_slice(call_at(&words, t));
        s[RATE] = 0;
        permute_one(&mut s, ROUNDS)
    }
    let mut d = [0; DIGEST];
    d.copy_from_slice(&s[..DIGEST]);
    Some(d)
}
pub(crate) type Calls = [Vec<u64>; LEAVES];
pub(crate) fn started_four(
    salts: &[Salt],
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
) -> Option<(States, Calls)> {
    let (mut s, mut calls) = ([[0; 8]; 25], [Vec::new(), Vec::new(), Vec::new(), Vec::new()]);
    for k in 0..leaves.len() {
        let (iv, words) = started(&salts[k], rows, leaves[k].as_ref())?;
        put(&mut s, k, &iv);
        calls[k] = words
    }
    Some((s, calls))
}
#[inline(always)]
pub(crate) fn call_or<'a>(words: &'a [u64], t: usize, none: &'a [u64; RATE]) -> &'a [u64; RATE] {
    if t < words.len() / RATE { call_at(words, t) } else { none }
}
/// Runs call t of each list that has one.
#[inline(always)]
pub(crate) fn run_four(s: &mut States, calls: &Calls, t: usize) {
    let (mut live, none) = (0, [0; RATE]);
    for k in 0..LEAVES {
        live |= u8::from(calls[k].len() / RATE > t) << k
    }
    let words = [
        call_or(&calls[0], t, &none),
        call_or(&calls[1], t, &none),
        call_or(&calls[2], t, &none),
        call_or(&calls[3], t, &none),
    ];
    overwrite_four(s, words, live, ROUNDS)
}
#[inline(always)]
pub(crate) fn take_digests(s: &States, calls: &Calls, t: usize, out: &mut [Digest]) {
    for k in 0..out.len() {
        if calls[k].len() / RATE == t + 1 {
            out[k] = first_words(s, k);
        }
    }
}
pub(crate) fn digest_four(
    salts: &[Salt],
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
) -> Option<Vec<Digest>> {
    let (mut s, calls) = started_four(salts, rows, leaves)?;
    let mut out = vec![[0; DIGEST]; leaves.len()];
    for t in 0..calls[0].len().max(calls[1].len()).max(calls[2].len()).max(calls[3].len()) / RATE {
        run_four(&mut s, &calls, t);
        take_digests(&s, &calls, t, &mut out)
    }
    Some(out)
}
pub(crate) fn all_held(leaves: &[impl AsRef<[u32]>]) -> bool {
    for c in 0..leaves.len() {
        if leaves[c].as_ref().len() > HELD {
            return false;
        }
    }
    true
}
/// md of one to four lists, each under its own salt.
pub(crate) fn digests(
    salts: &[Salt],
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
) -> Option<Vec<Digest>> {
    if leaves.len() > LEAVES || salts.len() != leaves.len() || !all_held(leaves) {
        return None;
    }
    if leaves.len() == 1 {
        Some(vec![digest_one(&salts[0], rows, leaves[0].as_ref())?; 1])
    } else {
        digest_four(salts, rows, leaves)
    }
}

/// The coordinates of an address.
pub(crate) const ADDR: usize = 13;
/// The blocks that expand a polynomial, and the steps of rho, of D and of mu.
pub(crate) const POLYS: usize = 30;
pub(crate) const RHO_AT: usize = 120;
pub(crate) const INDEX_AT: usize = 124;
pub(crate) const MU_AT: usize = 112;
/// D_b.
pub(crate) const fn index_word(b: usize) -> u64 {
    let (k, y) = (b & 7, b >> 3);
    (if k < 6 { y + 256 * k } else { 4 + 256 * (k - 6 + 2 * y) }) as u64
}
/// The step and the block of word e of group g.
pub(crate) const fn plane_at(g: usize, e: usize) -> (usize, usize) {
    (if e < 4 { 92 + e } else { 115 + e }, g / 4 + 8 * (g % 4))
}
/// The weight of each word of a record at an address point, and the value that all records share.
pub(crate) struct Weights {
    pub(crate) words: [F; ROW],
    alike: F,
}
impl Weights {
    fn new(at: &[F; ADDR]) -> Self {
        let step = eq_table(&at[..7], F::ONE);
        let (low, high) = (eq_table(&at[7..12], F::ONE + at[12]), eq_table(&at[7..12], at[12]));
        let (mut words, mut all, mut index) = ([F::ZERO; ROW], F::ZERO, Wide::zero());
        for b in 0..POLYS {
            all += low[b];
            index.add_mul_k(low[b], index_word(b))
        }
        for i in 0..4 {
            words[i] = all * step[RHO_AT + i]
        }
        for x in 0..GROUPS * PLANES {
            let (t, b) = plane_at(x / PLANES, x % PLANES);
            words[4 + x] = high[b] * step[t]
        }
        for i in 0..MU {
            words[KEY + i] = high[31] * step[MU_AT + i]
        }
        Self { words, alike: index.reduce() * step[INDEX_AT] }
    }
}
/// The sum over the records of their weight times their value.
pub(crate) fn sum_portable(w: &Weights, rows: &[RowOf<impl Words>], of_row: &[F]) -> F {
    let mut sum = Wide::zero();
    for i in 0..rows.len().min(of_row.len()) {
        sum.add_mul(
            of_row[i],
            F::dot_k(&w.words[..KEY], rows[i].key.get()) + F::dot_k(&w.words[KEY..], &rows[i].mu),
        )
    }
    sum.reduce()
}
/// The same, on the fastest path that the processor has.
pub(crate) fn sum(w: &Weights, rows: &[RowOf<impl Words>], of_row: &[F]) -> F {
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    if let Some(v) =
        crate::fast::keys::sum(w, rows, of_row).or_else(|| crate::fast::keys_narrow::sum(w, rows, of_row))
    {
        return v;
    }
    sum_portable(w, rows, of_row)
}
pub(crate) fn add_leaf(out: &mut [F], leaf: &[u32], weight: F, e: &[F]) -> bool {
    for r in 0..leaf.len() {
        let i = leaf[r] as usize;
        if i >= out.len() || SPARE + r >= e.len() {
            return false;
        }
        out[i] += weight * e[SPARE + r]
    }
    true
}
/// The weight of each record: the sum over the lists that hold it.
pub(crate) fn of_rows(
    count: usize,
    leaves: &[impl AsRef<[u32]>],
    of_leaf: &[F],
    slot: &[F],
) -> Option<Vec<F>> {
    let (e, mut out) = (eq_table(slot, F::ONE), vec![F::ZERO; count]);
    for c in 0..leaves.len().min(of_leaf.len()) {
        if !add_leaf(&mut out, leaves[c].as_ref(), of_leaf[c], &e) {
            return None;
        }
    }
    Some(out)
}
pub(crate) fn total(x: &[F]) -> F {
    let mut sum = F::ZERO;
    for i in 0..x.len() {
        sum += x[i]
    }
    sum
}
/// The weighted sum of the record tables at (slot, at).
pub(crate) fn value(
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
    of_leaf: &[F],
    slot: &[F],
    at: &[F; ADDR],
) -> Option<F> {
    if slot.len() > LN {
        return None;
    }
    let (w, of_row) = (Weights::new(at), of_rows(rows.len(), leaves, of_leaf, slot)?);
    Some(sum(&w, rows, &of_row) + w.alike * total(&of_row))
}
/// RT of one list at the point of repeated squares of z.
pub(crate) fn value_at(rows: &[RowOf<impl Words>], ln: usize, z: F) -> Option<F> {
    let (mut p, mut all) = (vec![z; ADDR + ln], Vec::with_capacity(rows.len()));
    for i in 1..p.len() {
        p[i] = p[i - 1] * p[i - 1]
    }
    for i in 0..rows.len() {
        all.push(i as u32)
    }
    let (at, slot) = p.split_first_chunk()?;
    value(rows, &[all], &[F::ONE], slot, at)
}
pub(crate) fn add_seed(s: &mut Wide<ED>, e: &[F], key: &[u64; KEY], b: usize) {
    for i in 0..4 {
        s.add_mul_k(e[(b << 7) + RHO_AT + i], key[i])
    }
    s.add_mul_k(e[(b << 7) + INDEX_AT], index_word(b))
}
pub(crate) fn lane31(e: &[F], t: usize, b: usize) -> F {
    e[(1 << 12) + (b << 7) + t]
}
/// The value of a record by its definition.
pub(crate) fn own_plain(e: &[F], key: &[u64; KEY], mu: &[u64; MU]) -> F {
    let mut s = Wide::zero();
    for b in 0..POLYS {
        add_seed(&mut s, e, key, b)
    }
    for x in 0..GROUPS * PLANES {
        let (t, b) = plane_at(x / PLANES, x % PLANES);
        s.add_mul_k(lane31(e, t, b), key[4 + x])
    }
    for i in 0..MU {
        s.add_mul_k(lane31(e, MU_AT + i, 31), mu[i])
    }
    s.reduce()
}
pub(crate) fn leaf_plain(mut total: F, own: &[F], leaf: &[u32], weight: F, slot: &[F]) -> F {
    for r in 0..leaf.len() {
        total += weight * eq_at(slot, SPARE + r) * own[leaf[r] as usize]
    }
    total
}
/// "value" by its definition.
pub(crate) fn value_plain(
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
    of_leaf: &[F],
    slot: &[F],
    at: &[F; ADDR],
) -> F {
    let (e, mut own, mut total) = (eq_table(at, F::ONE), Vec::with_capacity(rows.len()), F::ZERO);
    for i in 0..rows.len() {
        own.push(own_plain(&e, rows[i].key.get(), &rows[i].mu))
    }
    for c in 0..leaves.len().min(of_leaf.len()) {
        total = leaf_plain(total, &own, leaves[c].as_ref(), of_leaf[c], slot)
    }
    total
}

/// A place in a stack at which the test at loading reads the tables of four lists.
pub(crate) const CODE: usize = 14;
pub(crate) const LEAF: usize = 2;
/// The weights of the lists, the slot point and the address point.
pub(crate) fn parts(st: Stack, ln: usize, p: &[F]) -> Option<(Vec<F>, &[F], &[F; ADDR])> {
    let (cols, rest) = p.split_at_checked(st.mu_max)?;
    let (rows, rest) = rest.split_at_checked(st.m_max)?;
    let (selector, code) = rest.split_at_checked(2)?;
    if code.len() != 4 {
        return None;
    }
    let (leaf, cols) = cols.split_at_checked(LEAF)?;
    let (slot, above) = cols.split_at_checked(ln.min(LN))?;
    let (at, higher) = rows.split_first_chunk()?;
    Some((eq_table(leaf, zeros(zeros(zeros(eq_at(code, CODE), above), higher), selector)), slot, at))
}
pub(crate) fn table_at(
    st: Stack,
    ln: usize,
    rows: &[RowOf<impl Words>],
    leaves: &[impl AsRef<[u32]>],
    p: &[F],
) -> Option<F> {
    let (of_leaf, slot, at) = parts(st, ln, p)?;
    if leaves.len() > LEAVES { None } else { value(rows, leaves, &of_leaf, slot, at) }
}
