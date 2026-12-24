//! The test at loading: the fast paths against the definitions and against known values. Names in TIE and
//! tie belong to it.

use crate::api::any_keys::Message;
use crate::field::E;
use crate::field::eq_at;
use crate::forms::any_keys::records::table::*;
use crate::forms::any_keys::records::*;
use crate::inner_hash::Salt;
use crate::layout::Stack;
use crate::register::PK_BYTES;
use crate::systems::ED;
use alloc::vec::Vec;

const TIE_TAG: &[u8] = b"aggregate/key-point";
const POINT_TAG: &[u8] = b"aggregate/record-point";
const TIE_STACK: Stack = Stack { mu_max: 22, m_max: 21, lty: 4 };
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
/// Known digests of four lists, each folded to one word, and a known value of their table.
const TIE_DIGESTS: [u64; LEAVES] =
    [0x05b6b5d7516158d8, 0x1d06dfd857299ba7, 0x47fef096dede7f0b, 0xb113b0d8afcc5e00];
const TIE_VALUE: F = E([0x21e2beb01170f9f2, 0x35070675832e61f5, 0xa94e175b0efb3d7c, 0xbdfcd58c9d88989e]);
/// The count of keys of the test.
const TIE_KEYS: usize = 11;
type Leaves = [Vec<u32>; LEAVES];
fn tie_leaves() -> Leaves {
    [[0, 1, 2, 3, 4, 5, 6, 7, 8].to_vec(), [3, 9].to_vec(), [10].to_vec(), [2, 4, 6, 8, 10].to_vec()]
}
fn bytes_of(words: &[u64]) -> [u8; PK_BYTES] {
    let mut key = [0; PK_BYTES];
    for j in 0..KEY {
        key[8 * j..8 * j + 8].copy_from_slice(&words[j].to_le_bytes())
    }
    key
}
fn tie_key(i: usize) -> [u8; PK_BYTES] {
    bytes_of(&crate::systems::pinned::drawn_words(&[i as u64], TIE_TAG, KEY))
}
fn folded(d: &[u64]) -> u64 {
    let mut x = 0u64;
    for i in 0..d.len() {
        x = x.rotate_left(9) ^ d[i]
    }
    x
}
/// Known digests of four full lists, for each class.
const TIE_FULL: [(usize, u64); 3] =
    [(6, 0x5aec0b900c50792d), (8, 0x129e154672702358), (10, 0x1250dff7b3bff9b9)];
/// A record whose words all differ and are not zero.
fn full_row(i: usize) -> [u64; ROW] {
    let mut row = [0; ROW];
    for j in 0..ROW {
        row[j] = ((ROW * i + j) as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }
    row
}
fn full_rows(most: usize) -> Vec<[u64; ROW]> {
    let mut words = Vec::with_capacity(most);
    for i in 0..most {
        words.push(full_row(i))
    }
    words
}
/// All records from 7 c on, round the list.
fn full_leaf(most: usize, c: usize) -> Vec<u32> {
    let mut places = Vec::with_capacity(most);
    for r in 0..most {
        places.push(((r + 7 * c) % most) as u32)
    }
    places
}
/// The digest of each list, hashed alone.
fn alone(rows: &[RowOf<impl Words>], leaves: &Leaves) -> Option<Vec<Digest>> {
    let mut out = Vec::new();
    for c in 0..LEAVES {
        out.extend_from_slice(&digests(&[TIE_SALT; 1], rows, &leaves[c..c + 1])?)
    }
    Some(out)
}
/// The digests of full lists on both paths, and the evaluator against the definition.
fn tie_full(st: Stack, ln: usize, p: &[F]) -> Option<([u64; 2], bool)> {
    let most = (1usize << ln.min(LN)).checked_sub(SPARE)?;
    if most == 0 {
        return None;
    }
    let (words, leaves) =
        (full_rows(most), [full_leaf(most, 0), full_leaf(most, 1), full_leaf(most, 2), full_leaf(most, 3)]);
    let rows = rows_of(&words);
    let alone = alone(&rows, &leaves)?;
    let (of_leaf, slot, at) = parts(st, ln, p)?;
    let got = table_at(st, ln, &rows, &leaves, p)?;
    let both =
        [folded(digests(&[TIE_SALT; LEAVES], &rows, &leaves)?.as_flattened()), folded(alone.as_flattened())];
    Some((both, got == value_plain(&rows, &leaves, &of_leaf, slot, at)))
}
fn folded_four(d: &[Digest]) -> [u64; LEAVES] {
    [folded(&d[0]), folded(&d[1]), folded(&d[2]), folded(&d[3])]
}
fn tie_point() -> Vec<F> {
    let mut p = Vec::new();
    for i in 0..49usize {
        let x = 4 * i as u64;
        p.push(E([x + 2, x + 3, x + 4, x + 5]))
    }
    p
}
fn tie_known(rows: &[RowOf<impl Words>]) -> Option<([[u64; LEAVES]; 2], F)> {
    let (leaves, fixed) = (tie_leaves(), tie_point());
    let first =
        [folded_four(&digests(&[TIE_SALT; LEAVES], rows, &leaves)?), folded_four(&alone(rows, &leaves)?)];
    let (of_leaf, slot, at) = parts(TIE_STACK, 8, &fixed)?;
    Some((first, value_plain(rows, &leaves, &of_leaf, slot, at)))
}
/// Whether a key's words of t1 meet their definition. The four words of rho are not tested here.
fn planes_hold(bytes: &[u8; PK_BYTES], key: &Key) -> bool {
    let (mut plain, got) = ([0; KEY], key.words);
    plain[..4].copy_from_slice(&got[..4]);
    planes_plain(bytes, &mut plain);
    got == plain
}
fn tie_keys() -> Option<Vec<Key>> {
    let mut bytes = Vec::new();
    for i in 0..TIE_KEYS {
        bytes.push(tie_key(i))
    }
    let keys = Key::many(&bytes).ok()?;
    for i in 0..TIE_KEYS {
        if !planes_hold(&bytes[i], &keys[i]) {
            return None;
        }
    }
    Some(keys)
}
fn tie_texts() -> Vec<Message> {
    let (mut text, mut out) = ([0; 310], Vec::new());
    for i in 0..310 {
        text[i] = i as u8
    }
    for i in 0..TIE_KEYS {
        out.push(Message::raw(&text[..31 * i]))
    }
    out
}
fn tie_rows(k: &[Key]) -> Vec<Row<'_>> {
    let m = tie_texts();
    let entries: [_; TIE_KEYS] = [
        (&k[0], &m[0]),
        (&k[1], &m[1]),
        (&k[2], &m[2]),
        (&k[3], &m[3]),
        (&k[4], &m[4]),
        (&k[5], &m[5]),
        (&k[6], &m[6]),
        (&k[7], &m[7]),
        (&k[8], &m[8]),
        (&k[9], &m[9]),
        (&k[10], &m[10]),
    ];
    sorted(&rows(&entries))
}
/// The places of the raised words, in the order of their records.
const RISING: [usize; 7] = [ROW, KEY - 1, 4, 3, 0, ROW - 1, KEY + 1];
fn raised(x: usize) -> [u64; ROW] {
    let mut row = [5; ROW];
    if x < ROW {
        row[x] = 6
    }
    row
}
fn rise(rows: &[RowOf<impl Words>]) -> bool {
    if rows.len() != RISING.len() {
        return false;
    }
    for i in 0..rows.len() {
        if rows[i].words() != raised(RISING[i]) {
            return false;
        }
    }
    true
}
/// Whether records that share the first word of mu take their order.
fn tie_order() -> Option<bool> {
    let r = RISING;
    let given =
        [raised(r[4]), raised(r[6]), raised(r[1]), raised(r[3]), raised(r[0]), raised(r[5]), raised(r[2])];
    Some(rise(&sorted(&rows_of(&given))))
}
fn weighs(ln: usize, of_leaf: &[F], slot: &[F], at: &[F], cols: &[F], rows: &[F], high: &[F]) -> bool {
    for c in 0..LEAVES {
        let (s, a) = ((1 << ln) - 1 - 5 * c, (1 << ADDR) - 1 - 1_000 * c);
        if of_leaf[c] * eq_at(slot, s) * eq_at(at, a)
            != eq_at(cols, c + (s << LEAF)) * eq_at(rows, a) * eq_at(high, CODE << 2)
        {
            return false;
        }
    }
    true
}
/// Whether the parts of p weigh an entry as eq over the whole point does.
fn tie_parts(st: Stack, ln: usize, p: &[F]) -> Option<bool> {
    let (of_leaf, slot, at) = parts(st, ln, p)?;
    let (cols, rest) = p.split_at_checked(st.mu_max)?;
    let (rows, high) = rest.split_at_checked(st.m_max)?;
    Some(weighs(ln, &of_leaf, slot, at, cols, rows, high))
}
fn full_known(ln: usize, full: &[u64; 2]) -> bool {
    for i in 0..TIE_FULL.len() {
        let (size, word) = TIE_FULL[i];
        if size == ln && full[0] == word && full[1] == word {
            return true;
        }
    }
    false
}
/// Whether the call that a check uses meets the definition at the squares of z.
fn tie_squares(rows: &[RowOf<impl Words>], ln: usize, z: F) -> Option<bool> {
    let mut p = alloc::vec![z];
    for i in 1..ADDR + ln {
        p.push(p[i - 1] * p[i - 1])
    }
    let (at, slot) = p.split_first_chunk()?;
    let all: Vec<u32> = (0..rows.len() as u32).collect();
    Some(value_at(rows, ln, z)? == value_plain(rows, &[all], &[F::ONE], slot, at))
}
/// The whole test for inner proofs of 2^ln slots.
pub(crate) fn test(key: &[u64], ln: usize, st: Stack) -> Option<()> {
    let keys = tie_keys()?;
    let (rows, leaves) = (tie_rows(&keys), tie_leaves());
    let ([a, b], known) = tie_known(&rows)?;
    let digests = [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]];
    let p = crate::systems::pinned::table_point::<ED>(key, st.mu_max + st.m_max + 2 + st.lty, POINT_TAG);
    let (of_leaf, slot, at) = parts(st, ln, &p)?;
    let got = table_at(st, ln, &rows, &leaves, &p)?;
    let valued = got == value_plain(&rows, &leaves, &of_leaf, slot, at) && tie_squares(&rows, ln, p[0])?;
    let (full, full_valued) = tie_full(st, ln, &p)?;
    let hashed =
        digests[..LEAVES] == TIE_DIGESTS[..] && digests[LEAVES..] == TIE_DIGESTS[..] && full_known(ln, &full);
    (hashed && known == TIE_VALUE && valued && full_valued && tie_order()? && tie_parts(st, ln, &p)?)
        .then_some(())
}
