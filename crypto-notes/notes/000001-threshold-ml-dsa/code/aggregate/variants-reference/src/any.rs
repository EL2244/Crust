//! VerifyAny, for unregistered keys (any 2, 3, 4, 6 and 7).
use crate::inner_hash::{Seven, cleared, hash, hash_counted};
use crate::message::has_form;
use crate::outer::outer_verify;
use crate::register::hashed_salt;
use crate::system::{ANY, pinned, system};
use crate::tables::{Tied, held};
use crate::{ACCUMULATOR, ACCUMULATOR_WORDS, Accumulator, Checked, Refusal, SYSTEM_BYTE};
use crate::{ensure, set_bits, statement};
use shared::binary::{E, E4, K, eq_table, squares};
use shared::hash::{NO_KEY, Output, counted};
use shared::mldsa::{KEY_BYTES, h, t1};
use shared::{Checks, words_of};

/// A key, and the string M'.
pub type Entry<'a> = (&'a [u8], &'a [u8]);

/// The record of an entry, with tr. The order of the fields is the order of records.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Record {
    /// mu.
    pub mu: Vec<u64>,
    /// The 244 words of the key.
    pub key: Vec<u64>,
    tr: [u8; 64],
}

/// The records of entries whose keys have 1,952 bytes, sorted.
pub fn records(entries: &[Entry]) -> Vec<Record> {
    let record = |&(pk, message): &Entry| {
        let (mut key, tr) = (words_of(&pk[..32]), h::<64>(&[pk]));
        for poly in (0..6).map(|k| t1(pk, k)) {
            let plane =
                |at: usize| (0..64).map(|u| (poly[64 * (at / 10) + u] >> (at % 10) & 1) << u).sum::<u64>();
            key.extend((0..40).map(plane));
        }
        Record { mu: words_of(&h::<64>(&[&tr, message])), key, tr }
    };
    let mut all: Vec<Record> = entries.iter().map(record).collect();
    all.sort();
    all
}

/// salt_c of a list.
pub fn salt(list: &[Record]) -> Seven {
    hashed_salt(ANY, &list.iter().map(|r| r.tr).collect::<Vec<_>>())
}

/// kd of a record, under cleared(salt_c).
pub fn kd(salt: &Seven, record: &Record) -> Seven {
    hash(salt, &record.key, 0x2b, 1)
}

/// md of a list, under cleared(salt_c).
pub fn md(salt: &Seven, list: &[Record]) -> Seven {
    let words: Vec<u64> = list.iter().flat_map(|r| [&kd(salt, r)[..], &r.mu].concat()).collect();
    hash_counted(salt, &words, 0x2a, 1)
}

/// id.
pub fn identifier(salts: &[Seven]) -> Output {
    counted("aggregate/any-id", &NO_KEY, salts.as_flattened())
}

/// Pv = RT(cs', cw') at the point u'.
pub fn pv(u: E4, nu: usize, list: &[Record]) -> E4 {
    let point = squares(u, 13 + nu);
    let (at, slots) = (eq_table(&point[..13]), eq_table(&point[13..]));
    // The weights of the words of a record, and the sum over D_b.
    let (mut key, mut fixed) = (vec![E::ZERO; 244], E::ZERO);
    for b in 0..32 {
        let (k, y) = (b % 8, b / 8);
        if b < 30 {
            let (r, c) = if k < 6 { (k, y) } else { (k - 6 + 2 * y, 4) };
            fixed += at[124 + 128 * b].scale(K((c + 256 * r) as u64));
            (0..4).for_each(|i| key[i] += at[120 + i + 128 * b]);
        }
        for e in (0..10).filter(|_| k < 6) {
            key[4 + 40 * k + 10 * y + e] = at[if e < 4 { 92 + e } else { 115 + e } + 128 * b + 4096];
        }
    }
    let weights = [&key[..], &at[112 + 128 * 31 + 4096..][..8]].concat();
    let row = |r: &Record| r.key.iter().chain(&r.mu).zip(&weights).map(|(&w, e)| e.scale(K(w))).sum::<E4>();
    list.iter().zip(&slots[16..]).map(|(r, &slot)| slot * (fixed + row(r))).sum()
}

/// VerifyAny(entries, bytes). A string in neither form, which no entry can hold, is refused Unsupported.
pub fn verify(lists: &[Tied], entries: &[Entry], bytes: &[u8], checks: &mut Checks) -> Checked<()> {
    ensure(entries.iter().all(|e| e.0.len() == KEY_BYTES), Refusal::KeyLength)?;
    let (ne, blocks) = (entries.len(), entries.iter().map(|e| 16 + (64 + e.1.len()) / 136).sum::<usize>());
    let formed = entries.iter().all(|e| has_form(e.1));
    ensure(formed && (1..=4032).contains(&ne) && blocks <= 1 << 17, Refusal::Unsupported)?;
    // Steps 2 to 6.
    let bw = ne.div_ceil(8);
    ensure(!bytes.is_empty() && bytes.len() <= 84_321 + 4 * bw, Refusal::Length)?;
    let s = system(ANY, Some(bytes[0]), None).ok_or(Refusal::Proof(SYSTEM_BYTE))?;
    let (nu, k) = (s.class[1], s.k);
    let (bitmaps, rest) = bytes[1..].split_at_checked(k * bw).ok_or(Refusal::Length)?;
    ensure(rest.len().is_multiple_of(8), Refusal::Length)?;
    let sets: Vec<Vec<usize>> = bitmaps.chunks(bw).map(|b| set_bits(b, ne)).collect::<Checked<_>>()?;
    ensure(sets.iter().all(|set| set.len() <= (1 << nu) - 16), Refusal::Bitmap)?;
    ensure((0..ne).all(|i| sets.iter().any(|set| set.binary_search(&i).is_ok())), Refusal::Cover)?;
    let (words, cz) = (words_of(rest), if nu == 10 { 21 } else { 20 });
    let (sent, proof) = words.split_at_checked(4 * (k + cz + 24)).ok_or(Refusal::Proof(ACCUMULATOR_WORDS))?;
    let terms = held(lists, &s)?;
    // Steps 7 and 8.
    let sorted = records(entries);
    let listed: Vec<Vec<Record>> =
        sets.iter().map(|set| set.iter().map(|&i| sorted[i].clone()).collect()).collect();
    let salts: Vec<Seven> = listed.iter().map(|list| salt(list)).collect();
    let id = identifier(&salts);
    let accumulator = Accumulator::with_fixed(&sent[4 * k..], [s.stack[0], s.stack[1]], cz);
    let mut stmt = statement(&s.key(), &pinned(&format!("nu = {nu}:")), &cleared(&id), &accumulator);
    for ((list, salt), u) in listed.iter().zip(&salts).zip(sent.chunks(4)) {
        let salt = cleared(salt);
        stmt.push(16 + list.len() as u64);
        stmt.extend([&md(&salt, list)[..], &salt, u, &pv(E::from_words(u), nu, list).words()].concat());
    }
    // Step 9.
    outer_verify(&s, terms, (&id, &stmt), proof, checks)?;
    Ok(checks.require(terms.tab(&accumulator.point) == accumulator.value, ACCUMULATOR)?)
}
