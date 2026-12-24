//! The inner proof: CheckInner (scheme, section 10), and the inner verifier from its start (inner proof, section 4).
pub mod arithmetic;
pub mod boolean;
pub mod claims;
pub mod link;
pub mod opening;
pub mod ring;
pub mod rounds;

use crate::constants::{DOM_DESCRIPTOR, DOM_SHARDS, Inner, TAG_INNER, inner, system};
use crate::field::{E4, Field, eq_table};
use crate::inner_hash::{SaltWords, Transcript, hash};
use crate::message::{PairList, is_pair_list};
use crate::oracle::file_digest;
use crate::register::Header;
use crate::tables::{TermList, Tied, load};
use crate::{Refusal, message, words_of};
use claims::Leaving;
use link::Plane;
use opening::Claim;
use rounds::{Checked, Run, require};

/// The number of digest words.
const DIGEST_WORDS: usize = 10_272;

/// The data of a class that the circuit crate generates (section 1), apart from vk. Only load makes it.
pub struct Tables {
    /// The class.
    nu: u32,
    /// Kw: for each half, the words offset, word, offset, word, and so on.
    kw: [Vec<u64>; 2],
    /// clear_at: the offset of each clear item.
    clear_at: Vec<u64>,
    /// Tables 8 to 13 of a term list of the class.
    terms: TermList,
}

impl Tables {
    /// Tests the term list against a system's key and the three files against their digests (section 12), and drops
    /// the tables that no claim of an inner proof weighs.
    pub fn load(kw0: &[u8], kw1: &[u8], clear_at: &[u8], term_list: &[u8]) -> Option<Tables> {
        let Tied { serves, mut terms } = load(term_list)?;
        let nu = system(serves[0])?.class.nu;
        if [file_digest(kw0), file_digest(kw1), file_digest(clear_at)] != inner(nu)?.files {
            return None;
        }
        terms.terms.retain(|t| t.tab >= 8 && t.tab <= 13);
        let mut used = vec![false; terms.templates.len()];
        for t in &terms.terms {
            used[t.template] = true;
        }
        for i in 0..used.len() {
            if !used[i] {
                terms.templates[i].entries.clear();
            }
        }
        Some(Tables { nu, kw: [words_of(kw0), words_of(kw1)], clear_at: words_of(clear_at), terms })
    }
}

/// The statement of an inner proof (scheme, section 6), with its messages named as in section 7.
pub struct Statement<'a> {
    /// The shard's commitment.
    pub com: &'a [u64],
    /// The bitmap, 2^nu bits.
    pub bitmap: &'a [u64],
    /// The messages of the set offsets, in rising order.
    pub messages: &'a [&'a [u8]],
    /// The digest words.
    pub digest: &'a [u64],
}

/// CLEAR of each half (R8): the clear items at clear_at, Kw's words at their offsets, zero elsewhere.
fn clear_words(p: &Inner, t: &Tables, items: &ring::Items) -> [Vec<u64>; 2] {
    let mut clear = [vec![0; p.nclear], vec![0; p.nclear]];
    for hf in 0..2 {
        for i in 0..items.len() {
            let (at, words) = (t.clear_at[i] as usize, &items[i][hf]);
            clear[hf][at..at + words.len()].copy_from_slice(words);
        }
        for i in 0..t.kw[hf].len() / 2 {
            clear[hf][t.kw[hf][2 * i] as usize] = t.kw[hf][2 * i + 1];
        }
    }
    clear
}

/// The start (section 4): the statement is absorbed, then come O1's cap and the claim (p1s, p1w, v1) on its words.
fn start(run: &mut Run, p: &Inner, st: &Statement, s: u64, md: &[u64]) -> Checked<(Vec<[u64; 7]>, Plane)> {
    let head = [&[3 + (1 << 17)], &p.par[..], st.com, st.bitmap, &[s], md].concat();
    let pad = vec![0; (16 - (8 + head.len()) % 16) % 16];
    let count = [(head.len() + pad.len() + DIGEST_WORDS) as u64];
    for w in [&p.vk[..], &count, &head, &pad, st.digest].concat() {
        run.tr.absorb(w);
    }
    for _ in 0..4 {
        run.tr.read_k()?;
    }
    let cap = opening::read_cap(run, 104)?;
    let (slot, word) = (run.tr.chal_es(p.nu as usize)?, run.tr.chal_es(13)?);
    Ok((cap, Plane { slot, word, value: run.tr.read_e()? }))
}

/// The inner verifier, sections 4 to 9. It gives the five claims on fixed tables. The sixth, on the message table,
/// is computed in section 8's closing test. The lengths in the statement are those that check_inner checks.
fn inner_verifier(
    run: &mut Run,
    p: &Inner,
    t: &Tables,
    salt: &SaltWords,
    st: &Statement,
) -> Checked<Vec<Leaving>> {
    let s = 64 + st.messages.len();
    let (cap1, words) = start(run, p, st, s as u64, &message::digest(salt, st.messages))?;
    let (items, o2) = ring::ring_check(run, p, salt, st.com, s as u64)?;
    let pr = arithmetic::arithmetic(run, p, st.bitmap, s as u64, &clear_words(p, t, &items))?;
    let one = link::link_one(run, p.nu as usize, st.digest)?;
    let table = message::table(p.nu, st.messages);
    let b = boolean::boolean(run, [&pr.link.plane, &one], &pr.link.plane_bit, &words, s, &table)?;
    let row = [&b.zo, &b.p[..7]].concat();
    let o1 = Claim { col: eq_table(&b.p[7..13]), bit: eq_table(&b.p[13..]), row, value: b.v };
    let mut group1 = vec![o2.claim, pr.sample.claim, pr.link.o2];
    group1.extend(pr.o3);
    opening::open(run, p, salt, &o1, &b.p[7..13], &group1, [cap1, o2.cap, pr.sample.cap])?;
    let mut leaving = vec![claims::on_circuit(&b)];
    for i in 0..3 {
        leaving.push(claims::on_wiring(10 + i as u64, &pr.wirings[i]));
    }
    leaving.push(claims::on_wiring(13, &pr.link.omega));
    Ok(leaving)
}

/// The descriptor of com climbs to top along the digits of the shard's number (scheme, section 5, steps 7 and 8).
fn climbs(header: &Header, p: &Inner, sh: usize, com: &[u64], path: &[u64]) -> bool {
    let salt = header.inner_salt();
    let mut d = hash(&salt, &[&[p.nu as u64, 3], &p.par[..], com].concat(), DOM_DESCRIPTOR, 0);
    for i in 0..path.len() / 7 {
        let sibling = &path[7 * i..7 * i + 7];
        let pair = if (sh >> i) & 1 == 0 { [&d, sibling].concat() } else { [sibling, &d].concat() };
        d = hash(&salt, &pair, DOM_SHARDS, 0);
    }
    d == header.top
}

/// CheckInner: the indices that an inner proof covers. The pair list gives a message for each, and may list more.
pub fn check_inner(
    header: &Header,
    pairs: PairList,
    bytes: &[u8],
    t: &Tables,
) -> Result<Vec<usize>, Refusal> {
    let class = header.class();
    if !is_pair_list(pairs) || t.nu != class.nu {
        return Err(Refusal::Unsupported);
    }
    let p = inner(class.nu).ok_or(Refusal::Unsupported)?;
    let (slots, com, path) = (1usize << class.nu, 1 + (7 << p.par[4]), 7 * class.ht);
    if bytes.len() != 1 + slots / 8 + 8 * (com + path + DIGEST_WORDS + p.words) {
        return Err(Refusal::Length);
    }
    let (sh, bitmap, w) =
        (bytes[0] as usize, words_of(&bytes[1..1 + slots / 8]), words_of(&bytes[1 + slots / 8..]));
    let mut indices = Vec::new();
    for o in 0..slots {
        if (bitmap[o / 64] >> (o % 64)) & 1 == 1 {
            if o >= header.shard_keys(sh) {
                return Err(Refusal::Bitmap);
            }
            indices.push(class.h * sh + o);
        }
    }
    if indices.is_empty() || indices.len() > class.hmax {
        return Err(Refusal::Bitmap);
    }
    let mut messages = Vec::new();
    for &index in &indices {
        messages.push(pairs.iter().find(|pair| pair.0 == index).ok_or(Refusal::Cover)?.1);
    }
    let (com, rest) = w.split_at(com);
    let (path, rest) = rest.split_at(path);
    let (digest, proof) = rest.split_at(DIGEST_WORDS);
    require(climbs(header, &p, sh, com, path), "the path to top")?;
    let (st, salt) = (Statement { com, bitmap: &bitmap, messages: &messages, digest }, header.inner_salt());
    let mut run = Run { tr: Transcript::new(&salt, TAG_INNER, proof), claim: E4::ZERO };
    for claim in inner_verifier(&mut run, &p, t, &salt, &st)? {
        claims::holds(&t.terms, &claim)?;
    }
    Ok(indices)
}

#[cfg(test)]
mod tests;
