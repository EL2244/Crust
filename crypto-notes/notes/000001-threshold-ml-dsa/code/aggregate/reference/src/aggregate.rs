//! An aggregate and its verification (scheme, sections 1, 8 and 9, with section 8 of the shared tools).
use crate::Refusal;
use crate::constants::{System, longest_aggregate, system};
use crate::field::{E4, Field};
use crate::message::{PairList, digest, is_message, is_pair_list, msg, table};
use crate::outer::outer_verify;
use crate::register::Header;
use crate::tables::Tied;

/// What Verify must find among the signers.
#[derive(Clone, Copy, Debug)]
pub enum Need {
    /// Weight at least a, with a >= 1.
    AtLeast(u64),
    /// Weight above the fraction a/b of the total, with a < b.
    Above(u32, u32),
}

/// An entry: shard sh, pair list pl, the bitmap filled with zeros to 2^nu bits, and the indices that it names.
struct Entry {
    sh: usize,
    pl: usize,
    bitmap: Vec<u64>,
    indices: Vec<usize>,
}

/// Steps 2 to 4: the system, the k entries, and the words after them.
fn split(header: &Header, bytes: &[u8]) -> Result<(System, Vec<Entry>, Vec<u64>), Refusal> {
    let class = header.class();
    let bw = header.shard_keys(0).div_ceil(8);
    if bytes.is_empty() || bytes.len() > longest_aggregate(class.nu) + 4 * bw {
        return Err(Refusal::Length);
    }
    let sys = match system(bytes[0]) {
        Some(sys) if sys.class.nu == class.nu => sys,
        _ => return Err(Refusal::Proof("system byte")),
    };
    let end = 1 + sys.k * (1 + bw);
    if bytes.len() < end || !(bytes.len() - end).is_multiple_of(8) {
        return Err(Refusal::Length);
    }
    let mut entries = Vec::new();
    for c in 0..sys.k {
        let at = 1 + c * (1 + bw);
        let (sh, pl) = ((bytes[at] & 15) as usize, (bytes[at] >> 4) as usize);
        let (mut bitmap, mut indices) = (vec![0u64; 1 << (class.nu - 6)], Vec::new());
        for o in 0..8 * bw {
            if (bytes[at + 1 + o / 8] >> (o % 8)) & 1 == 1 {
                // A shard with no key has n_sh = 0, so any set bit refuses it here.
                if o >= header.shard_keys(sh) {
                    return Err(Refusal::Bitmap);
                }
                bitmap[o / 64] |= 1 << (o % 64);
                indices.push(class.h * sh + o);
            }
        }
        if indices.is_empty() || indices.len() > class.hmax {
            return Err(Refusal::Bitmap);
        }
        entries.push(Entry { sh, pl, bitmap, indices });
    }
    Ok((sys, entries, crate::words_of(&bytes[end..])))
}

/// The union of the indices of the entries that name pair list pl, rising.
fn union(entries: &[Entry], pl: usize) -> Vec<usize> {
    let mut all = Vec::new();
    for e in entries {
        if e.pl == pl {
            all.extend_from_slice(&e.indices);
        }
    }
    all.sort_unstable();
    all.dedup();
    all
}

/// The accumulator (point, value): the free coordinates come by falling index, and the others are constants.
fn accumulator(sys: &System, words: &[u64]) -> (Vec<E4>, E4) {
    let (mu, mr) = (sys.big_mu, sys.big_mr);
    let nv = mu + mr + 6;
    let mut point = vec![E4::ZERO; nv];
    point[nv - 1] = E4::ONE;
    let mut at = 0;
    for i in (0..nv - 1).rev() {
        if i < sys.class.cz || (i >= mu && i < mu + 18) || i >= mu + mr {
            point[i] = E4::from_words(&words[at..]);
            at += 4;
        }
    }
    (point, E4::from_words(&words[at..]))
}

/// The statement of section 8.
fn statement(
    header: &Header,
    sys: &System,
    point: &[E4],
    value: E4,
    entries: &[Entry],
    md: &[[u64; 7]],
) -> Vec<u64> {
    let mut stmt = vec![1, 65535];
    stmt.extend_from_slice(&sys.key);
    stmt.extend_from_slice(&header.top);
    stmt.extend_from_slice(&header.inner_salt());
    stmt.resize(32, 0);
    for i in (0..point.len()).rev() {
        stmt.extend_from_slice(&point[i].words());
    }
    stmt.extend_from_slice(&value.words());
    for c in 0..entries.len() {
        for digit in 0..sys.class.ht {
            stmt.push(((entries[c].sh >> digit) & 1) as u64);
        }
        stmt.extend_from_slice(&entries[c].bitmap);
        stmt.extend_from_slice(&md[c]);
    }
    stmt
}

/// Steps 6 to 10, on the messages of each entry in the order of its indices.
fn prove_out(
    header: &Header,
    tables: &[Tied],
    sys: &System,
    entries: &[Entry],
    messages: &[Vec<&[u8]>],
    words: &[u64],
) -> Result<(), Refusal> {
    let taken = 4 * (sys.class.cz + 24);
    if words.len() < taken {
        return Err(Refusal::Proof("accumulator words"));
    }
    let tied = tables.iter().find(|t| t.serves.contains(&sys.byte)).ok_or(Refusal::Unsupported)?;
    let mut md = Vec::new();
    for c in 0..entries.len() {
        md.push(digest(&header.inner_salt(), &messages[c]));
    }
    let (point, value) = accumulator(sys, words);
    let stmt = statement(header, sys, &point, value, entries, &md);
    outer_verify(sys, tied, &header.id, &stmt, &words[taken..])?;
    let mut message_tables = Vec::new();
    for c in 0..entries.len() {
        message_tables.push(table(sys.class.nu, &messages[c]));
    }
    let on_messages = msg(&point, sys.big_mu, sys.big_mr, sys.class.nu as usize, &message_tables);
    if tied.terms.tab(&point) + on_messages != value {
        return Err(Refusal::Proof("accumulator"));
    }
    Ok(())
}

/// Verify(header, M', bytes, need): the indices of the keys that signed M'.
pub fn verify(
    header: &Header,
    tables: &[Tied],
    message: &[u8],
    bytes: &[u8],
    need: Need,
) -> Result<Vec<usize>, Refusal> {
    let formed = match need {
        Need::AtLeast(a) => a >= 1,
        Need::Above(a, b) => a < b,
    };
    if !formed || !is_message(message) {
        return Err(Refusal::Unsupported);
    }
    let (sys, entries, words) = split(header, bytes)?;
    // Step 5.
    let mut messages = Vec::new();
    for e in &entries {
        if e.pl != 0 {
            return Err(Refusal::Cover);
        }
        messages.push(vec![message; e.indices.len()]);
    }
    let signers = union(&entries, 0);
    let (mut weight, mut total) = (0u128, 0u128);
    for &i in &signers {
        weight += header.weights[i] as u128;
    }
    for &w in &header.weights {
        total += w as u128;
    }
    let met = match need {
        Need::AtLeast(a) => weight >= a as u128,
        Need::Above(a, b) => weight * b as u128 > total * a as u128,
    };
    if !met {
        return Err(Refusal::BelowNeed);
    }
    prove_out(header, tables, &sys, &entries, &messages, &words)?;
    Ok(signers)
}

/// VerifyEach(header, pair lists, bytes): the accepted pairs, which are all pairs of all lists, list by list.
pub fn verify_each<'a>(
    header: &Header,
    tables: &[Tied],
    lists: &[PairList<'a>],
    bytes: &[u8],
) -> Result<Vec<(usize, &'a [u8])>, Refusal> {
    if lists.is_empty() || lists.len() > 4 {
        return Err(Refusal::Unsupported);
    }
    for list in lists {
        // Indices rise, so the last is the largest.
        if !is_pair_list(list) || list[list.len() - 1].0 >= header.n {
            return Err(Refusal::Unsupported);
        }
    }
    let (sys, entries, words) = split(header, bytes)?;
    // Step 5.
    for e in &entries {
        if e.pl >= lists.len() {
            return Err(Refusal::Cover);
        }
    }
    for pl in 0..lists.len() {
        let named = union(&entries, pl);
        if named.len() != lists[pl].len() {
            return Err(Refusal::Cover);
        }
        for a in 0..named.len() {
            if named[a] != lists[pl][a].0 {
                return Err(Refusal::Cover);
            }
        }
    }
    // Step 7: both the pairs and an entry's indices rise, and each index is listed, so one pass finds the messages.
    let mut messages = Vec::new();
    for e in &entries {
        let mut own = Vec::with_capacity(e.indices.len());
        for &(index, message) in lists[e.pl] {
            if own.len() < e.indices.len() && e.indices[own.len()] == index {
                own.push(message);
            }
        }
        messages.push(own);
    }
    prove_out(header, tables, &sys, &entries, &messages, &words)?;
    Ok(lists.concat())
}
