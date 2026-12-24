//! Verify and VerifyEach with the ring digest (scheme 9; variants 1).
use crate::header::{Header, Need, Version};
use crate::message::{PairList, digest, is_message, is_pair_list, msg};
use crate::outer::outer_verify;
use crate::system::system;
use crate::tables::{Tied, held};
use crate::{ACCUMULATOR, ACCUMULATOR_WORDS, Accumulator, Checked, Refusal, SYSTEM_BYTE};
use crate::{ensure, filled, set_bits, statement};
use shared::{Checks, words_of};

/// What a call asks for.
#[derive(Clone, Copy)]
pub enum Ask<'a> {
    /// Verify: one message, and a need.
    One(&'a [u8], Need),
    /// VerifyEach: one to four pair lists.
    Each(&'a [PairList<'a>]),
}

/// The distinct values, rising.
fn union(lists: impl Iterator<Item = Vec<usize>>) -> Vec<usize> {
    lists.flatten().collect::<std::collections::BTreeSet<_>>().into_iter().collect()
}

/// Verify or VerifyEach. It returns the union of the indices, which VerifyEach accepts with their messages.
pub fn verify(
    header: &Header,
    lists: &[Tied],
    ask: Ask,
    bytes: &[u8],
    checks: &mut Checks,
) -> Checked<Vec<usize>> {
    let n = header.weights.len();
    let [nu, ht, h] = Version::Ring.class(n);
    let formed = match ask {
        Ask::One(message, need) => is_message(message) && need.is_need(),
        Ask::Each(all) => {
            (1..=4).contains(&all.len()) && all.iter().all(|l| is_pair_list(l) && l.iter().all(|p| p.0 < n))
        }
    };
    ensure(header.version == Version::Ring && formed, Refusal::Unsupported)?;
    // Steps 2 to 4.
    let (bw, longest) = (n.min(h).div_ceil(8), [79_525, 82_117, 83_445][(nu - 8) / 2]);
    ensure(!bytes.is_empty() && bytes.len() <= longest + 4 * bw, Refusal::Length)?;
    let s = system(0x77, Some(bytes[0]), Some(nu + ht)).ok_or(Refusal::Proof(SYSTEM_BYTE))?;
    let (entries, rest) = bytes[1..].split_at_checked(s.k * (1 + bw)).ok_or(Refusal::Length)?;
    ensure(rest.len().is_multiple_of(8), Refusal::Length)?;
    let mut named = Vec::new();
    for entry in entries.chunks(1 + bw) {
        let (sh, pl) = (usize::from(entry[0] % 16), usize::from(entry[0] / 16));
        let offsets = set_bits(&entry[1..], h.min(n.saturating_sub(h * sh)))?;
        ensure(offsets.len() <= (1 << nu) - 16, Refusal::Bitmap)?;
        named.push((sh, pl, offsets.iter().map(|o| h * sh + o).collect::<Vec<_>>()));
    }
    // Steps 5 and 6.
    let indices = union(named.iter().map(|e| e.2.clone()));
    match ask {
        Ask::One(_, need) => {
            ensure(named.iter().all(|e| e.1 == 0), Refusal::Cover)?;
            need.test(header, &indices)?
        }
        Ask::Each(all) => {
            ensure(named.iter().all(|e| e.1 < all.len()), Refusal::Cover)?;
            for (pl, list) in all.iter().enumerate() {
                let covered = union(named.iter().filter(|e| e.1 == pl).map(|e| e.2.clone()));
                ensure(list.iter().map(|p| p.0).eq(covered), Refusal::Cover)?
            }
        }
    }
    let (words, cz, stack) = (words_of(rest), if nu == 12 { 21 } else { 19 }, [s.stack[0], s.stack[1]]);
    let (sent, proof) = words.split_at_checked(4 * (cz + 24)).ok_or(Refusal::Proof(ACCUMULATOR_WORDS))?;
    let terms = held(lists, &s)?;
    // Steps 7 and 8.
    let message = |pl: usize, i: usize| match ask {
        Ask::One(message, _) => message,
        Ask::Each(all) => all[pl][all[pl].partition_point(|p| p.0 < i)].1,
    };
    let messages: Vec<Vec<&[u8]>> =
        named.iter().map(|e| e.2.iter().map(|&i| message(e.1, i)).collect()).collect();
    let accumulator = Accumulator::with_fixed(sent, stack, cz);
    let mut stmt = statement(&s.key(), &header.top, &header.salt, &accumulator);
    for ((entry, e), messages) in entries.chunks(1 + bw).zip(&named).zip(&messages) {
        stmt.extend((0..ht).map(|d| (e.0 >> d) as u64 & 1));
        stmt.extend(filled(&entry[1..], nu));
        stmt.extend(digest(&header.salt, messages));
    }
    // Steps 9 and 10.
    outer_verify(&s, terms, (&header.id, &stmt), proof, checks)?;
    let value = terms.tab(&accumulator.point) + msg(&accumulator.point, stack, nu, &messages);
    checks.require(value == accumulator.value, ACCUMULATOR)?;
    Ok(indices)
}
