//! Verify of tree Moraine.
use crate::header::{Header, Need, Version};
use crate::message::is_message;
use crate::outer::outer_verify;
use crate::system::system;
use crate::tables::{Tied, held};
use crate::{ACCUMULATOR, ACCUMULATOR_WORDS, Accumulator, Checked, Refusal, SYSTEM_BYTE};
use crate::{ensure, filled, set_bits, statement};
use shared::boolean::message_words;
use shared::{Checks, words_of};

/// Verify(header, M', bytes, need, max_depth). It returns the set indices.
pub fn verify(
    header: &Header,
    lists: &[Tied],
    (message, need, max_depth): (&[u8], Need, usize),
    bytes: &[u8],
    checks: &mut Checks,
) -> Checked<Vec<usize>> {
    let formed = is_message(message) && need.is_need() && (1..=32).contains(&max_depth);
    ensure(header.version == Version::Tree && formed, Refusal::Unsupported)?;
    let n = header.weights.len();
    let [ln, ht, _] = Version::Tree.class(n);
    let (lc, most) = (
        ln + ht,
        if n <= 256 {
            8951
        } else if n <= 1024 {
            8981
        } else {
            9011
        },
    );
    let (front, rest) = bytes.split_at_checked(2 + n.div_ceil(8)).ok_or(Refusal::Length)?;
    ensure(rest.len().is_multiple_of(8) && rest.len() <= 8 * most, Refusal::Length)?;
    let indices = set_bits(&front[2..], n)?;
    ensure(usize::from(front[1]) <= max_depth, Refusal::TooDeep)?;
    need.test(header, &indices)?;
    let systems = system(0x6f, Some(front[0]), Some(lc)).zip(system(0x6f, None, Some(lc)));
    let (s, middle) = systems.ok_or(Refusal::Proof(SYSTEM_BYTE))?;
    let words = words_of(rest);
    let (sent, proof) = words.split_at_checked(184).ok_or(Refusal::Proof(ACCUMULATOR_WORDS))?;
    let (terms, middle_terms) = (held(lists, &s)?, held(lists, &middle)?);
    let accumulator = Accumulator::read(sent, 45, |_| None);
    let mut stmt = statement(&s.key(), &header.top, &header.salt, &accumulator);
    stmt.extend(filled(&front[2..], lc));
    stmt.extend(message_words(message));
    stmt.extend(middle.key());
    stmt.push(64 + 2 * u64::from(front[1]));
    outer_verify(&s, terms, (&header.id, &stmt), proof, checks)?;
    checks.require(middle_terms.tab(&accumulator.point) == accumulator.value, ACCUMULATOR)?;
    Ok(indices)
}
