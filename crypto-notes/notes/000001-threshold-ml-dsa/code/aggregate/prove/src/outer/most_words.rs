//! The most words that an accepted proof of a kind can hold: the verifier's bound on a proof's length
//! (aggregate-proof-system.md section 10 lists it for each system).
use super::layout::Stack;
use super::ledger::Ledger;
use super::params::OUTER_ED;
use super::params::OUTER_SAMPLES;
use super::params::Params;
use super::system::Kind;
use super::system::ledger;
use super::system::proof_words;
use super::system::small_layout;
use super::transcript::level3_pow_bits;
use super::transcript::nonce_width;
use crate::outer::field::ED;

/// The most words of a multi-opening of t queries in a binary tree of 2^depth leaves: sw words for each of
/// the d distinct leaves and hw for each sibling that they leave open, that is 2 - d plus the distinct nodes
/// at the heights between, with at most min(d, 2^(depth - l)) nodes at height l.
fn most_opened(depth: usize, t: usize, sw: usize, hw: usize) -> usize {
    (1..=t.min(1 << depth))
        .map(|d| d * sw + hw * (2 + (1..depth).map(|l| d.min(1 << (depth - l))).sum::<usize>() - d))
        .max()
        .unwrap()
}

/// The most words of a proof in the outer format, whose elements have OUTER_ED words but for the three values
/// of the rows.
fn most_outer(k: &Kind) -> usize {
    let (p, e) = (&k.params, OUTER_ED);
    let block = ledger(k).nonces.into_iter().map(nonce_width).sum::<usize>().div_ceil(64);
    let (hw, front) = (p.digest_words(), e * super::keccak_layers::front::words(&p.lay) / ED);
    // The nonces, the counter word, the root of level 0, the Keccak layers and the rows.
    let mut w = block + 1 + hw + front + e * (2 * p.lay.m() + 5) + 3 * ED;
    for (i, l) in p.levels.iter().enumerate() {
        // A round's halves, its four elements and one of the overflow; the next root, or the last table.
        let next = if i + 1 < p.levels.len() { hw } else { e << p.n_after(i) };
        w += (2 * OUTER_SAMPLES + 5) * e * l.k
            + next
            + most_opened(p.depth(i), l.queries(), p.sent_words(i), hw)
    }
    w + 2 * e * p.final_vars()
}

/// The nonce words of the Keccak layers in the format near category 3: one for each round, since no round
/// over the smaller field meets the target without a nonce.
fn front_nonces(p: &Params) -> usize {
    const { assert!(level3_pow_bits(1) != 0) }
    let mut l = Ledger::new(p);
    l.binding_sample();
    let before = l.lines.len();
    super::keccak_layers::front::ledger_slices(&p.lay, &mut l, true);
    l.lines.len() - before
}

/// The most words of a proof of this kind. Every proof of the inner format has one length; in the other
/// formats all parts but the multi-openings do.
pub fn most_words(st: &Stack, k: &Kind) -> usize {
    let p = &k.params;
    if !p.last() {
        return proof_words(st, k);
    }
    if p.outer_class().is_some() {
        return most_outer(k);
    }
    // The Keccak layers over the smaller field read the same words whatever they hold.
    let (lay, hw) = (small_layout(&p.lay), p.digest_words());
    let front = gf192::outer::keccak_layers::front::words(&lay) + front_nonces(p);
    // The salt, the root of level 0, the binding sample's value, the Keccak layers, the rows, and the fresh
    // claim's value.
    let mut w = 1 + hw + ED + front + ED * (2 * p.lay.m() + 8) + ED;
    for (i, l) in p.levels.iter().enumerate() {
        // The level's rounds; the next root and the sample outside the domain, or the last table; the nonce;
        // the openings.
        w += 2 * ED * l.k
            + if i + 1 < p.levels.len() { hw + ED } else { ED << p.n_after(i) }
            + usize::from(l.grind != 0);
        w += most_opened(p.depth(i), l.queries(), p.sent_words(i), hw);
    }
    w + 2 * ED * p.final_vars()
}
