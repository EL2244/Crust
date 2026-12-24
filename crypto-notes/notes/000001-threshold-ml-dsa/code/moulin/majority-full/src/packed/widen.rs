//! Chooses the parties S of a batch, the packing factor k and the signer count w from the parties that Choose
//! allows, as in "Choice of κ" in section 1 of the packed form. A packed batch needs f of at least 3 and room
//! for k of at least 2. Otherwise the batch is a plain, unpacked batch.
use crate::identify::Party;

/// Ceiling division: the number of groups of size `width` that hold `count` items.
fn per(count: usize, width: usize) -> usize {
    count.div_ceil(width)
}

/// Returns the parties S of the next batch, the count k of secrets on each packed polynomial, and the signer
/// count w.
///
/// The inputs are the committee's f, its threshold `least`, the allowed parties in rising order, and whether
/// the set is wide. w is all allowed parties when `wide` is set, and `least` otherwise. For a plain batch k
/// is 1 and S is the first w allowed parties. Otherwise k is the least value that packs 256 coefficients into
/// as few polynomials as the largest k that the allowed parties permit. S is then the first w allowed
/// parties, or the first 2 (f + k) - 1 of them if that is more, which a polynomial of degree f + k - 1 needs.
pub fn widen(f: usize, least: usize, allowed: &[Party], wide: bool) -> (Vec<Party>, usize, usize) {
    let w = if wide { allowed.len() } else { least };
    let signers = if w < allowed.len() { w } else { allowed.len() };
    // The largest k is (count - 2 f + 1) / 2, rounded down. Fewer than 2 f - 1 allowed parties leave no room,
    // so `most` is 0 there, and the guard keeps the unsigned subtraction from going below zero.
    let most = if allowed.len() + 1 < 2 * f { 0 } else { (allowed.len() + 1 - 2 * f) / 2 };
    if f < 3 || most < 2 {
        return (allowed[..signers].to_vec(), 1, w);
    }
    let k = per(256, per(256, most));
    let wanted = 2 * (f + k) - 1;
    let count = if signers > wanted { signers } else { wanted };
    (allowed[..count].to_vec(), k, w)
}
