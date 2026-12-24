//! The Boolean half of the whole forms, where words 8,176 to 8,183 of each slot hold mu_j.
//! Link 1 ties those words to the verifier's own values of mu.
//! It follows moraine-flat.md, section 5, step 10 and the Boolean half, and section 7, step 10 at category 1.
use super::*;
#[cfg(feature = "gf128")]
use crate::pins::GRIND_MU;
use crate::statement::Statement;

/// Category 3 takes no nonce before link 1's draws.
#[cfg(not(feature = "gf128"))]
const GRIND_MU: u32 = 0;

/// Runs link 1's draws and the Boolean half with links 0 and 1, and returns the one claim on the slot oracle (C1).
///
/// The opening checks the returned claim. `sample` is the sample v1, which category 1 does not have.
pub fn verify(tr: &mut Reader, st: Statement, link: &BitClaim, sample: Option<&Sample>) -> Res<Claim> {
    let n = st.pin.n;
    tr.grind_subfield(GRIND_MU)?;
    // The transcript fixes this order: cs takes n draws, then cw takes 4.
    let slot = tr.draw_es(n);
    let word = tr.draw_es(MU_LOG_WORDS);
    let value = mu_value(st.mu, &slot, &word);
    // In the whole forms Mv is 0, since no message table enters the slot.
    half(tr, n, st.count(), link, Some(&Sample { slot, word, value }), sample, None)
}
