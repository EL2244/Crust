//! Checking an output against Evaluate with one public verdict.

use crate::params::{DIGEST_BYTES, MAX_INPUT_LEN};
use crate::params_ctx::{Ctx, F};
use crate::phash::{output, start, tweak, wide};
use crate::server::EvalKey;
use crate::tags::H1;
use crate::transcript::digest_from_bytes;
use crate::wire::differ;
use crate::xof::Digest;
use sylvanite_ct::public64;

/// x(input), zero included.
fn raw_point(cx: &Ctx, kid: &Digest, info: &[u8], input: &[u8]) -> F {
    let mut t = start(cx, H1, 0, kid, info);
    t.field(input);
    wide(cx, t)
}

/// Whether Evaluate returns `out`. A refusal does not show whether x = 0, z = 0 or the output is wrong.
pub fn verify(cx: &Ctx, ek: &EvalKey, info: &[u8], input: &[u8], out: &[u8]) -> bool {
    if out.len() != DIGEST_BYTES || input.len() >= MAX_INPUT_LEN {
        return false;
    }
    let Ok(tw) = tweak(cx, &ek.kid, info) else { return false };
    let x = raw_point(cx, &ek.kid, info, input);
    let mut z = cx.fc.add(&ek.k[0], &x);
    if cx.s.tau == 2 {
        z = cx.fc.add(&z, &cx.fc.mul(&tw.h, &ek.k[1]));
    }
    let d = output(cx, &ek.kid, info, input, &cx.chi(&z));
    let mut given = [0u8; DIGEST_BYTES];
    given.copy_from_slice(out);
    // The verdict is returned to the caller.
    public64(cx.fc.is_zero(&x) | cx.fc.is_zero(&z) | differ(&d, &digest_from_bytes(&given))) == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transcript::digest_to_bytes;

    #[test]
    fn zero_is_refused() {
        let mut cx = Ctx::new(&crate::suites::V192);
        let kid = [1; crate::params::HW];
        let claim = |cx: &Ctx, z: &F| digest_to_bytes(&output(cx, &kid, b"", b"x", &cx.chi(z)));
        // With this constant zero, every input hashes to zero.
        cx.fc.r = cx.fc.zero();
        for k in [cx.fc.zero(), cx.fc.one] {
            assert!(!verify(&cx, &EvalKey { kid, k: alloc::vec![k] }, b"", b"x", &claim(&cx, &k)));
        }
    }
}
