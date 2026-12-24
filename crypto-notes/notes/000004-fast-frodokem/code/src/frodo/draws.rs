//! The log of draws, for the proofs: what key generation and encapsulation read from the random
//! source. It has no compiled form.

use super::Algorithm;
use super::Ciphertext;
use super::DRAW_LEN;
use super::DecapsulationKey;
use crate::error::OpaqueError;
use vstd::prelude::*;

verus! {

/// One read of the random source: a call of the installed function, or the `getrandom` loop.
pub ghost struct Draw {
    /// The read returned `Ok`.
    pub read: bool,
    /// The bytes in the buffer after the read.
    pub bytes: Seq<u8>,
}

impl Draw {
    /// The read succeeded, and none of the seven aligned parts of 16 bytes is all zero.
    pub open spec fn accepted(self) -> bool {
        &&& self.read
        &&& self.bytes.len() == 112
        &&& forall|part: int| 0 <= part < 7 ==> #[trigger] self.bytes.subrange(16 * part, 16 * part + 16) != Seq::new(16, |_i: int| 0u8)
    }
}

/// The calls of `draw` that were given this log, oldest first. Proved code cannot make or copy a
/// log: it has the one that its caller passed, and only `draw` adds an entry.
#[verifier::external_body]
pub tracked struct Draws {
    _no_copy: NoCopy,
}

impl View for Draws {
    type V = Seq<Draw>;

    uninterp spec fn view(&self) -> Seq<Draw>;
}

/// `draw` as a value that holds the log, since a function passed by name takes no ghost argument.
/// The first two arguments have one type, so the name that the value replaces is that of `draw`.
pub(super) fn logged<'a, F>(_draw: &F, _replaced: &F, log: Tracked<&'a mut Draws>) -> (fill: impl FnOnce(&mut [u8; DRAW_LEN]) -> Result<(), OpaqueError> + use<'a, F>)
    ensures
        forall|b: &mut [u8; DRAW_LEN]| #[trigger] call_requires(fill, (b,)),
        forall|b: &mut [u8; DRAW_LEN], r: Result<(), OpaqueError>| #[trigger] call_ensures(fill, (b,), r) ==> {
            &&& final(log@)@ == log@@.push(final(log@)@.last())
            &&& final(log@)@.last().bytes == final(b)@
            &&& r is Ok == final(log@)@.last().accepted()
        },
{
    move |b: &mut [u8; DRAW_LEN]| -> (r: Result<(), OpaqueError>)
        ensures
            final(log@)@ == log@@.push(final(log@)@.last()),
            final(log@)@.last().bytes == final(b)@,
            r is Ok == final(log@)@.last().accepted(),
        { #[verus_spec(with log)] super::draw(b) }
}

/// A caller of the contracts. A key and two encapsulations under it use three successive draws.
fn three_draws(alg: &'static Algorithm, Tracked(log): Tracked<&mut Draws>) -> (r: Result<(Ciphertext, Ciphertext), OpaqueError>)
    ensures
        r matches Ok((first, second)) ==> {
            let n = old(log)@.len() as int;
            let pk = alg.spec_keygen(final(log)@[n].bytes.take(alg.spec_seed_len() as int)).0;
            &&& final(log)@.len() == n + 3
            &&& first.spec_bytes() == alg.spec_encaps(pk, final(log)@[n + 1].bytes).0
            &&& second.spec_bytes() == alg.spec_encaps(pk, final(log)@[n + 2].bytes).0
        },
{
    let key = (#[verus_spec(with Tracked(log))] DecapsulationKey::generate(alg))?.encapsulation_key();
    let (first, _) = (#[verus_spec(with Tracked(log))] key.encapsulate())?;
    let (second, _) = (#[verus_spec(with Tracked(log))] key.encapsulate_with(|k: &[u8]| k.len()))?;
    Ok((first, second))
}

} // verus!
