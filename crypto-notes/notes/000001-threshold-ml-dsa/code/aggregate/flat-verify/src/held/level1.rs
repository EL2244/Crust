//! Verifies an object of a whole form at category 1, whose coins come from E_2 and whose opening is the outer proof's.
//! It follows moraine-flat.md, section 7, steps 1 to 12, with the ring steps of section 5.
use super::leaves;
use super::linked;
use crate::Check;
use crate::Refusal;
use crate::Refused;
use crate::Res;
use crate::boolean;
use crate::claims::BitWeights;
use crate::claims::Claim;
use crate::joined;
use crate::keys::Held;
use crate::link::BitClaim;
use crate::link::Link;
use crate::need;
use crate::object::Object;
use crate::pins::Kind;
use crate::pins::Pin;
use crate::primes;
use crate::primes::Rounds;
use crate::primes::Sides;
use crate::run::Checked;
use crate::run::Runner;
use crate::statement::Hashed;
use crate::statement::Statement;
use crate::statement::Texts;
use crate::transcript::Reader;
use aggregate_verify::outer::shared::First;
use alloc::vec::Vec;

/// Checks an object of a form against the held keys and the messages of its set indices.
///
/// Returns the set indices, rising. They name keys, and with no digest a key may stand at two of them.
/// With feature threads the runner may carry out independent parts of the check side by side.
pub fn verify(
    form: Kind,
    held: &Held,
    messages: impl Texts,
    object: &[u8],
    run: &impl Runner,
) -> Result<Vec<usize>, Refused> {
    let run = &Checked(run);
    let o = Object::parse(form, object, held.keys().len())?;
    let hashed = Hashed::new(run, &o.pin, held, &o.indices, messages, o.w1, o.ct)?;
    need(!o.long, Check::ProofLong)?;
    check(Statement::new(&o.pin, held, o.bitmap, &o.indices, o.w1, o.ct, &hashed), &o.proof, run)?;
    Ok(o.indices)
}
/// The prover's counter word, and then the opening's first reads.
fn first(tr: &mut Reader) -> Res<First> {
    tr.words(1)?;
    tr.first()
}
/// Checks a proof of a statement.
fn check(st: Statement, proof: &[u64], run: &impl Runner) -> Res<()> {
    let pin = st.pin;
    // Step 1: the key st, the nonce block and the known words.
    let mut tr = Reader::over(pin.byte, &st.words(), pin.nonce_bits(), proof)?;
    let first = first(&mut tr)?;
    // Steps 3 and 4: the draws of tf, rho and rho', then the rounds on slot bits, u and g.
    let points = primes::rounds(&mut tr, pin)?;
    let (link, sides) = linked(&mut tr, st, &points, run)?;
    last(tr, st, first, &points, &link, &sides, run)?;
    Ok(())
}
/// The rest of the transcript, and beside it the tests that read none.
fn last(
    tr: Reader,
    st: Statement,
    first: First,
    points: &Rounds,
    link: &Link,
    sides: &Sides,
    run: &impl Runner,
) -> Res<((), ())> {
    both!(run, rest(tr, st, first, &link.bits), leaves(st, points, link, sides, run))
}
/// The opening of the claim that the Boolean half leaves, at the point rp = zo[0..lo] || pj || zo[lo..n].
fn open(tr: &mut Reader, pin: &Pin, slots: usize, first: First, c: &Claim) -> Res<()> {
    let BitWeights::Eq(bit) = &c.bits else {
        return Err(Refusal(Check::ClaimOnWords));
    };
    let lo = pin.opening.row_slot_bits;
    let point = joined(&joined(&c.slot[..lo], &c.word), &c.slot[lo..]);
    let shapes = pin.shapes();
    tr.open((&shapes, pin.columns(slots)), first, (&point, bit), c.value)
}
/// Steps 10 to 12: link 1, the Boolean half, the opening and the test that no word is left.
fn rest(mut tr: Reader, st: Statement, first: First, bits: &BitClaim) -> Res<()> {
    let claim = boolean::verify(&mut tr, st, bits, None)?;
    open(&mut tr, st.pin, st.slots(), first, &claim)?;
    tr.finish()
}
