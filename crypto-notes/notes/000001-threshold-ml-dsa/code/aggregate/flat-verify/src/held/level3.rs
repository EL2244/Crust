//! The check of the whole and half forms at category 3: steps 1 to 11 of moraine-flat.md, section 5, in
//! transcript order. The opening follows section 6 of that file, and the refusals follow its section 3.
use super::leaves;
use super::linked;
use crate::Check;
use crate::Refused;
use crate::Res;
use crate::boolean;
use crate::claims::Claim;
use crate::claims::Sample;
use crate::claims::half_claims;
use crate::keys::Held;
use crate::link::BitClaim;
use crate::need;
use crate::object::Object;
use crate::opening;
use crate::pins::Form;
use crate::pins::Kind;
use crate::pins::Pin;
use crate::primes;
use crate::run::Checked;
use crate::run::Runner;
use crate::statement::Hashed;
use crate::statement::SALT;
use crate::statement::Statement;
use crate::statement::Texts;
use crate::transcript::Digest;
use crate::transcript::Reader;
use alloc::vec::Vec;

/// Checks an object of a form against the held keys and the messages of its set indices.
/// Returns the set indices, rising. For the half form, acceptance does not show that a signature exists (section 3).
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
/// Message 0 ends with the salt and the slot oracle's root. Step 1 draws the sample's point (p1s, p1w), and step 2
/// reads its value v1.
fn first(tr: &mut Reader, pin: &Pin) -> Res<(Digest, Sample)> {
    tr.words(SALT)?;
    let root = tr.read_root()?;
    let slot = tr.draw_es(pin.n);
    let word = tr.draw_es(pin.form.log_words());
    let value = tr.read_e()?;
    Ok((root, Sample { slot, word, value }))
}
/// Checks a proof of a statement.
fn check(st: Statement, proof: &[u64], run: &impl Runner) -> Res<()> {
    let pin = st.pin;
    // The system byte enters the head of st.
    let mut tr = Reader::keyed(pin.byte, &st.words(), proof);
    let (root, sample) = first(&mut tr, pin)?;
    // The rest of step 2, then step 3's rounds on slot bits, coefficients and digits.
    let points = primes::rounds(&mut tr, pin)?;
    let (link, sides) = linked(&mut tr, st, &points, run)?;
    both!(run, rest(tr, st, &root, &link.bits, &sample, run), leaves(st, &points, &link, &sides, run))?;
    Ok(())
}
/// The claims that the opening takes. The whole form runs the Boolean half of step 10. The half form runs none, and
/// two claims leave: the sample, then link 0.
fn claims(tr: &mut Reader, st: Statement, bits: &BitClaim, sample: &Sample) -> Res<Vec<Claim>> {
    match st.pin.form {
        Form::Whole => {
            let mut one = Vec::new();
            one.push(boolean::verify(tr, st, bits, Some(sample))?);
            Ok(one)
        }
        Form::Half => Ok(half_claims(bits, sample)),
    }
}
/// Steps 10 and 11: the claims, the opening of section 6, and the test that no word is left.
fn rest(
    mut tr: Reader,
    st: Statement,
    root: &Digest,
    bits: &BitClaim,
    sample: &Sample,
    run: &impl Runner,
) -> Res<()> {
    let claims = claims(&mut tr, st, bits, sample)?;
    opening::verify(&mut tr, st.pin, st.slots(), root, &claims, run)?;
    tr.finish()
}
