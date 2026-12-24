//! A line of intake that a crash or a failed read fills with one byte, read with no test, under a digest, or under the kept signature.
#![cfg(all(feature = "two", feature = "flat"))]
#[path = "callers_kit/forms.rs"]
#[allow(dead_code, reason = "shared kit")]
mod forms;
#[path = "callers_kit/near.rs"]
#[allow(dead_code, reason = "shared kit")]
mod near;
#[path = "callers_kit/parties.rs"]
#[allow(dead_code, reason = "shared kit")]
mod parties;
use attacks_moraine::report;
use forms::Form::{Flat, FlatDigest, FlatRegistered, TwoLayers};
use forms::*;
use mldsa::Set::MlDsa65;
use parties::*;

/// A vote from public values alone, for a key whose 2^13 t1 is short modulo q.
fn public_vote(pk: &Key, text: &Text) -> Option<Sig> {
    let public = mldsa::verify::PublicKey::expand(MlDsa65, pk).unwrap();
    let matrix = mldsa::sample::expand_a(MlDsa65, pk[..32].try_into().unwrap());
    let (mu, mut sig) = (mu(pk, text), [0; 3309]);
    for attempt in 0..200 {
        let (mut z, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
        mldsa::sample::expand_mask(MlDsa65, &mu, 5 * attempt, &mut z);
        matrix.times(&z, &mut w);
        let w1 = w.map(|r| mldsa::round::high_bits(MlDsa65, &r));
        let c_tilde = mldsa::hash::commitment_hash(MlDsa65, &mu, &w1);
        if public.assemble(&c_tilde, &z, &w1, &mut sig) {
            return Some(sig);
        }
    }
    None
}
fn digest(name: &str, key: &Key) -> [u8; 32] {
    mldsa::keccak::Xof::shake256().with(&[name.len() as u8]).with(name.as_bytes()).with(key).digest32()
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn filled_line() {
    let [h1, h2, x1] = ["h1", "h2", "x1"].map(Party::new);
    let m = Text::pure(VOTES, b"m");
    let entry = Text::pure(INTAKE, b"h1 at I");
    let (stored, signed) = (digest("h1", &h1.key), h1.sign(&entry));
    for form in played(&[TwoLayers, FlatRegistered, FlatDigest, Flat]) {
        for (what, from, fill, want) in [
            ("whole", 1952, 0, "no vote"),
            ("zeros from byte 0", 0, 0x00, "accepted for h1"),
            ("zeros from byte 32", 32, 0x00, "accepted for h1"),
            ("ones from byte 0", 0, 0xff, "accepted for h1"),
            ("ones from byte 32", 32, 0xff, "accepted for h1"),
            ("zeros from byte 512", 512, 0x00, "no vote"),
        ] {
            let mut read = h1.key;
            read[from..].fill(fill);
            let outcome = match public_vote(&read, &m) {
                None => "no vote".to_string(),
                Some(vote) => {
                    assert!(valid(&read, &m, &vote));
                    let list = Listed::new(form, &[read, h2.key, x1.key], &[1; 3], drawn(1)).unwrap();
                    let sent = list.aggregate(&m, &[(0, vote), (2, x1.sign(&m))]).unwrap();
                    match verify(form, &list.trusted(), &m, &sent, 2, &[1; 3]) {
                        Ok(_) => "accepted for h1".into(),
                        Err(e) => e,
                    }
                }
            };
            report(&format!("{form:?}, line read with no test, {what}"), &outcome, want);
            let passes = |ok: bool| if ok { "read" } else { "refused" };
            let want = passes(from == 1952);
            report(
                &format!("{form:?}, digest on the line, {what}"),
                passes(digest("h1", &read) == stored),
                want,
            );
            report(
                &format!("{form:?}, signature kept on the line, {what}"),
                passes(valid(&read, &entry, &signed)),
                want,
            );
        }
    }
}
