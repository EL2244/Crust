//! The cases of the shared vectors for the four forms: each verdict, the check that refuses, and the answers.
mod common;
use aggregate_variants_reference::any::{self, Record, records};
use aggregate_variants_reference::inner_hash::{Seven, cleared};
use aggregate_variants_reference::message::{digest, mm, msg};
use aggregate_variants_reference::{
    ACCUMULATOR, Check, LINEAR, MATRIX_CLAIM, ROWS, Refusal, SYSTEM_BYTE, failed_checks,
};
use aggregate_vectors::{Json, Text, cases, entries};
use common::*;
use shared::binary::E;
use shared::{Checks, bytes_of};

/// The name that the cases give a check.
fn name(check: Check) -> &'static str {
    match check {
        Check::OpeningNonce => "Grinding",
        Check::NonceBlock => "NonceBlock",
        Check::Root => "Merkle",
        Check::Last => "OpeningFinal",
        Check::End | Check::WordLeft => "Length",
        SYSTEM_BYTE => "SystemByte",
        LINEAR => "Lincheck",
        ROWS => "Rows",
        MATRIX_CLAIM => "MatrixClaim",
        ACCUMULATOR => "Accumulator",
        _ => "no case names this check",
    }
}
fn ours(form: &str, case: &Json) -> String {
    match run(form, case, &mut Checks::default()) {
        Ok(numbers) => format!("accept {numbers:?}"),
        Err(Refusal::Proof(check)) => format!("Proof {}", name(check)),
        Err(other) => format!("{other:?}"),
    }
}
fn printed(form: &str, case: &Json) -> String {
    let numbers = |keys: &[&str]| keys.iter().map(|k| case.get(k).index()).collect::<Vec<_>>();
    let lists = |k| case.get(k).list().iter().map(Json::index);
    match case.get("verdict").text() {
        "accept" if form == "any-keys" => "accept []".into(),
        "accept" if case.get("lists").list().is_empty() => {
            format!("accept {:?}", numbers(&["signers", "weight", "first", "last", "sum"]))
        }
        "accept" => format!("accept {:?}", lists("signers").chain(lists("weights")).collect::<Vec<_>>()),
        "Proof" => format!("Proof {}", case.get("failure").text()),
        other => other.rsplit(' ').next().unwrap().into(),
    }
}
/// All cases with their forms.
fn all() -> Vec<(&'static str, Json)> {
    let of = |form| ["cases", "list_cases"].map(|k| cases(form).get(k).list().to_vec()).concat();
    FORMS.into_iter().flat_map(|form| of(form).into_iter().map(move |c| (form, c))).collect()
}

#[test]
fn each_case_gives_its_verdict() {
    let all = all();
    let verdicts = spread(64, all.len(), |i| ours(all[i].0, &all[i].1));
    for ((form, case), verdict) in all.iter().zip(&verdicts) {
        assert_eq!(*verdict, printed(form, case), "{form}: {}", case.get("case").text())
    }
    assert_eq!(all.len(), 183)
}

/// Most aggregates from cheating provers fail at the check that their case names and at no other.
#[test]
fn cheats_fail_at_their_checks() {
    let stored = |c: &Json| {
        let name = c.get("aggregate").text();
        (name.starts_with("cheat") || name.starts_with("short"))
            && c.get("aggregate_changes").list().is_empty()
    };
    let mut counts = Vec::new();
    for (form, case) in all().iter().filter(|x| stored(&x.1)) {
        let failed = failed_checks(|checks| run(form, case, checks)).unwrap();
        assert_eq!(name(failed[0]), case.get("failure").text());
        counts.push(failed.len())
    }
    assert!(counts.len() >= 12 && 4 * counts.iter().filter(|&&c| c == 1).count() >= 3 * counts.len())
}

#[test]
fn answers_on_messages() {
    let all = cases("ring");
    for c in all.get("answers").list() {
        let run = |r: &Json| vec![Text::of(&r.list()[1..]).formatted(); r.list()[0].index()];
        let messages: Vec<Vec<u8>> = c.get("runs").list()[0].list().iter().flat_map(run).collect();
        let words = match c.get("what").text() {
            "md" => digest(&cleared(&counting()), &slices(&messages)).to_vec(),
            _ => mm(&point(8, 2), &point(20, 82), &slices(&messages)).words().to_vec(),
        };
        assert_eq!(bytes_of(&words), c.get("value").bytes(), "{}", c.get("case").text())
    }
    assert_eq!(all.get("answers").list().len(), 7);
    // Msg of tools 11 fills 64 + 683 rows with one message, as 16 + 731 do.
    let mut a = point(45, 2);
    (a[19], a[38], a[44]) = (E::ZERO, E::ZERO, E::ONE);
    assert_eq!(msg(&a, [20, 19], 10, &[vec![&[0, 0]; 731]]).words()[0], 0xf0848343114ec2d6);
}

#[test]
fn answers_on_entries() {
    let all = cases("any-keys");
    for c in all.get("answers").list() {
        let list = |l: &Json| -> Vec<Record> {
            let owned = entries(all.get("key_seed").index() as u64, l);
            let messages: Vec<Vec<u8>> = owned.iter().map(|e| e.1.formatted()).collect();
            records(&owned.iter().zip(&messages).map(|(e, m)| (&e.0[..], &m[..])).collect::<Vec<_>>())
        };
        let lists: Vec<Vec<Record>> = c.get("lists").list().iter().map(list).collect();
        let salts: Vec<Seven> = lists.iter().map(|l| any::salt(l)).collect();
        let words = match c.get("what").text() {
            "record" => [&lists[0][0].key[..], &lists[0][0].mu].concat(),
            "salt" => salts[0].to_vec(),
            "md" => any::md(&cleared(&salts[0]), &lists[0]).to_vec(),
            _ => any::identifier(&salts).to_vec(),
        };
        assert_eq!(bytes_of(&words), c.get("value").bytes(), "{}", c.get("case").text())
    }
    assert_eq!(all.get("answers").list().len(), 8);
}
