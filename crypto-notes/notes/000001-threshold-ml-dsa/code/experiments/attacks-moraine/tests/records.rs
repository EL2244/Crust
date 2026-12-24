//! One code for each constant, and the constant in the record (proofs/aggregate-callers.md, section 6, items 1 and 2).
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
use forms::Form::TwoLayers;
use forms::*;
use parties::*;

/// The hash of a committee, with numbers in either order of bytes.
fn lh(keys: &[Key], weight: u64, threshold: u64, big: bool) -> Vec<u8> {
    let code = |x: u64| if big { x.to_be_bytes() } else { x.to_le_bytes() };
    let start = mldsa::keccak::Xof::shake256().with(b"list of votes, level 1").with(&code(threshold));
    keys.iter().fold(start, |xof, k| xof.with(k).with(&code(weight))).digest64().to_vec()
}

#[test]
#[cfg_attr(not(target_feature = "avx512vbmi2"), ignore = "takes minutes without vector instructions")]
fn two_codes() {
    let [h1, h2, x1] = ["h1", "h2", "x1"].map(Party::new);
    let keys = [h1.key, h2.key, x1.key];
    // A is 2 of 3 in one code. The same bytes are 1 of 3 in the code of B.
    let (a, b) = ((257, 512), ((1 << 56) + (1 << 48), 1 << 49));
    assert_eq!(lh(&keys, a.0, a.1, false), lh(&keys, b.0, b.1, true));
    for form in played(&[TwoLayers]) {
        let list = Listed::new(form, &keys, &[b.0; 3], drawn(2)).unwrap();
        let one = |ctx: &[u8], hash: &[u8], at: usize, by: &Party| {
            let text = Text::pure(ctx, &[hash, b"m"].concat());
            (list.aggregate(&text, &[(at, by.sign(&text))]).unwrap(), text)
        };
        let say = |r: Result<Vec<usize>, String>| {
            r.map_or_else(|e| format!("refused, {e}"), |s| format!("accepted for {s:?}"))
        };
        // h1 approves for A. A verifier of B forms its text in its own code, under A's constant or its own.
        let (sent, _) = one(b"A", &lh(&keys, a.0, a.1, false), 0, &h1);
        for (ctx, want) in [(&b"A"[..], "accepted for [0]"), (b"B", "refused, Proof")] {
            let text = Text::pure(ctx, &[&lh(&keys, b.0, b.1, true)[..], b"m"].concat());
            let name = format!("a vote for A at a verifier of B under the constant {}", ctx[0] as char);
            report(&name, &say(verify(form, &list.trusted(), &text, &sent, b.1, &[])), want);
        }
        // A holder of A's description is handed B's record, whose hash passes its test. x1 signs alone.
        let (sent, text) = one(b"A", &lh(&keys, a.0, a.1, false), 2, &x1);
        let record = (b"B", list.trusted(), lh(&keys, b.0, b.1, true));
        for (named, want) in [(false, "accepted for [2]"), (true, "refused, Record")] {
            let taken = record.2 == lh(&keys, a.0, a.1, false) && (!named || record.0 == b"A");
            let verdict =
                if taken { verify(form, &record.1, &text, &sent, a.1, &[]) } else { Err("Record".into()) };
            report(&format!("B's record at a verifier of A, constant tested: {named}"), &say(verdict), want);
        }
    }
}
