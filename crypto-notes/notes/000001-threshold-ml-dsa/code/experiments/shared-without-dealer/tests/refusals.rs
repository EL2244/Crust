//! On a build with no feature, one changed bit in a message to a party or in an approval gives the ends listed here.
#[allow(dead_code)]
mod common;
use common::{End, bound_keys, bound_signs, plain_keys, plain_signs, task};
use harness::Meter;
use harness::meter::Hop;
use pingo::bound::Form;
use std::cell::RefCell;
use std::rc::Rc;

/// Runs once with no change, and then once for each message to party 0, with the low bit of its last byte changed. It
/// gives the ends, with repeats left out.
fn ends<T>(run: impl Fn(&mut Meter) -> End<T>) -> Vec<String> {
    let (seen, mut meter) = (Rc::new(RefCell::new(Vec::new())), Meter::new(5).with_transcript());
    let kept = seen.clone();
    meter.tamper(move |hop: Hop, m| {
        kept.borrow_mut().push(hop.party == 0 && !hop.from_party && !m.is_empty());
        Some(m)
    });
    assert!(run(&mut meter).is_ok());
    let mut out: Vec<String> = Vec::new();
    for at in (0..seen.borrow().len()).filter(|&at| seen.borrow()[at]) {
        let (mut meter, mut count) = (Meter::new(5).with_transcript(), 0);
        meter.tamper(move |_, mut m| {
            if count == at {
                *m.last_mut().expect("a byte") ^= 1;
            }
            count += 1;
            Some(m)
        });
        out.push(run(&mut meter).err().unwrap_or("borne".into()));
    }
    out.dedup();
    out
}

/// The tag of a parcel and a value same; a padded value, which gives this party another record; sd or the sum of gates;
/// the certificate. In the bound form the padded value moves lst, and so the gates.
#[test]
fn in_key_generation() {
    let task = task(5, 3, &[0, 1, 2, 3, 4], 6);
    let [reply, certify, load] = ["reply", "certify", "load"].map(|step| format!("{step}, 0, Aborted(Test)"));
    assert_eq!(ends(|m| plain_keys(m, task, 0)), [&reply, &load, &certify, &load].map(String::as_str));
    assert_eq!(ends(|m| bound_keys(m, Form::Bound, task, 0)), [reply, certify, load]);
}

/// A changed list or reply of the engine fails at its verdict, and a changed root at the toss. A block is refused by its
/// number, by a commitment that does not open or by the gates. The run signs on its first block and goes on with the
/// last. The plain form bears a score of another signer that stays in the window, and a changed proof, which opens no
/// lock. The bound forms bear such a score where no Answer follows.
#[test]
fn in_pools_and_blocks() {
    let task = task(5, 3, &[0, 1, 2, 3, 4], 6);
    let pool = ["roots, 0, Aborted(Test)", "ready, 3, Aborted(Test)", "ready, 0, Aborted(Test)"];
    let block = ["commit, 0, Aborted(Refused)", "score, 0, Aborted(Test)"];
    let (prove, answer) = ("prove, 0, Aborted(Refused)", "answer, 0, Aborted(Test)");
    let keys = plain_keys(&mut Meter::new(5), task, 0).expect("a key");
    let want = [&["name, 0, Aborted(Refused)"][..], &pool, &block, &["borne"], &block, &["borne"]];
    assert_eq!(ends(|m| plain_signs(m, task, &keys)), want.concat());
    for (form, echo, last) in
        [(Form::Bound, &[][..], prove), (Form::Late, &["echo, 0, Aborted(Test)"], "borne")]
    {
        let keys = bound_keys(&mut Meter::new(5), form, task, 0).expect("a key");
        let want = [&pool[..], echo, &block, &[prove, answer], &block, &[last]];
        assert_eq!(ends(|m| bound_signs(m, task, &keys)), want.concat());
    }
}

#[test]
fn in_the_description_of_an_approval() {
    let (task, end) = (task(5, 3, &[0, 1, 2, 3, 4], 6), Some("reveal, 0, Aborted(Refused)"));
    let mut keys = plain_keys(&mut Meter::new(5), task, 0).expect("a key");
    keys.3[63] ^= 1;
    assert_eq!(plain_signs(&mut Meter::new(5).with_transcript(), task, &keys).err().as_deref(), end);
    let mut keys = bound_keys(&mut Meter::new(5), Form::Late, task, 0).expect("a key");
    keys.3[63] ^= 1;
    assert_eq!(bound_signs(&mut Meter::new(5).with_transcript(), task, &keys).err().as_deref(), end);
}
