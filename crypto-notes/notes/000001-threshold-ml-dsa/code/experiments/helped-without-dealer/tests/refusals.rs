//! On a build with no feature, one changed bit in a message to a party or in an approval gives the ends listed here.
#[allow(dead_code)]
mod common;
mod small;
use common::{End, Lines};
use harness::Meter;
use harness::meter::Hop;
use harness::seed::Seeds;
use small::{ahead, made, meter, online, plan};
use std::cell::RefCell;
use std::rc::Rc;

const SEEDS: Seeds = Seeds::Fixed("vectors");

/// Runs once with no change, and then once for each message to party 0, with the low bit of its last byte changed. It
/// gives the ends, with repeats left out: a refusal, the same result, or a signature of a later block.
fn ends(run: impl Fn(&mut Meter) -> End<Vec<u8>>) -> Vec<String> {
    let (seen, mut m) = (Rc::new(RefCell::new(Vec::new())), meter());
    let kept = seen.clone();
    m.tamper(move |hop: Hop, x| {
        kept.borrow_mut().push(hop.party == 0 && !hop.from_party && !x.is_empty());
        Some(x)
    });
    let honest = run(&mut m).expect("a result");
    let mut out: Vec<String> = Vec::new();
    for at in (0..seen.borrow().len()).filter(|&at| seen.borrow()[at]) {
        let (mut m, mut count) = (meter(), 0);
        m.tamper(move |_, mut x| {
            if count == at {
                *x.last_mut().expect("a byte") ^= 1;
            }
            count += 1;
            Some(x)
        });
        out.push(run(&mut m).map_or_else(|why| why, |x| if x == honest { "same" } else { "later" }.into()));
    }
    out.dedup();
    out
}

fn signature(lines: Lines) -> Vec<u8> {
    lines.into_iter().find(|line| line.0 == "signature").expect("a signature").1
}

/// The tag of a parcel and a value same; a padded value, which gives this party another record; sd; the certificate.
#[test]
fn in_key_generation() {
    let [reply, certify, load] = ["reply", "certify", "load"].map(|step| format!("{step}, 0, Aborted(Test)"));
    let kid = |m: &mut Meter| common::generate(m, &plan(false), SEEDS, 0).map(|x| x.filed[0].to_vec());
    assert_eq!(ends(kid), [&reply, &load, &certify, &load].map(String::as_str));
}

/// A changed list or reply of the engine fails at its verdict, and a changed root at the toss. A block is refused by its
/// number or by a commitment that does not open. Another content or proof opens no lock, so a later block signs. A score
/// of another signer that stays in the window changes no proof.
#[test]
fn in_pools_and_blocks() {
    let start = ["name, 0, Aborted(Refused)", "roots, 0, Aborted(Test)"];
    let block = ["commit, 0, Aborted(Refused)", "later", "score, 0, Aborted(Test)", "same", "later"];
    let (key, toss) = (made(false), ["ready, 3, Aborted(Test)", "ready, 0, Aborted(Test)"]);
    let want = [&start[..], &toss, &block, &["same"]];
    assert_eq!(ends(|m| online(m, &key, SEEDS).map(signature)), want.concat());
    let (key, toss) =
        (made(true), ["echo, 3, Aborted(Test)", "echo, 0, Aborted(Test)", "ready, 0, Aborted(Test)"]);
    for coin in [false, true] {
        assert_eq!(
            ends(|m| ahead(m, &key, coin, SEEDS).map(signature)),
            [&start[..], &toss, &block].concat()
        );
    }
}

#[test]
fn in_the_description_of_an_approval() {
    for early in [false, true] {
        let mut key = made(early);
        key.did[63] ^= 1;
        let end =
            if early { ahead(&mut meter(), &key, false, SEEDS) } else { online(&mut meter(), &key, SEEDS) };
        assert_eq!(end.err().as_deref(), Some("reveal, 0, Aborted(Refused)"));
    }
}
