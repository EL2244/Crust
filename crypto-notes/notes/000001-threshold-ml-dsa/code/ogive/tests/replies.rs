//! The coordinator counts and measures the replies to Score before it reads them.
#[allow(dead_code)]
#[path = "common/claims.rs"]
mod claims;
#[allow(dead_code)]
mod common;

use harness::seed::Seeds;
use ogive::Form::Three;
use ogive::{Abort, Keeper, Next, Plan};

/// The refusal of the replies to the first Score, after a change.
fn scored(change: fn(&mut Vec<Vec<u8>>)) -> Option<Abort> {
    let mut run = claims::stocked(Three, 1, Seeds::Fixed("replies"), 16);
    let (did, gid) = (*run.c.group().description_id(), *run.c.group().gid());
    let plan = Plan { places: 4, first: 4, later: 1, slots: 0 };
    let (s, ask) = run.c.list(&run.pools[0], run.approvers, plan, b"", b"m").unwrap();
    let list = |(i, k): (usize, &mut Keeper)| match run.approvers >> i & 1 {
        1 => k.list(&ask, &did, &gid, i as u16 + 1, run.set, b"", b"m").unwrap(),
        _ => k.help(&ask).unwrap(),
    };
    let r: Vec<_> = run.ks.iter_mut().enumerate().map(list).collect();
    let Next::Test(s, x) = s.step(&mut run.c, &r).unwrap() else { panic!("a stage") };
    let mut r: Vec<_> = run.ks.iter_mut().zip(&x).map(|(k, x)| k.score(x).unwrap()).collect();
    change(&mut r);
    s.step(&mut run.c, &r).err()
}

#[test]
fn a_wrong_number_of_replies_or_an_empty_one_is_refused() {
    assert_eq!(scored(|_| ()), None, "the twin");
    assert_eq!(scored(|r| r.push(r[0].clone())), Some(Abort::Refused));
    assert_eq!(scored(|r| r.truncate(2)), Some(Abort::Refused));
    assert_eq!(scored(|r| r[2].clear()), Some(Abort::Malformed));
}
