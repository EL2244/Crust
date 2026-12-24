//! A stored holding loads only whole. The control seals a torn holding again, and its finalize vote shows the key's share.
mod common;
use common::*;
use freshet::stored::{CHECK, load, seal_bytes as seal};
use freshet::{Abort, label};
use harness::seed::Seeds;
use mldsa::encode::unpack;
use mldsa::ring::{multiply_out, ntt, reduce_once, sub};
use quorum_lock::field::ZERO;

/// The values of c times the share of party 1 that its finalize vote shows to anyone, if the party holds these bytes.
fn shown(c: &Committee, s: &mut Session, whole: &[u8], held: &[u8]) -> usize {
    s.holdings[0] = load(&s.table, 1, held).unwrap();
    let (st, m) = (&c.setting, message(FIRST + 15, b"block"));
    let (n, _) = notarize(c, s, &m, &[2, 3, 4], |_, _| ()).unwrap();
    let opened = open(c, &m, &n);
    let vote = s.holdings[0].finalize(&s.table, &m, &opened).unwrap();
    let groups = st.share_len() / 736;
    let pad = label::pad(&label::digest(&s.table.tab, &m), 1, &ZERO, 256 * groups);
    let mut hat = opened.challenge(&s.table).unwrap().c;
    ntt(&mut hat);
    let at = vote.len() - st.share_len();
    let equal = |g: usize| {
        let seen = unpack(&vote, at + 736 * g, 23);
        let mut key = unpack(whole, 97 + 736 * g, 23).map(reduce_once);
        ntt(&mut key);
        let cs = multiply_out(&hat, &key);
        (0..256).filter(|&j| sub(reduce_once(seen[j]), pad[256 * g + j]) == cs[j]).count()
    };
    (0..groups).map(equal).sum()
}

#[test]
fn a_torn_holding_does_not_load_beside_a_control_that_shows_the_share() {
    let c = committee(4, Seeds::Fixed("torn"));
    let mut s = session(&c, 16, 16);
    let whole = s.holdings[0].bytes().to_vec();
    let (stored, from) = (seal(&whole), whole.len() - 4 * c.setting.record_len());
    let mut torn = stored.to_vec();
    torn[from..].fill(0);
    assert_eq!(load(&s.table, 1, &torn).err(), Some(Abort::Malformed), "the tail with its check");
    torn[whole.len()..].copy_from_slice(&stored[whole.len()..]);
    assert_eq!(load(&s.table, 1, &torn).err(), Some(Abort::Malformed), "the records alone");
    assert!(shown(&c, &mut s, &whole, &stored) < 4, "the twin");
    let mut s = session(&c, 16, 16);
    assert_eq!(shown(&c, &mut s, &whole, &seal(&torn[..whole.len()])), 768, "the control");
}

#[test]
fn each_part_of_a_stored_holding_is_under_the_check() {
    let c = committee(4, Seeds::Fixed("torn"));
    let s = session(&c, 1, 1);
    let stored = seal(s.holdings[0].bytes());
    assert!(load(&s.table, 1, &stored).is_ok(), "the twin");
    let body = stored.len() - CHECK;
    for at in [0, 1, 65, 97, body / 2, body - 1].into_iter().chain(body..stored.len()) {
        let mut changed = stored.to_vec();
        changed[at] ^= 2;
        assert_eq!(load(&s.table, 1, &changed).err(), Some(Abort::Malformed), "{at}");
    }
    for cut in [0, CHECK - 1, CHECK, body, stored.len() - 1] {
        assert_eq!(load(&s.table, 1, &stored[..cut]).err(), Some(Abort::Malformed), "{cut}");
    }
    assert_eq!(load(&s.table, 1, &vec![0; stored.len()]).err(), Some(Abort::Malformed), "erased");
}

#[test]
fn the_whole_holding_of_another_party_does_not_load() {
    let c = committee(4, Seeds::Fixed("torn"));
    let (s, other) = (session(&c, 1, 1), session(&c, 2, 2));
    for i in 1..=4 {
        let stored = seal(s.holdings[i - 1].bytes());
        for me in [0, 1, 2, 3, 4, 5, 256 + i] {
            let due = if me == i { Ok(i) } else { Err(Abort::Members) };
            assert_eq!(load(&s.table, me, &stored).map(|held| held.me()), due, "{i} at {me}");
        }
    }
    // The number is compared last, so this refusal comes on whole strings of the table alone.
    let mut stored = seal(s.holdings[1].bytes()).to_vec();
    assert_eq!(load(&other.table, 1, &stored).err(), Some(Abort::Malformed));
    stored[100] ^= 1;
    assert_eq!(load(&s.table, 1, &stored).err(), Some(Abort::Malformed));
}
