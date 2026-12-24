//! Freshet beside processes that run twice up to round 8 and then take two tables. Each copied host keeps one record
//! of votes for both holdings. The thief is the coordinator, runs the links and holds the first places.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/stores.rs"]
mod stores;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::{passes, signs};
use attacks_varve_freshet::outcome;
use common::{Committee, FIRST, committee, message};
use freshet::prepare::coordinator::card;
use freshet::table::{ENTRY_LEN, Entry};
use freshet::{Carded, card as cards};
use harness::seed::Seeds;
use stores::*;
use support::shape;

/// Rounds 1 to 8 on the same seeds give the same memory. Round 9 gives the first nonce to this view, and none to
/// the other.
fn branch(c: &Committee, view: usize) -> Net {
    let edit = |request: &mut Vec<u8>| {
        let at = request.len() - 3 * ENTRY_LEN;
        let first = request[at..at + ENTRY_LEN].to_vec();
        let mut none = Vec::new();
        Entry::put_none(&mut none);
        request[at + ENTRY_LEN * view..][..ENTRY_LEN].copy_from_slice(&first);
        request[at + ENTRY_LEN * (1 - view)..][..ENTRY_LEN].copy_from_slice(&none);
    };
    prepare(c, &shape(3, 3, 2, 1), edit).unwrap()
}

/// The card from the vouches of these places alone.
fn carded(c: &Committee, net: &Net, who: &[usize], count: usize) -> Option<Carded> {
    let g = group(c);
    let body = cards::statement(&g.members, &net.table.tab, &net.table.terms);
    let vouches: Vec<_> =
        c.all().iter().map(|i| if who.contains(i) { c.sign(*i, &body) } else { Vec::new() }).collect();
    Carded::check(&c.setting, &c.members, count, &card(&g, &net.table, &vouches, count).ok()?).ok()
}

fn finalized(c: &Committee, net: &mut Net, thief: &Thief, m: &[u8], honest: &[usize]) -> Option<Vec<u8>> {
    let votes = [thief.notarize(&net.table, m), net.notarize(c, m, honest)].concat();
    let shown = notarization(&c.setting, &net.table, m, &votes)?;
    let votes = [thief.finalize(&net.table, m, &shown), net.finalize(c, m, &shown, honest)].concat();
    finalization(c, &net.table, m, &shown, &votes).filter(|bytes| passes(&net.carded, m, bytes))
}

/// If a table is recorded, hosts vote under the first table alone.
fn play(n: usize, corrupt: usize, copied: usize, recorded: bool) -> String {
    let c = committee(n, Seeds::Fixed("tables"));
    let (t, all) = (c.setting.t, c.all());
    let (mut a, mut b) = (branch(&c, 0), branch(&c, 1));
    assert!(a.table.tab != b.table.tab && a.table.terms.keys == b.table.terms.keys);
    let both = corrupt + copied;
    // Branch a fills up to T places, and branch b takes all honest places that are left.
    let (in_a, in_b) = (all[corrupt..t].to_vec(), [&all[corrupt..both], &all[t..]].concat());
    let cards = [(&a, &in_a), (&b, &in_b)]
        .map(|(net, who)| carded(&c, net, &[&all[..corrupt], &who[..]].concat(), t).is_some());
    let (ta, tb) = (Thief::new(&c, &a, &all[..corrupt]), Thief::new(&c, &b, &all[..corrupt]));
    let one = finalized(&c, &mut a, &ta, &message(FIRST, b"one"), &in_a).unwrap();
    // One record for each vote key: the second holding runs beside all that the first wrote.
    for i in 0..n {
        b.hosts[i].record = a.hosts[i].record.clone();
        if recorded {
            assert!(freshet::stored::load(&a.table, i + 1, &b.hosts[i].store).is_err());
            b.hosts[i].holding = None;
        }
    }
    let two = finalized(&c, &mut b, &tb, &message(FIRST + 1, b"two"), &in_b);
    // Place 0 of a record notes a request for a second block in its view.
    let most = (corrupt..n).map(|i| b.hosts[i].record.keys().filter(|k| k.1 == 0).count()).max().unwrap();
    let text = format!(
        "N = {n}, corrupt {corrupt}, copied {copied}, {}: cards with T vouches {cards:?}, requests for a second block {most}",
        if recorded { "votes under the recorded table alone" } else { "votes under the own table" }
    );
    match two {
        None => format!("{text}: no second finalization"),
        Some(two) => {
            let s1 = from_signatures(&one, &two).unwrap();
            let gain = signs(&a.carded, &s1, &message(FIRST + 2, b"a block with no vote"));
            format!("{text}: two views sign on one nonce, a forgery passes: {gain}")
        }
    }
}

#[test]
fn copies_take_two_tables() {
    let mut got = Vec::new();
    for n in [4, 5, 6, 7, 10, 13, 16, 25] {
        let f = (n - 1) / 3;
        got.extend([
            play(n, f, n - 3 * f, false),
            play(n, f, n - 3 * f - 1, false),
            play(n, f, n - 3 * f, true),
        ]);
        got.extend([play(n, 0, n - 2 * f, false), play(n, 0, n - 2 * f - 1, false)]);
    }
    outcome("freshet-two-tables", &got);
}
