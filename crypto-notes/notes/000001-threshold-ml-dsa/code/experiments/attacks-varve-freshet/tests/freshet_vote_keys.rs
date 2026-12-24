//! Freshet beside stolen vote keys. All parties prepare a session and vote by the calls of the crate. The thief holds
//! no state of the session. It reads and steers the links, and signs with the keys that it holds. The session has one key.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::{key::signs, outcome};
use common::lie::{Votes, bent, element, encoded, first_votes};
use common::{FIRST, committee, message};
use freshet::lock::value_at;
use freshet::members::head;
use freshet::notarization::statement;
use freshet::{Abort, Claim, Rows, label};
use harness::seed::Seeds;
use quorum_lock::field::decode;
use shared::{Found, Keys, prepared};

/// The thief holds the keys of the last parties. In each view it lets one block be voted, keeps the votes from the
/// parties, and shows them two notarizations. It gives the views that ran until its claim on s1 signed another block.
fn two_salts(n: usize, keys: usize) -> String {
    let c = committee(n, Seeds::Fixed("vote keys"));
    let (st, all) = (&c.setting, c.all());
    let mut s = prepared(&c, 4);
    let thief = Keys { c: &c, held: all[n - keys..].to_vec() };
    let mut found = Found::default();
    for view in 0..3 {
        let m = message(FIRST + view, b"block");
        let (tab, dig) = (s.table.tab, label::digest(&s.table.tab, &m));
        let votes = first_votes(&mut s, &m, &all);
        let signed: Vec<_> = votes.iter().map(|(i, v)| c.sign(*i, &statement(&tab, &v[..32], &m))).collect();

        // The true polynomial, and a second one through its values at the first f parties.
        let mut rows = Rows::new(st, &tab, &m);
        votes.iter().for_each(|(i, v)| rows.add(st, *i, v).unwrap());
        let (front, who) = rows.open(st, &all).unwrap();
        let first = [front.clone(), head(st, &who), who.iter().flat_map(|i| signed[i - 1].clone()).collect()];
        let other = bent(&decode(&front, 64, st.f + 1).unwrap(), &all[..st.f], &element(1));
        let who = [&all[..st.t - keys], &thief.held].concat();
        let sign = |&i: &usize| match thief.held.contains(&i) {
            true => {
                thief.sign(i, &statement(&tab, &label::check(&dig, 0, i as u8, &value_at(&other, i)), &m))
            }
            false => signed[i - 1].clone(),
        };
        let second = [tab.to_vec(), encoded(&other), head(st, &who), who.iter().flat_map(sign).collect()];

        // The second goes to parties whose shares are not yet found, and the first to e + 1 others.
        let mut by_need = all.clone();
        by_need.sort_by_key(|i| found.0.contains_key(i));
        let (late, early) = by_need.split_at(n - st.degree - 1);
        let mut finalize = |parties: &[usize], shown: &[u8]| {
            let opened = Claim::check(st, &c.members, &m, shown)?;
            let vote = |&i: &usize| (i, s.holdings[i - 1].finalize(&s.table, &m, &opened).unwrap());
            let votes: Votes = parties.iter().map(vote).collect();
            Ok::<_, Abort>((opened, votes))
        };
        let one = finalize(early, &first.concat()).unwrap();
        let two = match finalize(late, &second.concat()) {
            Ok(two) => two,
            Err(why) => return format!("N = {n}, keys {keys}: the second notarization is refused: {why:?}"),
        };
        found.two_salts(&s.table, &m, (&one.0, &one.1), (&two.0, &two.1));
        if let Some(s1) = found.key(st) {
            let gain = signs(&s.carded, &s1, &message(FIRST + 3, b"a block with no vote"));
            return format!("N = {n}, keys {keys}: s1 from view {}, a forgery passes: {gain}", view + 1);
        }
    }
    format!("N = {n}, keys {keys}: no key after three views")
}

#[test]
fn n_less_2f_vote_keys_give_the_key() {
    let play = |n: usize| [0, 1].map(|less| two_salts(n, n - 2 * ((n - 1) / 3) - less));
    let got: Vec<_> = [4, 5, 6, 7, 10, 13, 16, 25, 28].into_iter().flat_map(play).collect();
    outcome("freshet-vote-keys", &got);
}
