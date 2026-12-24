//! Changes of members, against the nodes of chain-epochs.

use crate::net::{Bag, Net, key, list, params, yes};
use chain_attacks::played;
use chain_core::vote;
use chain_epochs::{Change, rules::Item, wire::Message};
use commonware_runtime::{Runner as _, deterministic::Runner};
use commonware_utils::{Participant, ordered::Map};

/// A change that lists a newcomer with no node is handed to the members under the largest number, or under the
/// largest that they approve. The newcomer sends no ready mark, and the members then try a change without it.
#[test]
fn a_change_with_the_largest_number() {
    Runner::seeded(51).start(|context| async move {
        let mut net = Net::new(context, params(10, 0), 5, 4).await;
        net.start_all(0..4).await;
        net.reach(&[0, 1, 2, 3], 2).await;
        let names = |n: usize| {
            Map::from_iter_dedup((0..n).map(|i| (net.ids[i].clone(), (i == 4).then(|| key(&[9; 32])))))
        };
        let largest = net.submit(&Change { sequence: u64::MAX, names: names(5) }, &[0, 1, 2]).await;
        assert!(largest || net.submit(&Change { sequence: 3, names: names(5) }, &[0, 1, 2]).await);
        net.reach(&[0, 1, 2, 3], 25).await;
        let mut later = false;
        for sequence in [26, u64::MAX] {
            later = later || net.submit(&Change { sequence, names: names(4) }, &[0, 1, 2]).await;
        }
        let turns = net.within(10, &[0], |s| s.origin.height > 0).await;
        let gave = format!("a later change counts {}, a turn comes {}", yes(later), yes(turns));
        played("a held change under a large number", &gave, "a later change counts yes, a turn comes yes");
    });
}

/// Member 3 and the newcomers 4 to 7 are corrupt. Some honest operators are misled and approve the change,
/// which member 3 sends to the others.
#[test]
fn misled_approvals() {
    for misled in [1, 2] {
        Runner::seeded(52).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(12, 0), 8, 4).await, Bag::default());
            net.start_all(0..8).await;
            bag.take(&net.keys(3).await);
            let (change, term) = (net.change(1, &[4, 5, 6, 7], &[4, 5, 6, 7]).await, net.term(&net.genesis));
            let mut approvals = bag.sign(&term, &vote::change(&change.digest()));
            for i in 0..misled {
                let given = net.node(i).approve(change.clone()).await.unwrap();
                approvals.insert(Participant::new(given.index), given.signature);
            }
            let item = Item::Change { change, approvals: list(&term, 3, approvals) };
            net.say(3, &[0, 1, 2], &Message::Item(term.domain, item));
            net.reach(&[0], 14).await;
            for i in 3..8 {
                bag.take(&net.keys(i).await);
            }
            let members = net.status(0).await.unwrap().members;
            let gave = format!("corrupt members in office {} of {}", bag.count(&members), members.len());
            let wanted = format!("corrupt members in office {} of 4", if misled == 2 { 4 } else { 1 });
            played(&format!("{misled} misled approvals beside one corrupt member of four"), &gave, &wanted);
        });
    }
}

/// Seven members, of which 5 and 6 are corrupt, shrink to six or four.
#[test]
fn a_committee_shrinks() {
    let plays: [(&[usize], &str); 3] = [
        (
            &[0, 1, 2, 3, 5, 6],
            "3 of 5, two blocks pass at one height no, blocks while the corrupt are silent none",
        ),
        (&[0, 1, 2, 5], "2 of 3, two blocks pass at one height no, blocks while the corrupt are silent some"),
        (
            &[0, 1, 5, 6],
            "3 of 3, two blocks pass at one height yes, blocks while the corrupt are silent none",
        ),
    ];
    for (names, wanted) in plays {
        Runner::seeded(53).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(12, 0), 7, 7).await, Bag::default());
            net.start_all(0..7).await;
            let change = net.change(1, names, &[]).await;
            assert!(net.submit(&change, &[0, 1, 2, 3, 4]).await);
            net.pass(names, 0).await;
            bag.take(&net.keys(5).await);
            bag.take(&net.keys(6).await);
            let corrupt = bag.count(&net.status(1).await.unwrap().members);
            let forked = net.forks(&bag, 1, vec![0], |_, _| true).await;
            net.stop(5).await;
            net.stop(6).await;
            net.sleep(1000).await;
            let gave = format!("{forked}, blocks while the corrupt are silent {}", net.grows(1).await);
            let name = format!("seven shrink to {}, of them corrupt {corrupt}", names.len());
            played(&name, &gave, &format!("votes on a skipped block {wanted}"));
        });
    }
}

/// A change adds newcomer 4, which has offered a key and is then down. After two epochs member 3 falls silent.
#[test]
fn a_newcomer_that_does_not_follow() {
    Runner::seeded(54).start(|context| async move {
        let mut net = Net::new(context, params(10, 0), 5, 4).await;
        net.start_all(0..5).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        net.stop(4).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[0, 1, 2, 3], 22).await;
        net.stop(3).await;
        net.sleep(1000).await;
        let members = net.status(0).await.unwrap().members.len();
        let gave = format!("members {members}, later blocks {}", net.grows(0).await);
        played("a newcomer is down beside one silent member", &gave, "members 4, later blocks some");
    });
}
