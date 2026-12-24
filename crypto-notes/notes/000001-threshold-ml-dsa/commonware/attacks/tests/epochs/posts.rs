//! Posts of next keys that are copied, lost, dropped or replayed, against the nodes of chain-epochs.

use crate::net::{Bag, Files, Id, Net, What, is_post, key, list, params, yes};
use bytes::Bytes;
use chain_attacks::played;
use chain_core::vote;
use chain_epochs::{
    Block, Change, Params,
    rules::{Item, State, Term},
    wire::Message,
};
use chain_scheme::VoteKey;
use commonware_runtime::{Runner as _, Supervisor as _, deterministic::Runner};
use commonware_utils::{Participant, ordered::Map, sync::Mutex};
use std::sync::Arc;

/// Whether a message passes while the posts of these members are held back. A leader takes its own post, so its
/// proposals with items are held back too, with all that it could serve on request, and their views are skipped.
fn holds_posts(of: &[usize], from: usize, what: &What) -> bool {
    !of.contains(&from)
        || match what {
            What::Block(block) => block.items().is_empty(),
            What::Fetch => false,
            other => !is_post(other),
        }
}

/// A post for a place, signed by the key that the bag holds for it.
fn post(bag: &Bag, term: &Term<Id>, place: u32, key: &VoteKey, owned: bool) -> Item<Id> {
    let signature = bag.sign(term, &vote::post(key.bytes()))[&Participant::new(place)].clone();
    let own = owned.then(|| signature.clone());
    Item::Post { index: place, key: key.clone(), extra: Bytes::new(), signature, own }
}

fn key_of(item: &Item<Id>) -> VoteKey {
    let Item::Post { key, .. } = item else { unreachable!() };
    key.clone()
}

/// Whether a final block of node `i` above `height` holds the item within some seconds.
async fn lands(net: &Net, i: usize, height: u64, item: &Item<Id>, seconds: u64) -> bool {
    for _ in 0..seconds * 50 {
        for at in height + 1..=net.tip(i).await {
            if net.block(i, at).await.items().contains(item) {
                return true;
            }
        }
        net.sleep(20).await;
    }
    false
}

/// Member 3 is corrupt. It reads the post of member 0 and posts the same key, which lands first.
#[test]
fn a_posted_key_is_copied() {
    Runner::seeded(21).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(20, 1), 4, 4).await, Bag::default());
        net.rule(|from, _, what, _| holds_posts(&[0, 3], from, what));
        net.start_all(0..4).await;
        bag.take(&net.keys(3).await);
        assert!(net.sees(5, |log| !log.posts(0).is_empty()).await);
        let (term, honest) = (net.term(&net.genesis), key_of(&net.log(|log| log.posts(0))[0].1));
        let copy = post(&bag, &term, 3, &honest, false);
        net.say(3, &[1, 2], &Message::Item(term.domain, copy.clone()));
        assert!(lands(&net, 1, 0, &copy, 10).await);
        net.rule(|_, _, _, _| true);
        net.pass(&[0, 1, 2], 0).await;
        let seated = net.status(0).await.unwrap().members.values()[0].clone();
        let carried = seated == term.members.values()[0];
        let gave = format!(
            "the honest key is seated {}, the old key is carried {}",
            yes(seated == honest),
            yes(carried)
        );
        played(
            "a copy of a post lands first",
            &gave,
            "the honest key is seated yes, the old key is carried no",
        );
    });
}

/// Member 3 is corrupt, and posts the key that newcomer 4 has offered for a change. A forced turn comes first.
#[test]
fn an_offered_key_is_copied() {
    for addressed in [false, true] {
        Runner::seeded(22).start(|context| async move {
            let params = Params { addressed, ..params(20, 1) };
            let (mut net, mut bag) = (Net::new(context, params, 5, 4).await, Bag::default());
            net.rule(|from, _, what, _| holds_posts(&[3], from, what));
            net.start_all(0..5).await;
            bag.take(&net.keys(3).await);
            let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
            let (term, offered) = (net.term(&net.genesis), change.names.values()[4].clone().unwrap());
            net.reach(&[0], 1).await;
            net.say(3, &[0, 1, 2], &Message::Item(term.domain, post(&bag, &term, 3, &offered, addressed)));
            net.pass(&[0, 1, 2], 0).await;
            let seated = net.status(0).await.unwrap().members.values()[3] == offered;
            let approvals = async |change: &Change<Id>| {
                let mut count = 0;
                for i in 0..3 {
                    count += usize::from(net.node(i).approve(change.clone()).await.is_some());
                }
                count
            };
            let (first, again) = (approvals(&change).await, net.change(1, &[0, 1, 2, 3, 4], &[4]).await);
            let gave = format!(
                "the copy is seated {}, honest approvals for the offer {first}, for a new offer {}",
                yes(seated),
                approvals(&again).await,
            );
            let wanted = if addressed {
                "the copy is seated no, honest approvals for the offer 3, for a new offer 3"
            } else {
                "the copy is seated yes, honest approvals for the offer 0, for a new offer 3"
            };
            let name =
                if addressed { "where a post needs the new key's signature" } else { "with plain posts" };
            played(&format!("a copy of an offered key, {name}"), &gave, wanted);
        });
    }
}

/// Member 0 loses power at the moment at which its post leaves, and its key store keeps what it held then. It returns
/// when the post is final. After the turn the corrupt member 3 falls silent.
#[test]
fn a_crash_as_the_post_leaves() {
    Runner::seeded(23).start(|context| async move {
        let mut net = Net::new(context, params(20, 2), 4, 4).await;
        let (disk, held) = (net.context.child("disk"), Arc::new(Mutex::new(Files::new())));
        let kept = held.clone();
        net.rule(move |from, _, what, _| {
            let mut kept = kept.lock();
            if from == 0 && is_post(what) && kept.is_empty() {
                let file = |name: &[u8]| {
                    ("keys-0".into(), name.to_vec(), disk.logical_blob("keys-0", name).unwrap())
                };
                *kept = vec![file(b"left"), file(b"right")];
            }
            true
        });
        net.start_all(0..4).await;
        assert!(net.sees(20, |log| !log.posts(0).is_empty()).await);
        net.stop(0).await;
        let files = held.lock().clone();
        net.put_keys(0, &files).await;
        assert!(lands(&net, 1, 0, &net.log(|log| log.posts(0))[0].1, 10).await);
        net.start(0, false).await;
        net.pass(&[0, 1, 2, 3], 0).await;
        net.stop(3).await;
        let signer = net.status(0).await.unwrap().signer;
        net.sleep(1000).await;
        let gave = format!("it holds the listed key {}, later blocks {}", yes(signer), net.grows(1).await);
        played(
            "a crash at the post, then one silent member",
            &gave,
            "it holds the listed key yes, later blocks some",
        );
    });
}

/// The posts of some honest members are late for the first epoch. Then all messages arrive, and the corrupt member 3
/// falls silent in the first play. Nobody is corrupt in the second.
#[test]
fn posts_are_late() {
    for (late, silent) in [(&[0][..], true), (&[0, 1][..], false)] {
        Runner::seeded(24).start(|context| async move {
            let mut net = Net::new(context, params(10, 1), 4, 4).await;
            net.rule(move |from, _, what, log| log.at(9).count() > 0 || holds_posts(late, from, what));
            net.start_all(0..4).await;
            net.pass(&[0, 1, 2, 3], 0).await;
            if silent {
                net.stop(3).await;
            }
            net.sleep(1000).await;
            let gave = format!("later blocks {}", net.grows(2).await);
            let name = if silent { "one late post, one silent member" } else { "two late posts" };
            played(&format!("{name} among four"), &gave, "later blocks some");
        });
    }
}

/// Seven members, of which 5 and 6 are corrupt. The posts of members 2 to 4 are dropped in the first epoch.
#[test]
fn posts_are_censored() {
    Runner::seeded(25).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(12, 1), 7, 7).await, Bag::default());
        net.rule(|from, _, what, log| log.at(11).count() > 0 || holds_posts(&[2, 3, 4], from, what));
        net.start_all(0..7).await;
        net.pass(&[0, 1, 5, 6], 0).await;
        bag.take(&net.keys(5).await);
        bag.take(&net.keys(6).await);
        let members = net.status(1).await.unwrap().members;
        let seers = if members.len() < 7 { vec![0] } else { vec![0, 2] };
        let forked = net.forks(&bag, 1, seers, |_, _| true).await;
        let gave = format!(
            "next members {}, of them corrupt {}, {forked}", members.len(), bag.count(&members)
        );
        played(
            "three posts of seven are dropped",
            &gave,
            "next members 7, of them corrupt 2, votes on a skipped block 4 of 5, two blocks pass at one height no",
        );
    });
}

/// Nobody is corrupt. In the second play all messages are lost for 6 s from the fifth block on.
#[test]
fn a_long_delay() {
    for delayed in [false, true] {
        Runner::seeded(26).start(|context| async move {
            let mut net = Net::new(context, params(10, 1), 4, 4).await;
            net.start_all(0..4).await;
            net.reach(&[0], 5).await;
            net.rule(move |_, _, _, _| !delayed);
            net.sleep(6000).await;
            net.rule(|_, _, _, _| true);
            net.sleep(1000).await;
            let blocks = net.grows(0).await;
            let mut keyless = 0;
            for i in 0..4 {
                let (mut disk, status) = (Bag::default(), net.status(i).await.unwrap());
                disk.take(&net.keys(i).await);
                keyless += usize::from(status.entered && !disk.holds(&status.members.values()[i]));
            }
            let gave = format!("members with no key {keyless}, later blocks {blocks}");
            let name = if delayed { "all messages are lost for 6 s" } else { "timely links" };
            played(name, &gave, "members with no key 0, later blocks some");
        });
    }
}

/// The post of member 0 is dropped in the first term, so its key is carried. In the second term the corrupt leader 3
/// is given the old post, and the new one is held back for a time.
#[test]
fn a_post_of_an_earlier_term() {
    Runner::seeded(27).start(|context| async move {
        let mut net = Net::new(context, params(20, 1), 4, 4).await;
        net.rule(|from, _, what, _| holds_posts(&[0], from, what));
        net.start_all(0..4).await;
        net.pass(&[0, 1, 2, 3], 0).await;
        let old = net.log(|log| log.posts(0))[0].1.clone();
        let counts = net.pool(3, 0, old.clone()).await;
        assert_eq!(lands(&net, 1, 19, &old, 2).await, counts);
        net.rule(|_, _, _, _| true);
        net.pass(&[0, 1, 2], 19).await;
        let signer = net.status(0).await.unwrap().signer;
        let gave =
            format!("the old post counts {}, the member holds its next key {}", yes(counts), yes(signer));
        played(
            "a post is replayed one term later",
            &gave,
            "the old post counts no, the member holds its next key yes",
        );
    });
}

/// Seven members, of which 6 is corrupt, in terms of two epochs. The key store of member 0 is read once, early in the
/// first term. In each term the corrupt leader is given a post of the thief for that place, in the first epoch, where
/// the member has drawn no key yet, or in the control after the member's post. In the first play the member then starts
/// on empty stores and offers a key, which a change lists.
#[test]
fn one_read_of_a_disk() {
    for first in [true, false] {
        Runner::seeded(28).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(16, 2), 7, 7).await, Bag::default());
            net.start_all(0..7).await;
            net.reach(&[0], 2).await;
            bag.take(&net.keys(0).await);
            let (mut origin, mut held) = (net.genesis.clone(), 0);
            for round in 0..4u8 {
                let term = net.term(&origin);
                net.reach(&[6], origin.header().height + if first { 3 } else { 24 }).await;
                if bag.holds(&term.members.values()[0]) {
                    let own = bag.add([round + 1; 32]);
                    let item = post(&bag, &term, 0, &own, false);
                    assert_eq!(net.pool(6, 0, item.clone()).await, first);
                    assert!(!first || lands(&net, 1, origin.header().height, &item, 5).await);
                }
                if round == 3 {
                    break;
                }
                net.pass(&[1, 2, 3, 4, 5, 6], origin.header().height).await;
                let status = net.status(1).await.unwrap();
                held += usize::from(bag.holds(&status.members.values()[0]));
                origin = net.block(1, status.origin.height).await;
            }
            let gave = format!("later terms in which the thief holds the place {held} of 3");
            if !first {
                return played(
                    "the member posts first",
                    &gave,
                    "later terms in which the thief holds the place 0 of 3",
                );
            }
            net.stop(0).await;
            net.empty(0);
            net.put_keys(0, &Files::new()).await;
            net.start(0, true).await;
            let change = net.change(1, &[0, 1, 2, 3, 4, 5, 6], &[0]).await;
            assert!(net.submit(&change, &[1, 2, 3, 4, 5]).await);
            net.pass(&[0, 1], origin.header().height).await;
            let gave = format!("{gave}, a change heals {}", yes(net.status(0).await.unwrap().signer));
            let wanted = "later terms in which the thief holds the place 3 of 3, a change heals yes";
            played("the thief posts first", &gave, wanted);
        });
    }
}

/// Nobody is corrupt. The key stores of members 0 and 1 are read early in the first and in the second term, before a next
/// key is drawn. After each read the posts of the member are dropped, or in the control delivered.
#[test]
fn reads_in_two_terms() {
    for dropped in [true, false] {
        Runner::seeded(29).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(10, 2), 4, 4).await, Bag::default());
            net.rule(move |from, _, what, _| !dropped || holds_posts(&[0], from, what));
            net.start_all(0..4).await;
            net.reach(&[0], 2).await;
            bag.take(&net.keys(0).await);
            net.pass(&[0, 1, 2, 3], 0).await;
            bag.take(&net.keys(1).await);
            net.rule(move |from, _, what, _| !dropped || holds_posts(&[0, 1], from, what));
            net.reach(&[0, 1, 2, 3], 42).await;
            let status = net.status(3).await.unwrap();
            let forked = net
                .forks(&bag, 3, vec![2], move |from, what| !dropped || holds_posts(&[0, 1], from, what))
                .await;
            let gave = format!(
                "the turn that is due has come {}, read keys in office {}, {forked}",
                yes(status.origin.height == 39),
                bag.count(&status.members),
            );
            let wanted = if dropped {
                "the turn that is due has come no, read keys in office 2, votes on a skipped block 3 of 3, two blocks pass at one height yes"
            } else {
                "the turn that is due has come yes, read keys in office 0, votes on a skipped block 1 of 3, two blocks pass at one height no"
            };
            played(
                if dropped { "two reads, posts dropped" } else { "two reads, posts delivered" },
                &gave,
                wanted,
            );
        });
    }
}

/// On the rules alone, with the test that validators run on each block. Four members admit a fifth and then drop it.
/// Member 0 signs a post in the first term, and leaders take no post. The bag `all` stands for the honest members, and
/// the adversary only brings items of the first term again in the third, where the old post stands beside a new change
/// that keeps the names and brings a turn.
#[test]
fn a_committee_returns() {
    Runner::seeded(30).start(|context| async move {
        let (net, mut all) = (Net::new(context, params(4, 0), 5, 4).await, Bag::default());
        for i in 0..5 {
            all.add(harness::seed::fixed("first", i));
        }
        let names = |n: usize, new: Option<VoteKey>| {
            Map::from_iter_dedup((0..n).map(|i| (net.ids[i].clone(), new.clone().filter(|_| i == 4))))
        };
        let approved = |term: &Term<Id>, change: Change<Id>| {
            let q = chain_core::committee::quorum(term.members.len());
            let approvals = list(term, q, all.sign(term, &vote::change(&change.digest())));
            Item::Change { change, approvals }
        };
        // One epoch from a turn: a block with these items, another one, and the last block.
        let epoch = |origin: &Block<Id>, items: [Vec<Item<Id>>; 2]| {
            let (mut state, mut parent) = (State::fresh(net.term(origin)), origin.clone());
            let from = usize::from(origin.header().height == 0);
            for items in [vec![]].into_iter().chain(items).chain([vec![]]).skip(from) {
                let height = parent.header().height + 1;
                let named = if height % 4 == 3 { Some(state.turn(&net.params, height / 4)?) } else { None };
                let (digest, domain) = (parent.header().digest(), state.term.domain);
                let block = Block::new(&net.params, height, digest, domain, items, named, Bytes::new())?;
                state = state.step(&net.params, parent.header(), block.header(), block.items(), block.named(), &[])?;
                parent = block;
            }
            Some(parent)
        };
        let first = net.term(&net.genesis);
        let joins = Change { sequence: 1, names: names(5, Some(key(&harness::seed::fixed("first", 4)))) };
        let places = joins.names.map_values(|_, _| key(&harness::seed::fixed("first", 4)));
        let places = Term { members: places, ..net.term(&net.genesis) };
        let signature = all.sign(&places, &vote::ready(&joins.digest()))[&Participant::new(4)].clone();
        let ready = Item::Ready { position: 4, extra: Bytes::new(), signature };
        let (joins, posted) = (approved(&first, joins), post(&all, &first, 0, &key(&[9; 32]), false));
        let second = epoch(&net.genesis, [vec![joins.clone()], vec![ready.clone()]]);
        let leaves = |turn: &Block<Id>| approved(&net.term(turn), Change { sequence: 1, names: names(4, None) });
        let third = second.as_ref().and_then(|turn| epoch(turn, [vec![leaves(turn)], vec![]]));
        let third = third.filter(|turn| turn.named() == net.genesis.named());
        let again = |items| third.as_ref().and_then(|turn| epoch(turn, items)).and_then(|turn| turn.named().cloned());
        let stays = third.as_ref().map(|turn| approved(&net.term(turn), Change { sequence: 1, names: names(4, None) }));
        assert_eq!(again([Vec::from_iter(stays.clone()), vec![]]).is_some(), third.is_some());
        let (returns, seats) = (again([vec![joins], vec![ready]]), again([Vec::from_iter(stays), vec![posted]]));
        // The attestations that the four members gave for the first turn.
        let back = second.as_ref().zip(third.as_ref()).is_some_and(|(old, now)| {
            let given = all.sign(&first, &vote::attestation(3, &old.header().digest()));
            net.client(now).turn(old.header(), &list(&first, 3, given), &net.encoded(old))
        });
        let gave = format!(
            "the committee returns byte for byte {}, the dropped member returns on old approvals {}, an old post seats its key {}, a client goes back to the first turn {}",
            yes(third.is_some()),
            yes(returns.is_some_and(|members| members.len() == 5)),
            yes(seats.is_some_and(|members| members.values()[0] == key(&[9; 32]))),
            yes(back),
        );
        let wanted = "the committee returns byte for byte no, the dropped member returns on old approvals no, an old post seats its key no, a client goes back to the first turn no";
        played("one member joins and leaves, and no post is taken", &gave, wanted);
    });
}
