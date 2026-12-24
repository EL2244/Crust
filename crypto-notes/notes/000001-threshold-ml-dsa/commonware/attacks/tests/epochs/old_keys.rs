//! Vote keys that are read after their term, against the nodes of chain-epochs and the client of chain-core.

use crate::net::{Bag, Net, What, attests, is_post, params, skips, stuck, yes};
use chain_attacks::played;
use chain_core::vote::{attestation, post};
use chain_epochs::{rules::Item, wire::Message};
use commonware_runtime::{Runner as _, deterministic::Runner};

const ALL: [usize; 4] = [0, 1, 2, 3];

/// Four members, of which 3 is corrupt, and a follower with no seat. One block is notarized in the sight of member 0
/// alone, which votes to finalize it, and the others skip its view. Members 0 and 1 pass the turn at height 5 and
/// erase. Member 2 is kept from taking the turn, and its key store is read afterwards. In the control it passes first.
#[test]
fn late_keys() {
    for (height, late) in [(3, true), (3, false), (5, true), (5, false)] {
        Runner::seeded(1).start(|context| async move {
            let (mut net, mut bag, follower) = (Net::new(context, params(6, 1), 5, 4).await, Bag::default(), 4);
            net.rule(move |from, to, what, log| {
                let cut = (from == follower || to == follower) && log.at(height).count() > 1;
                skips(height, &[0], from, to, what, log) && (!late || stuck(2, 5, to, what, log)) && !cut
            });
            net.start_all(0..5).await;
            net.reach(&[3], 1).await;
            bag.take(&net.keys(3).await);
            net.pass(&[0, 1], 0).await;
            if !late {
                net.pass(&[2], 0).await;
            }
            net.stop(2).await;
            bag.take(&net.keys(2).await);

            let (genesis, skipped) = (net.genesis.clone(), net.log(|log| log.at(height).next().unwrap().1.clone()));
            let kept = net.block(0, height).await;
            assert_ne!(kept.header().digest(), skipped.header().digest());
            let (proposal, list) = net.complete(&bag, &net.term(&genesis), &skipped).unwrap();
            let (view, parent) = (proposal.round.view().get(), proposal.parent.get());
            let passes = net.client(&genesis).finalized(skipped.header(), view, parent, &list);
            net.show(&[follower], &skipped, proposal, list).await;
            let misled = net.within(2, &[follower], |s| s.tip.digest() == skipped.header().digest()).await;
            let digest = skipped.header().digest();
            net.attest(&[follower], skipped.header(), bag.sign(&net.term(&genesis), &attestation(height, &digest)));
            let entered = net.within(2, &[follower], |s| s.entered && s.origin.digest() == digest).await;
            let mut gave = format!(
                "old keys {}, its finalization passes {}, a lagging node takes it {}, a client steps to it {}",
                bag.count(genesis.named().unwrap()),
                yes(passes),
                yes(misled),
                yes(net.client_steps(&bag, &genesis, &skipped)),
            );
            if height == 5 {
                let turns = [&skipped, &net.own_turn(&genesis, 5)].map(|turn| yes(net.client_turns(&bag, &genesis, turn)));
                gave += &format!(", the node enters its term {}, a client turns to it {}, or to a turn of the thief {}", yes(entered), turns[0], turns[1]);
            }
            let wanted = match (height, late) {
                (3, true) => "old keys 2, its finalization passes yes, a lagging node takes it yes, a client steps to it yes",
                (3, false) => "old keys 1, its finalization passes no, a lagging node takes it no, a client steps to it no",
                (_, true) => "old keys 2, its finalization passes yes, a lagging node takes it yes, a client steps to it no, the node enters its term no, a client turns to it no, or to a turn of the thief no",
                (_, false) => "old keys 1, its finalization passes no, a lagging node takes it no, a client steps to it no, the node enters its term no, a client turns to it no, or to a turn of the thief no",
            };
            let block = if height == 5 { "a skipped turn" } else { "a skipped block inside the term" };
            let read = if late { "one key read late" } else { "no key read late" };
            played(&format!("{block}, {read}"), &gave, wanted);
        });
    }
}

/// Nobody is corrupt. All key stores are read three terms later, and the thief attests a first turn of its own.
#[test]
fn disks_read_terms_later() {
    Runner::seeded(2).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(6, 1), 4, 4).await, Bag::default());
        net.start_all(ALL).await;
        net.pass(&ALL, 16).await;
        for i in ALL {
            bag.take(&net.keys(i).await);
        }
        assert_eq!(bag.count(&net.status(0).await.unwrap().members), 4);
        let gave = rival(&net, &bag);
        played(
            "all key stores read after the third turn",
            &gave,
            "keys of the first term 0, a client turns to a rival no",
        );
    });
}

fn rival(net: &Net, bag: &Bag) -> String {
    let turns = net.client_turns(bag, &net.genesis, &net.own_turn(&net.genesis, net.params.length - 1));
    let count = bag.count(net.genesis.named().unwrap());
    format!("keys of the first term {count}, a client turns to a rival {}", yes(turns))
}

/// Nobody is corrupt. Attestations reach only some members, which pass the turn and erase. Then all key stores are read.
#[test]
fn few_erasures() {
    for (n, erased) in [(4, 1), (4, 2), (7, 2), (7, 3)] {
        Runner::seeded(3).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(10, 1), n, n).await, Bag::default());
            net.rule(move |_, to, what, _| to < erased || !attests(what));
            net.start_all(0..n).await;
            net.pass(&Vec::from_iter(0..erased), 0).await;
            for i in 0..n {
                bag.take(&net.keys(i).await);
            }
            let turns = yes(erased == (n - 1) / 3);
            let wanted = format!("keys of the first term {}, a client turns to a rival {turns}", n - erased);
            played(&format!("{erased} of {n} erase"), &rival(&net, &bag), &wanted);
        });
    }
}

/// Member 3 is corrupt. In the first epoch the network drops all posts, and each honest proposal with items, since a
/// leader takes its own post. All key stores are read once the first turn is passed.
#[test]
fn posts_dropped_before_a_turn() {
    Runner::seeded(4).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(6, 1), 4, 4).await, Bag::default());
        net.rule(|from, _, what, log| match what {
            _ if log.at(5).count() > 0 => true,
            What::Block(block) => from == 3 || block.items().is_empty(),
            What::Fetch => false,
            other => !is_post(other),
        });
        net.start_all(ALL).await;
        bag.take(&net.keys(3).await);
        net.pass(&ALL, 0).await;
        for i in ALL {
            bag.take(&net.keys(i).await);
        }
        let first = net.node(0).turn_above(0).await.unwrap().header.height;
        let gave = format!("first turn at height {first}, {}", rival(&net, &bag));
        let wanted = "first turn at height 11, keys of the first term 1, a client turns to a rival no";
        played("no honest post enters the first epoch", &gave, wanted);
    });
}

/// A leader takes its own post, so proposals with items of these two members are dropped too, and so are all requests
/// for blocks.
fn holds_posts_of_1_and_3(net: &Net) {
    net.rule(|from, _, what, _| match what {
        What::Block(block) => from != 1 && from != 3 || block.items().is_empty(),
        What::Fetch => false,
        other => !(is_post(other) && (from == 1 || from == 3)),
    });
}

async fn lists_the_key_of_0(net: &mut Net, bag: &Bag) {
    let term = net.term(&net.genesis);
    let key = term.members.values()[0].clone();
    let signature = bag.sign(&term, &post(key.bytes())).into_values().next().unwrap();
    let item = Item::Post { index: 3, key, extra: Default::default(), signature, own: None };
    net.sleep(30).await;
    net.say(3, &[0, 1, 2], &Message::Item(term.domain, item));
}

/// Member 3 is corrupt and posts a copy of the running key of member 0 as its next key. The post of member 1 is
/// dropped, so its key is carried. After the turn the key stores of members 0 and 1 are read.
#[test]
fn a_running_key_is_listed_by_another() {
    Runner::seeded(5).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(6, 1), 4, 4).await, Bag::default());
        holds_posts_of_1_and_3(&net);
        net.start_all(ALL).await;
        bag.take(&net.keys(3).await);
        lists_the_key_of_0(&mut net, &bag).await;
        let term = net.term(&net.genesis);
        let copied = term.members.values()[0].clone();
        net.pass(&[0, 1, 2], 0).await;
        let next = net.status(0).await.unwrap().members;
        assert!(next.values()[3] == copied && next.values()[1] == term.members.values()[1]);
        let mut disk = Bag::default();
        disk.take(&net.keys(0).await);
        bag.take(&net.keys(0).await);
        bag.take(&net.keys(1).await);
        let gave =
            format!("the copied key is still stored {}, {}", yes(disk.holds(&copied)), rival(&net, &bag));
        let wanted =
            "the copied key is still stored no, keys of the first term 2, a client turns to a rival no";
        played("a cheater lists an honest running key", &gave, wanted);
    });
}

/// Member 3 is corrupt and posts a copy of the running key of member 0, or nothing. The post of member 1 is dropped.
#[test]
fn a_copy_beside_a_dropped_post() {
    for copies in [true, false] {
        Runner::seeded(8).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(6, 1), 4, 4).await, Bag::default());
            holds_posts_of_1_and_3(&net);
            net.start_all(ALL).await;
            bag.take(&net.keys(3).await);
            if copies {
                lists_the_key_of_0(&mut net, &bag).await;
            }
            net.reach(&[0], 18).await;
            let gave =
                format!("a turn within three epochs {}", yes(net.status(0).await.unwrap().origin.height > 0));
            let name = if copies { "a cheater posts a copy" } else { "a cheater posts nothing" };
            played(
                &format!("{name} beside one dropped post"),
                &gave,
                &format!("a turn within three epochs {}", yes(copies)),
            );
        });
    }
}

/// Member 3 is corrupt, the key of member 1 is carried, and member 2 hears nothing from the last block on, or in the
/// control hears the others. Requests for blocks are dropped. The next term runs. Then the key stores of members 1 and 2 are read.
#[test]
fn progress_beside_old_keys() {
    for lags in [true, false] {
        Runner::seeded(7).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(10, 1), 4, 4).await, Bag::default());
            net.rule(move |from, to, what, log| match what {
                _ if lags && to == 2 && log.at(9).count() > 0 => false,
                What::Block(block) => from != 1 || block.items().is_empty(),
                What::Fetch => false,
                other => from != 1 || !is_post(other),
            });
            net.start_all(ALL).await;
            bag.take(&net.keys(3).await);
            net.reach(&[0, 1, 3], 13).await;
            let mut own = Bag::default();
            own.take(&net.keys(0).await);
            assert_eq!(own.count(net.genesis.named().unwrap()), 0);
            bag.take(&net.keys(1).await);
            bag.take(&net.keys(2).await);
            let wanted = format!(
                "keys of the first term {}, a client turns to a rival {}",
                2 + usize::from(lags),
                yes(lags)
            );
            let name = if lags { "one member lags" } else { "no member lags" };
            played(&format!("four blocks of the next term are final, {name}"), &rival(&net, &bag), &wanted);
        });
    }
}

/// A term lasts four epochs. A key store is read once, in the first of them.
#[test]
fn an_early_image() {
    Runner::seeded(6).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(6, 4), 4, 4).await, Bag::default());
        net.start_all(ALL).await;
        net.reach(&[0], 3).await;
        bag.take(&net.keys(0).await);
        net.pass(&ALL, 0).await;
        let gave = format!("keys of the next term {}", bag.count(&net.status(0).await.unwrap().members));
        played("one key store read early in a long term", &gave, "keys of the next term 0");
    });
}
