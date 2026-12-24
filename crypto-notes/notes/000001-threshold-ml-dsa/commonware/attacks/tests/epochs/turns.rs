//! Rival turns and lagging members, against the nodes of chain-epochs and the client of chain-core.

use crate::net::{Bag, Id, Log, Net, What, attests, is_post, list, params, skips, stuck, yes};
use chain_attacks::played;
use chain_core::vote;
use chain_epochs::{Block, wire::Message};
use chain_scheme::List;
use commonware_consensus::simplex::types::{Certificate, Notarization, Nullification};
use commonware_runtime::{Runner as _, deterministic::Runner};

const LAST: u64 = 11;

/// Whether a message touches a peer that is cut off from the moment at which a second block is proposed at a height.
fn cut(peers: &[usize], height: u64, from: usize, to: usize, log: &Log) -> bool {
    peers.contains(&from) != peers.contains(&to) && log.at(height).count() > 1
}

/// Shows the skipped turn to lagging nodes, with a finalization from old votes and the keys in the bag, and with
/// the attestations that these keys give.
async fn mislead(net: &mut Net, bag: &Bag, lagging: &[usize]) -> Block<Id> {
    let (term, rival) = (net.term(&net.genesis), net.log(|log| log.at(LAST).next().unwrap().1.clone()));
    let (proposal, list) = net.complete(bag, &term, &rival).unwrap();
    net.show(lagging, &rival, proposal, list).await;
    let digest = rival.header().digest();
    assert!(net.within(5, lagging, |s| s.tip.height >= LAST && s.origin.digest() == digest).await);
    net.attest(lagging, rival.header(), bag.sign(&term, &vote::attestation(LAST, &digest)));
    rival
}

/// Seven members, of which 5 and 6 are corrupt. A change seats members 4 and 5 and the newcomers 7 and 8. Members 0
/// and 1 vote to finalize a last block that the others skip. Then 4, 7 and 8 are cut off, members 0 to 2 pass the true
/// turn and erase, and the key store of member 3, which is kept from taking the turn, is read.
#[test]
fn the_next_committee_lags() {
    let wanted = "the turns share a domain no, final blocks above the rival turn none, a client on the true turn takes them no, a client at genesis turns to the rival no";
    lags("three of the four next members lag, a third key is read after 3 erasures", false, wanted);
}

/// The same, but member 2 is cut off too, and member 3 attests the true turn and hears no attestation. Its key store is
/// read after two erasures, which breaks the premise on the first term and not on the second.
#[test]
fn an_early_leak_misleads_newcomers() {
    let wanted = "the turns share a domain no, final blocks above the rival turn some, a client on the true turn takes them no, a client at genesis turns to the rival yes";
    lags("three of the four next members lag, a third key is read after 2 erasures", true, wanted);
}

fn lags(name: &'static str, early: bool, wanted: &'static str) {
    Runner::seeded(11).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(12, 0), 9, 7).await, Bag::default());
        let (lagging, erasing): (&[usize], &[usize]) =
            if early { (&[2, 4, 7, 8], &[0, 1]) } else { (&[4, 7, 8], &[0, 1, 2]) };
        net.rule(move |from, to, what, log| {
            let kept = if early { to != 3 || !attests(what) } else { stuck(3, LAST, to, what, log) };
            skips(LAST, &[0, 1], from, to, what, log) && !cut(lagging, LAST, from, to, log) && kept
        });
        net.start_all(0..9).await;
        bag.take(&net.keys(5).await);
        bag.take(&net.keys(6).await);
        let change = net.change(1, &[4, 5, 7, 8], &[7, 8]).await;
        assert!(net.submit(&change, &[0, 1, 2, 3, 4]).await);
        net.pass(erasing, 0).await;
        bag.take(&net.keys(3).await);
        let (genesis, turn) = (net.genesis.clone(), net.block(0, LAST).await);
        assert_eq!(bag.count(genesis.named().unwrap()), 3);
        let rival = mislead(&mut net, &bag, lagging).await;
        assert_eq!(rival.header().next, turn.header().next);
        net.sleep(5000).await;

        let mut client = net.client(&genesis);
        let attested = net.log(|log| log.attestations(&turn.header().digest()));
        assert!(client.turn(turn.header(), &list(&net.term(&genesis), 5, attested), &net.encoded(&turn)));
        let newest = net.node(7).finalized().await.unwrap();
        let gave = format!(
            "the turns share a domain {}, final blocks above the rival turn {}, a client on the true turn takes them {}, a client at genesis turns to the rival {}",
            yes(net.term(&turn).domain == net.term(&rival).domain),
            if newest.header.height > LAST { "some" } else { "none" },
            yes(client.step(&newest.header, newest.view, newest.parent, &newest.list)),
            yes(net.client_turns(&bag, &genesis, &rival)),
        );
        played(name, &gave, wanted);
    });
}

/// Seven members, of which 5 and 6 are corrupt, stay in office. Member 3 attests the true turn and hears no attestation.
/// Its key store is read once the members below `erased` have passed the turn. The other honest members are cut off.
#[test]
fn a_key_leaks_before_enough_have_erased() {
    for erased in [2, 3] {
        Runner::seeded(12).start(|context| async move {
            let (mut net, mut bag) = (Net::new(context, params(12, 1), 7, 7).await, Bag::default());
            let lagging: &[usize] = if erased == 2 { &[2, 4] } else { &[4] };
            net.rule(move |from, to, what, log| {
                skips(LAST, &[0, 1], from, to, what, log)
                    && !cut(lagging, LAST, from, to, log)
                    && !(to == 3 && attests(what))
            });
            net.start_all(0..7).await;
            bag.take(&net.keys(5).await);
            bag.take(&net.keys(6).await);
            net.pass(&Vec::from_iter(0..erased), 0).await;
            bag.take(&net.keys(3).await);
            let (genesis, turn) = (net.genesis.clone(), net.block(0, LAST).await);
            let rival = mislead(&mut net, &bag, lagging).await;
            net.sleep(2000).await;
            let both = [&turn, &rival].map(|turn| net.client_turns(&bag, &genesis, turn));
            let gave = format!("turns that a client takes {}", both.iter().filter(|taken| **taken).count());
            let wanted = format!("turns that a client takes {}", if erased == 2 { 2 } else { 1 });
            played(&format!("the third key is read after {erased} erasures among seven"), &gave, &wanted);
        });
    }
}

/// Member 4 lags, is misled, meets the true turn and stops. It then starts on an empty chain store, as the rules ask.
async fn comes_back(net: &mut Net, walk: bool) -> bool {
    net.rule(|_, to, what, _| to != 4 || matches!(what, What::Gossip(_)));
    for _ in 0..100 {
        if net.status(4).await.is_none() {
            break;
        }
        net.sleep(100).await;
    }
    assert!(net.status(4).await.is_none(), "the misled member stops");
    net.stop(4).await;
    net.empty(4);
    net.rule(|_, _, _, _| true);
    net.start(4, walk).await;
    net.within(10, &[4], |s| s.entered && s.origin.height >= LAST && s.signer).await
}

/// The two turns stand on different parents. The post of member 4 arrives after the false parent and before the true
/// one, so the rival turn lists its old key and the true turn its new one.
#[test]
fn the_rival_turn_lists_another_key() {
    Runner::seeded(13).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(12, 1), 7, 7).await, Bag::default());
        // At the height below, the false parent comes from member 6 and the true one from 3. Other proposals are dropped.
        let by = |log: &Log, from: usize| log.at(LAST - 1).find(|(i, _)| *i == from).map(|(_, b)| b.header().digest());
        net.rule(move |from, to, what, log| {
            let (parent, late) = (by(log, 6), log.at(LAST).count() > 0);
            let on_parent = |block: &Block<Id>| Some(block.header().parent) == parent;
            let view = parent.and_then(|parent| log.view_of(&parent)).map(|(p, ..)| p.round.view().get());
            let passes = match what {
                What::Notarize(p, ..) if Some(p.payload.0) == parent => from == 6,
                What::Notarization(p) => Some(p.payload.0) != parent,
                What::Nullify(_, v, ..) => Some(*v) != view,
                What::Block(block) if block.header().height == LAST - 1 && parent.is_none() => from == 6,
                What::Block(block) => !(late && on_parent(block)) && (from != 4 || block.items().is_empty()),
                What::Fetch => by(log, 3).is_some(),
                other => late || from != 4 || !is_post(other),
            };
            passes
                && skips(LAST, &[0, 1], from, to, what, log)
                && !((from == 4 || to == 4) && by(log, 3).is_some())
                && stuck(3, LAST, to, what, log)
        });
        net.start_all(0..7).await;
        bag.take(&net.keys(5).await);
        bag.take(&net.keys(6).await);
        // All vote for it and time out. Five members then see it notarized, too late to finalize it, and build on it.
        let round = |log: &Log| log.view_of(&by(log, 6)?);
        assert!(net.sees(10, |log| round(log).is_some_and(|(.., nullify)| nullify.len() == 7)).await);
        let (term, (proposal, notarize, nullify)) = (net.term(&net.genesis), net.log(round).unwrap());
        let (at, certificate) = (proposal.round, List::new(list(&term, 5, notarize)).unwrap());
        net.certify(&[0, 1, 2, 5, 6], Certificate::Notarization(Notarization { proposal, certificate }));
        assert!(net.sees(5, |log| log.at(LAST).count() > 0).await);
        let certificate = List::new(list(&term, 5, nullify)).unwrap();
        net.certify(&[0, 1, 2, 3, 4, 5, 6], Certificate::Nullification(Nullification { round: at, certificate }));
        net.pass(&[0, 1, 2], 0).await;
        bag.take(&net.keys(3).await);
        let turn = net.block(0, LAST).await;
        let rival = mislead(&mut net, &bag, &[4]).await;
        let listed = |turn: &Block<Id>| turn.named().unwrap().values()[4].clone();
        assert!(listed(&rival) == net.genesis.named().unwrap().values()[4] && listed(&turn) != listed(&rival));
        let mut disk = Bag::default();
        disk.take(&net.keys(4).await);
        let signs = comes_back(&mut net, true).await;
        let gave = format!(
            "it holds the key of the true turn {}, it holds the key of the rival {}, it votes once it meets the true turn {}",
            yes(disk.holds(&listed(&turn))),
            yes(disk.holds(&listed(&rival))),
            yes(signs),
        );
        let wanted = "it holds the key of the true turn yes, it holds the key of the rival yes, it votes once it meets the true turn yes";
        played("a lagging member is shown a late rival", &gave, wanted);
    });
}

/// The post of member 4 never arrives, so both turns carry its key. After it has stopped, it replays the chain.
#[test]
fn a_misled_member_replays_the_chain() {
    Runner::seeded(14).start(|context| async move {
        let (mut net, mut bag) = (Net::new(context, params(12, 1), 7, 7).await, Bag::default());
        net.rule(move |from, to, what, log| {
            let own = from == 4 && (is_post(what) || matches!(what, What::Block(b) if !b.items().is_empty()));
            skips(LAST, &[0, 1], from, to, what, log)
                && !own
                && !(from == 4 && matches!(what, What::Fetch))
                && !cut(&[4], LAST, from, to, log)
                && stuck(3, LAST, to, what, log)
        });
        net.start_all(0..7).await;
        bag.take(&net.keys(5).await);
        bag.take(&net.keys(6).await);
        net.pass(&[0, 1, 2], 0).await;
        bag.take(&net.keys(3).await);
        mislead(&mut net, &bag, &[4]).await;
        assert!(comes_back(&mut net, false).await);
        let mut signed = net.log(|log| {
            let own = |(from, what): &(usize, What)| match what {
                What::Gossip(Message::Attest(a)) if *from == 4 && a.index == 4 && a.height == LAST => {
                    Some(a.digest)
                }
                _ => None,
            };
            log.sent.iter().filter_map(own).collect::<Vec<_>>()
        });
        signed.sort();
        signed.dedup();
        let gave = format!("headers that it attests at the height of the turn {}", signed.len());
        played(
            "a misled member with a carried key",
            &gave,
            "headers that it attests at the height of the turn 1",
        );
    });
}

/// Four members hand over to four others, and nobody is corrupt. After the turn the network parts the two groups, and
/// drops the proposals of member 7, so that equal heights fall in other views and hold other blocks.
#[test]
fn a_committee_beside_its_successor() {
    Runner::seeded(15).start(|context| async move {
        let mut net = Net::new(context, params(12, 0), 8, 4).await;
        net.rule(|from, to, what, log| {
            (from < 4) == (to < 4) && !(from == 7 && matches!(what, What::Block(_) | What::Notarize(..)))
                || match what {
                    What::Notarize(p, ..) | What::Finalize(p, ..) => p.round.epoch().get() == 0,
                    What::Notarization(p) | What::Finalization(p) => p.round.epoch().get() == 0,
                    What::Nullify(epoch, ..) | What::Nullification(epoch) => *epoch == 0,
                    What::Block(block) => block.header().height <= LAST,
                    What::Fetch => log.at(LAST).count() == 0,
                    What::Gossip(_) => true,
                }
        });
        net.start_all(0..8).await;
        let change = net.change(1, &[4, 5, 6, 7], &[4, 5, 6, 7]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[4], LAST + 4).await;
        let new = net.block(4, LAST + 2).await;
        let old = net.node(0).block(LAST + 2).await.map(|block| block.inner().clone());
        let forked = old.is_some_and(|old| old.header().digest() != new.header().digest());
        let newest = net.node(0).finalized().await.unwrap();
        let turn = net.block(0, LAST).await;
        let takes = [&net.genesis, &turn].iter().any(|origin| {
            forked && net.client(origin).step(&newest.header, newest.view, newest.parent, &newest.list)
        });
        let gave = format!(
            "honest nodes hold two final blocks at one height {}, a client takes the old branch {}",
            yes(forked),
            yes(takes)
        );
        let wanted = "honest nodes hold two final blocks at one height no, a client takes the old branch no";
        played("old and new committee are parted", &gave, wanted);
    });
}
