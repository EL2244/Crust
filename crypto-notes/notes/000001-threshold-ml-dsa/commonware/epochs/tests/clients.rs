//! Light clients, and attacks with keys of a term that has ended.

mod forge;
mod testnet;

use bytes::Bytes;
use chain_core::{header::Header, vote};
use chain_epochs::{
    Block, Members,
    rules::Item,
    wire::{Attestation, Message},
};
use chain_scheme::{Digest48, simplex::Scheme};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    simplex::types::{Notarize, Proposal, Vote},
    types::{Epoch, Round, View},
};
use commonware_p2p::{Receiver, Recipients, Sender as _};
use commonware_runtime::{Runner as _, deterministic::Runner};
use forge::{child, first_term, list, show_final};
use futures::FutureExt as _;
use testnet::{
    BROADCAST, GOSSIP, Id, Options, Testnet, VOTES, encoded, find_seed, genesis_seed, key, params,
};

const ALL: [usize; 4] = [0, 1, 2, 3];

#[test]
fn a_client_skips_epochs_and_reads_each_turn_once() {
    Runner::seeded(20).start(|context| async move {
        let options = Options { attest_every: 1, ..Options::default() };
        let mut net = Testnet::new(context, params(5, 3), 4, 4, options).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 12).await;

        // Epochs 0 and 1 are skipped: one list under the committee of genesis shows a header of epoch 2.
        let mut client = net.client();
        let newest = net.node(1).finalized().await.unwrap();
        assert!(!client.step(&newest.header, newest.view + 1, newest.parent, &newest.list));
        assert!(client.step(&newest.header, newest.view, newest.parent, &newest.list));
        assert!(client.height() >= 12);

        // A header of a later term passes only after the walk over the turns.
        net.reach(&ALL, 47).await;
        let newest = net.node(2).finalized().await.unwrap();
        assert!(!client.step(&newest.header, newest.view, newest.parent, &newest.list));
        let (turns, bytes) = net.walk(&mut client, 2).await;
        assert_eq!(turns.iter().map(|turn| turn.height).collect::<Vec<_>>(), [14, 29, 44]);
        assert_eq!(bytes, 3 * (200 + (3 + 3 * 3309) + (2 + 4 * 2000)));
        assert!(client.step(&newest.header, newest.view, newest.parent, &newest.list));

        // f + 1 attestations show a fresh header, and f do not.
        net.reach(&ALL, 52).await;
        let (header, one) = net.node(3).attested(1).await.unwrap();
        assert!(!client.step_attested(&header, 1, &one));
        let (header, two) = net.node(3).attested(2).await.unwrap();
        assert_eq!(two.len(), 3 + 2 * 3309);
        assert!(client.step_attested(&header, 2, &two));
        assert_eq!(net.blocked().await, []);
    });
}

/// A turn of the thief's own at the end of the first epoch, attested by each key of the first term
/// that the disks give. It tells whether a client at genesis takes it.
fn long_range(net: &Testnet, disks: &[Vec<u8>]) -> bool {
    let first = net.genesis.named().unwrap();
    let own: Members<Id> = first.map_values(|id, _| key(&id.as_ref().try_into().unwrap()));
    let genesis = net.genesis.header().digest();
    let forged =
        Block::new(&net.params, 5, [7; 48], genesis, vec![], Some(own.clone()), Bytes::new()).unwrap();
    let header = forged.header();
    let stolen: Vec<_> = ALL
        .iter()
        .filter_map(|i| first_term(net, *i, &find_seed(&disks[*i], &first.values()[*i])?))
        .collect();
    if stolen.is_empty() {
        return false;
    }
    let attestations = list(&stolen[..stolen.len().min(3)], &vote::attestation(5, &header.digest()));
    net.client().turn(header, &attestations, &encoded(&net.params, &own))
}

#[test]
fn keys_stolen_after_their_term_forge_no_turn() {
    Runner::seeded(21).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 4, 4, Options::default()).await;
        net.start_all(ALL).await;
        net.reach(&ALL, 2).await;
        let backups = ALL.map(|i| net.read_disk(i));
        net.pass_turn(&ALL, 0).await;
        let disks = ALL.map(|i| net.read_disk(i));

        // The control: copies that were made in the term and never erased give the whole history.
        assert!(long_range(&net, &backups));
        // The thief does read keys from the disks, but none of the term that has ended.
        let running = net.status(0).await.members;
        let first = net.genesis.named().unwrap();
        for i in ALL {
            assert!(find_seed(&disks[i], &running.values()[i]).is_some());
            assert!(find_seed(&disks[i], &first.values()[i]).is_none());
        }
        assert!(!long_range(&net, &disks));
        // Two backups beside two erased disks are one key short of a quorum.
        let mixed = [backups[0].clone(), backups[1].clone(), disks[2].clone(), disks[3].clone()];
        assert!(!long_range(&net, &mixed));
    });
}

#[test]
fn a_leaver_keeps_no_key() {
    Runner::seeded(22).start(|context| async move {
        let mut net = Testnet::new(context, params(12, 0), 5, 5, Options::default()).await;
        net.start_all(0..5).await;
        net.reach(&[0], 2).await;
        let change = net.change(1, &[1, 2, 3, 4], &[]).await;
        assert!(net.submit(&change, &[0, 1, 2, 3]).await);
        net.reach(&[0], 10).await;
        let mut keys = vec![key(&genesis_seed(0))];
        for height in 1..=10 {
            for item in net.node(0).block(height).await.unwrap().inner().items() {
                if let Item::Post { index: 0, key, .. } = item {
                    keys.push(key.clone());
                }
            }
        }
        assert_eq!(keys.len(), 2);
        assert!(keys.iter().all(|key| find_seed(&net.read_disk(0), key).is_some()));
        net.pass_turn(&[0], 0).await;
        assert!(keys.iter().all(|key| find_seed(&net.read_disk(0), key).is_none()));
    });
}

/// Seven members vote. Member 6 is cut off just before the first turn, and an attacker (peer 7)
/// shows it a sibling of the turn with a finalization list. The list joins the votes of two corrupt
/// members, of one whose key leaked late, and of two honest ones that voted in a view that the
/// others skipped and have since erased their keys. The attacker then attests the sibling with the
/// keys of the first `attesters` members.
async fn mislead(net: &mut Testnet, attesters: usize) -> Header {
    let (others, misled, attacker) = ([0, 1, 2, 3, 4, 5], 6, 7);
    net.start_all(0..7).await;
    net.reach(&[misled], 4).await;
    net.cut(&others, &[misled]).await;
    net.cut(&[misled], &others).await;
    assert_eq!(net.status(misled).await.tip.height, 4);
    net.pass_turn(&others, 0).await;

    let turn = net.node(0).block(5).await.unwrap();
    let (header, named) = (turn.inner().header(), turn.inner().named().cloned());
    let sibling =
        Block::new(&net.params, 5, header.parent, header.domain, vec![], named, Bytes::from("other"))
            .unwrap();
    let digest = sibling.header().digest();
    show_final(net, &sibling, 5, (attacker, misled)).await;
    assert!(net.within(5, &[misled], |s| s.tip.height == 5).await);
    assert_eq!(net.status(misled).await.tip.digest(), digest);

    let mut gossip = net.channel(attacker, GOSSIP).await.0;
    let to = || Recipients::One(net.ids[misled].clone());
    for signer in (0..attesters).map(|i| first_term(net, i, &genesis_seed(i)).unwrap()) {
        let (index, signature) = signer.sign(&vote::attestation(5, &digest)).unwrap();
        let attestation = Attestation { height: 5, digest, index: index.get(), signature };
        gossip.send(to(), Message::<Id>::Attest(attestation).encode(), false);
    }
    sibling.header().clone()
}

#[test]
fn a_late_sibling_of_the_turn_opens_no_term() {
    late_sibling(true, false);
}

/// The member's post is lost, so its key is carried. It replays the chain and must not vote again in
/// the first term.
#[test]
fn a_misled_member_that_replays_the_chain_signs_in_no_earlier_term() {
    late_sibling(false, true);
}

fn late_sibling(walk: bool, carried: bool) {
    Runner::seeded(23).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 8, 7, Options::default()).await;
        // Three keys and the misled member's own attestation are one short of a quorum of five.
        if carried {
            net.cut(&[6], &[0, 1, 2, 3, 4, 5]).await;
        }
        mislead(&mut net, 3).await;
        assert!(!net.within(10, &[6], |s| s.entered).await);
        let waiting = net.copy(&net.named(6, "state"));

        // Honest peers show the attested turn. The node stops, and does not start on these stores.
        let others = [0, 1, 2, 3, 4, 5];
        net.link(&others, &[6]).await;
        net.link(&[6], &others).await;
        net.sleep(5000).await;
        assert!(net.node(6).status().await.is_none());
        assert_eq!(find_seed(&net.read_disk(6), &key(&genesis_seed(6))).is_some(), carried);
        net.stop(6).await;
        net.start(6).await;
        assert!(net.node(6).status().await.is_none());
        // Had it crashed before it marked the store, it would meet the true turn again.
        net.stop(6).await;
        net.restore(&net.named(6, "state"), waiting).await;
        net.start(6).await;
        assert!(!net.status(6).await.entered);
        net.sleep(5000).await;
        assert!(net.node(6).status().await.is_none());

        // On empty stores it finds the true chain, with the key that the true turn gave it.
        net.stop(6).await;
        net.wipe(6, true);
        net.start_with(6, Options { walk, ..net.options }).await;
        let first = net.status(6).await;
        assert_eq!((first.origin.height > 0, first.signer), (walk, walk));
        let height = net.status(0).await.tip.height;
        net.reach(&[6], height + 3).await;
        assert!(net.within(10, &[6], |s| s.signer).await);
        assert!(net.assert_one_chain(&[0, 6]).await > 0);
    });
}

/// The control: had a fourth key not been erased, the node would enter the false term.
#[test]
fn one_old_key_more_opens_the_false_term() {
    Runner::seeded(23).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 8, 7, Options::default()).await;
        let sibling = mislead(&mut net, 4).await;
        assert!(net.within(10, &[6], |s| s.entered).await);
        assert_eq!(net.status(6).await.origin.encode(), sibling.encode());
    });
}

/// A post counts if it is valid and comes from its signer. A false one is blamed on its sender.
#[test]
fn a_post_counts_only_from_its_signer() {
    for (spoiled, sender) in [(false, 3), (true, 3), (false, 4)] {
        Runner::seeded(24).start(|context| async move {
            let mut net = Testnet::new(context, params(50, 1), 5, 4, Options::default()).await;
            net.start_all(0..3).await;
            net.reach(&[0, 1, 2], 2).await;
            let next = key(&[9; 32]);
            let signed = if spoiled { key(&[8; 32]) } else { next.clone() };
            let signer = first_term(&net, 3, &genesis_seed(3)).unwrap();
            let (_, signature) = signer.sign(&vote::post(signed.bytes())).unwrap();
            let item = Item::<Id>::Post { index: 3, key: next, extra: Bytes::new(), signature, own: None };
            let message = Message::Item(*signer.voters().domain(), item);
            net.channel(sender, GOSSIP).await.0.send(Recipients::All, message.encode(), false);
            net.reach(&[0, 1, 2], 12).await;
            let mut blocked = net.blocked().await;
            blocked.sort();
            let expected: &[(usize, usize)] = if spoiled { &[(0, 3), (1, 3), (2, 3)] } else { &[] };
            assert_eq!(blocked, expected);
            let mut posted = false;
            for height in 1..=12 {
                let block = net.node(0).block(height).await.unwrap();
                posted |=
                    block.inner().items().iter().any(|item| matches!(item, Item::Post { index: 3, .. }));
            }
            assert_eq!(posted, !spoiled && sender == 3);
        });
    }
}

/// A newcomer misses the whole term for which it offered a key, and then walks past it.
#[test]
fn an_offered_key_ends_with_the_term_that_listed_it() {
    Runner::seeded(33).start(|context| async move {
        let mut net = Testnet::new(context, params(20, 0), 5, 4, Options::default()).await;
        net.start_all(0..5).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        let offered = change.names.values()[4].clone().unwrap();
        assert!(net.submit(&change, &[0, 1, 2]).await);
        net.reach(&[4], 12).await;
        net.stop(4).await;
        net.pass_turn(&ALL, 0).await;
        assert!(net.submit(&net.change(1, &ALL, &[]).await, &ALL).await);
        net.pass_turn(&ALL, 19).await;
        assert!(find_seed(&net.read_disk(4), &offered).is_some());
        net.wipe(4, true);
        net.start_with(4, Options { walk: true, ..net.options }).await;
        net.pass_turn(&[4], 19).await;
        assert!(find_seed(&net.read_disk(4), &offered).is_none());
    });
}

/// Member 2 leads the first view, and proposes a block that keeps the rules or names another domain.
#[test]
fn validators_refuse_a_block_that_breaks_the_rules() {
    for valid in [true, false] {
        Runner::seeded(30).start(|context| async move {
            let mut net = Testnet::new(context, params(50, 0), 4, 4, Options::default()).await;
            net.start_all([0, 1, 3]).await;
            let genesis = net.genesis.header().digest();
            let domain = if valid { genesis } else { [9; 48] };
            let block =
                Block::<Id>::new(&net.params, 1, genesis, domain, vec![], None, Bytes::new()).unwrap();
            let digest = block.header().digest();
            let proposal =
                Proposal::new(Round::new(Epoch::zero(), View::new(1)), View::zero(), Digest48(digest));
            let scheme = Scheme::new(first_term(&net, 2, &genesis_seed(2)).unwrap());
            let vote = Vote::Notarize(Notarize::sign(&scheme, proposal).unwrap());
            net.channel(2, BROADCAST).await.0.send(Recipients::All, block.encode(), false);
            let framed = [&[0u8][..], &vote.encode()].concat();
            net.channel(2, VOTES).await.0.send(Recipients::All, framed, false);
            net.reach(&[0, 1, 3], 5).await;
            assert_eq!(net.node(0).block(1).await.unwrap().inner().header().digest() == digest, valid);
        });
    }
}

/// More than f keys sign a finalization that does not fit the chain. The node waits for a
/// finalization of the first epoch's last block, and then stops.
#[test]
fn a_node_leaves_an_epoch_only_on_a_finalization_of_its_last_block() {
    Runner::seeded(31).start(|context| async move {
        let options = Options { hear_blocked: true, ..Options::default() };
        let mut net = Testnet::new(context, params(3, 0), 4, 4, options).await;
        net.cut(&[2], &[3]).await;
        net.cut(&[3], &[2]).await;
        net.start_all(2..4).await;
        let mut chain = vec![net.genesis.clone()];
        for height in 1..=5 {
            chain.push(child(&net, &chain[height - 1], ""));
            net.channel(height % 2, BROADCAST).await.0.send(Recipients::All, chain[height].encode(), false);
        }
        show_final(&net, &chain[2], 3, (0, 2)).await;
        show_final(&net, &chain[5], 3, (1, 3)).await;
        net.sleep(2000).await;
        assert_eq!((net.status(2).await.tip.height, net.status(3).await.tip.height), (2, 0));
        net.link(&[2], &[3]).await;
        net.link(&[3], &[2]).await;
        net.sleep(10_000).await;
        assert!(net.node(3).status().await.is_none());
    });
}

/// The node has verified two blocks. A quorum of keys then finalizes the first one or a sibling, and
/// then the second.
#[test]
fn a_final_block_must_stand_on_the_one_before() {
    for sibling in [false, true] {
        Runner::seeded(32).start(|context| async move {
            let mut net = Testnet::new(context, params(50, 0), 4, 4, Options::default()).await;
            net.start(3).await;
            let one = child(&net, &net.genesis, "");
            let two = child(&net, &one, "");
            let schemes: Vec<_> =
                (0..3).map(|i| Scheme::new(first_term(&net, i, &genesis_seed(i)).unwrap())).collect();
            for (view, block) in [(1, &one), (2, &two)] {
                let round = Round::new(Epoch::zero(), View::new(view));
                let proposal = Proposal::new(round, View::new(view - 1), Digest48(block.header().digest()));
                net.channel(2, BROADCAST).await.0.send(Recipients::All, block.encode(), false);
                for i in [2, 0, 1] {
                    let vote = Vote::Notarize(Notarize::sign(&schemes[i], proposal.clone()).unwrap());
                    let framed = [&[0u8][..], &vote.encode()].concat();
                    net.channel(i, VOTES).await.0.send(Recipients::All, framed, false);
                    net.sleep(50).await;
                }
            }
            show_final(&net, &child(&net, &net.genesis, if sibling { "other" } else { "" }), 3, (1, 3)).await;
            net.reach(&[3], 1).await;
            show_final(&net, &two, 3, (1, 3)).await;
            net.sleep(1000).await;
            let height = net.node(3).status().await.map(|status| status.tip.height);
            assert_eq!(height, (!sibling).then_some(2));
        });
    }
}

/// Member 0 shows member 6 a block, and a finalization of it in the first epoch under five keys of genesis.
async fn show(net: &Testnet, block: &Block<Id>, finalized: bool) {
    if finalized {
        show_final(net, block, 5, (0, 6)).await;
    } else {
        net.channel(0, BROADCAST).await.0.send(Recipients::One(net.ids[6].clone()), block.encode(), false);
    }
    net.sleep(300).await;
}

/// The heights that member `i` has attested, as one peer has heard them.
fn attested(net: &Testnet, heard: &mut impl Receiver, i: u32) -> Vec<u64> {
    let mut heights = Vec::new();
    while let Some(Ok((_, bytes))) = heard.recv().now_or_never() {
        if let Ok(Message::Attest(new)) = Message::<Id>::decode_cfg(bytes, &net.params) {
            heights.extend((new.index == i).then_some(new.height));
        }
    }
    heights
}

/// Member 6 lags in the first term, whose other keys are read after the turn. They finalize a rival block of the second
/// term, or its child, in the first epoch, and attest the true turn early or late. With two corrupt members, an
/// attestation by member 6 would pass at a client.
#[test]
fn keys_of_an_old_term_finalize_no_block_of_the_next() {
    for (below, late) in [(false, false), (true, false), (false, true)] {
        Runner::seeded(51).start(|context| async move {
            let options = Options { attest_every: 12, ..Options::default() };
            let mut net = Testnet::new(context, params(12, 1), 7, 7, options).await;
            let (others, (mut gossip, mut heard)) = ([1, 2, 3, 4, 5], net.channel(0, GOSSIP).await);
            net.start_all(1..7).await;
            net.reach(&[6], 6).await;
            net.cut(&others, &[6]).await;
            net.pass_turn(&others, 0).await;
            let mut chain = Vec::new();
            for height in 0..=11 {
                chain.push(net.node(1).block(height).await.unwrap().inner().clone());
            }
            for i in others {
                net.stop(i).await;
            }
            let domain = chain[11].header().digest();
            let on =
                |height, parent| Block::new(&net.params, height, parent, domain, vec![], None, Bytes::new());
            let rival = on(12, domain).unwrap();
            for block in &chain[net.status(6).await.tip.height as usize + 1..=10] {
                show(&net, block, true).await;
            }
            show(&net, &chain[11], false).await;
            show(&net, &rival, !below).await;
            if below {
                show(&net, &on(13, rival.header().digest()).unwrap(), true).await;
            }
            net.link(&[1, 2, 3], &[6]).await;
            if late {
                show(&net, &chain[11], true).await;
                net.sleep(1000).await;
            }
            for i in 0..4 {
                let signer = first_term(&net, i, &genesis_seed(i)).unwrap();
                let (_, signature) = signer.sign(&vote::attestation(11, &domain)).unwrap();
                let attestation = Attestation { height: 11, digest: domain, index: i as u32, signature };
                let (to, message) = (Recipients::One(net.ids[6].clone()), Message::<Id>::Attest(attestation));
                if i == 0 {
                    gossip.send(to, message.encode(), false);
                } else {
                    net.channel(i, GOSSIP).await.0.send(to, message.encode(), false);
                }
            }
            net.sleep(200).await;
            show(&net, &chain[11], true).await;
            net.sleep(3000).await;
            let heights = attested(&net, &mut heard, 6);
            assert!(heights.contains(&11) && !heights.contains(&12), "{below} {heights:?}");
            assert!(net.node(6).status().await.is_none());
            assert!(find_seed(&net.read_disk(6), &key(&genesis_seed(6))).is_none());
        });
    }
}

/// A quorum of keys finalizes a block above the epoch whose parent is a rival at height 1, and then the blocks at
/// heights 2 and 3 of another branch. Member 3 gets the rival last, and attests no block below a finalization that does
/// not stand on it.
#[test]
fn a_finalization_counts_only_for_the_blocks_below_it() {
    Runner::seeded(52).start(|context| async move {
        let options = Options { attest_every: 1, ..Options::default() };
        let mut net = Testnet::new(context, params(4, 0), 4, 4, options).await;
        let mut heard = net.channel(0, GOSSIP).await.1;
        net.cut(&[2], &[3]).await;
        net.start_all(2..4).await;
        let (rival, domain) = (child(&net, &net.genesis, "rival"), net.genesis.header().digest());
        let two = child(&net, &child(&net, &net.genesis, ""), "");
        let above =
            Block::new(&net.params, 4, rival.header().digest(), domain, vec![], None, Bytes::new()).unwrap();
        net.channel(1, BROADCAST).await.0.send(Recipients::One(net.ids[2].clone()), rival.encode(), false);
        for block in [&above, &two, &child(&net, &two, "")] {
            show_final(&net, block, 3, (0, 3)).await;
            net.sleep(100).await;
        }
        assert!(net.node(3).block(3).await.is_some() && net.node(3).block(1).await.is_none());
        net.link(&[2], &[3]).await;
        net.sleep(5000).await;
        assert!(net.node(3).status().await.is_none() && attested(&net, &mut heard, 3).is_empty());
    });
}
