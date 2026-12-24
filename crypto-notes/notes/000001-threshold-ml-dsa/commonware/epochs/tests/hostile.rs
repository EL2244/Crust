//! A corrupt member that withholds, replays and alters the messages beside consensus.

mod forge;
mod testnet;

use chain_core::header::Header;
use chain_epochs::{
    Block,
    rules::{Item, Recorded, State, Term},
    wire::{Attestation, Message, Turn},
};
use chain_scheme::Signature;
use commonware_codec::{Decode, Encode};
use commonware_macros::select;
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Clock as _, Runner as _, deterministic::Runner};
use forge::small_chain;
use harness::{
    Meter, Phase, To,
    hostile::{Watch, campaign},
    meter::present,
    seed::{Seeds, fixed},
};
use std::time::Duration;
use testnet::{GOSSIP, Id, Options, Testnet, params};

#[global_allocator]
static WATCH: Watch = Watch;

/// A validator reads the blocks of a small chain up to a turn, and the items as messages.
fn read_chain(meter: &mut Meter, _: Seeds) -> Result<(), &'static str> {
    let (params, chain) = small_chain();
    let start = Term::opened(&params, chain[0].header(), chain[0].named().unwrap().clone()).unwrap();
    let mut validator = (State::fresh(start), chain[0].header().clone());
    meter.begin(Phase::Online);
    for block in &chain[1..] {
        for item in block.items() {
            let sent = Message::Item(block.header().domain, item.clone()).encode();
            let read = |_, state: &State<Id>, bytes: &[u8]| match Message::decode_cfg(bytes.to_vec(), &params)
            {
                Ok(Message::Item(_, read)) if state.clone().apply(&params, &read) => Ok(read),
                _ => Err(()),
            };
            let taken = meter.deliver_by_value(&[0], vec![&validator.0], To::All(&sent), read);
            let honest = |read| chain.iter().any(|block| block.items().contains(&read));
            assert!(present(taken).pop().flatten().is_none_or(honest), "a false item counts");
        }
        let step = |_, (state, parent): &(State<Id>, Header), bytes: &[u8]| {
            let read = Block::<Id>::decode_cfg(bytes.to_vec(), &params).map_err(|_| ())?;
            let next = state.step(&params, parent, read.header(), read.items(), read.named(), read.extras());
            Ok((next.ok_or(())?, read.header().clone()))
        };
        let taken = meter.deliver_by_value(&[0], vec![&validator], To::All(&block.encode()), step);
        validator = present::<_, ()>(taken).pop().flatten().ok_or("the block is refused")?;
    }
    assert!(validator.0.term.members == *chain[3].named().unwrap(), "a false committee was taken");
    Ok(())
}

#[test]
fn altered_blocks_and_items_are_refused_or_borne() {
    campaign(|| Meter::new(1), read_chain).assert_clean();
}

/// Members that vote but take in no post of others and show no attestation. With f of them the turns
/// pass. With f + 1 no quorum of attestations forms, and no node enters the next term.
#[test]
fn a_turn_passes_beside_f_members_that_withhold() {
    for (mute, passes) in [(2, true), (3, false)] {
        Runner::seeded(30).start(|context| async move {
            let mut net = Testnet::new(context, params(10, 1), 7, 7, Options::default()).await;
            for i in 0..7 {
                net.start_with(i, Options { mute: i < mute, ..net.options }).await;
            }
            assert!(net.within(30, &[6], |s| s.origin.height > 0).await);
            assert_eq!(net.within(30, &[3, 4, 5, 6], |s| s.entered && s.origin.height > 20).await, passes);
            assert_eq!(net.status(6).await.entered, passes);
        });
    }
}

/// One change of a message, chosen by `n`.
fn alter(message: &[u8], n: u64) -> Vec<u8> {
    let coins = fixed::<16>("chain-epochs/alter", n);
    let pick =
        |at: usize, bound: usize| u32::from_be_bytes(coins[at..at + 4].try_into().unwrap()) as usize % bound;
    let mut out = message.to_vec();
    // Tags, heights, indices and lengths lie near the start.
    let place = pick(0, if coins[8] < 128 { out.len().min(70) } else { out.len() });
    match coins[9] % 6 {
        0 => {}
        1 => out[place] ^= 1 << (coins[10] % 8),
        2 => out[place] = coins[10],
        3 => out.truncate(place),
        4 => out.extend_from_slice(&coins[..pick(4, 16)]),
        _ => out[place..].iter_mut().take(8).for_each(|byte| *byte = 0xff),
    }
    out
}

#[test]
fn replayed_and_altered_messages_stop_no_node() {
    Runner::seeded(31).start(|context| async move {
        let options = Options { attest_every: 2, hear_blocked: true, ..Options::default() };
        let mut net = Testnet::new(context, params(6, 2), 6, 4, options).await;
        let honest = [0, 1, 2, 4];
        let (mut sender, mut receiver) = net.channel(3, GOSSIP).await;
        net.start_all(honest).await;
        let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
        assert!(net.submit(&change, &[0, 1, 2]).await);

        let mut heard: Vec<Vec<u8>> = vec![Message::<Id>::Nothing(0).encode().to_vec()];
        let mut kinds = [0; 5];
        for round in 0..400u64 {
            let want = Message::<Id>::Want(round % 40, round % 2 == 0).encode();
            sender.send(Recipients::One(net.ids[0].clone()), want.clone(), false);
            heard.push(want.to_vec());
            loop {
                select! {
                    message = receiver.recv() => heard.push(message.unwrap().1.as_ref().to_vec()),
                    _ = net.sleep(10) => break,
                }
            }
            for n in 8 * round..8 * round + 8 {
                let at = u64::from_be_bytes(fixed("chain-epochs/pick", n)) as usize % heard.len();
                kinds[heard[at][0] as usize] += 1;
                sender.send(Recipients::All, alter(&heard[at], n), false);
            }
        }
        assert!(kinds.iter().all(|count| *count > 0), "{kinds:?}");
        let height = net.status(0).await.tip.height;
        net.pass_turn(&honest, height).await;
        assert!(height > 24 && net.status(4).await.signer);
        assert!(net.assert_one_chain(&honest).await > 0);
        let blocked = net.blocked().await;
        assert!(!blocked.is_empty() && blocked.iter().all(|(_, peer)| *peer == 3));
    });
}

/// A mark that names another term, or comes from another peer, is dropped unread. A false one in
/// scope is blamed.
#[test]
fn a_ready_mark_of_another_term_draws_no_blame() {
    for (other_term, sender, blocks) in [(true, 4, false), (false, 4, true), (false, 5, false)] {
        Runner::seeded(32).start(|context| async move {
            let mut net = Testnet::new(context, params(50, 0), 6, 4, Options::default()).await;
            net.start_all(0..5).await;
            let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
            net.stop(4).await;
            assert!(net.submit(&change, &[0, 1, 2]).await);
            net.reach(&[0], 8).await;
            let (digest, domain) = (change.digest(), net.genesis.header().digest());
            let recorded = Recorded { change: change.into(), digest, ready: vec![], extras: vec![] };
            let scope = recorded.scope(if other_term { &[1; 48] } else { &domain });
            let signature = Signature::new(vec![0; 3309].into()).unwrap();
            let mark = Item::<Id>::Ready { position: 4, extra: Default::default(), signature };
            let message = Message::Item(scope, mark).encode();
            net.channel(sender, GOSSIP).await.0.send(Recipients::All, message, false);
            net.reach(&[0], 12).await;
            assert_eq!(net.blocked().await.contains(&(0, sender)), blocks);
        });
    }
}

#[test]
fn a_flood_of_requests_draws_few_turns() {
    Runner::seeded(33).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 1), 5, 4, Options::default()).await;
        net.start_all(0..4).await;
        net.pass_turn(&[0], 0).await;
        let (mut sender, mut receiver) = net.channel(4, GOSSIP).await;
        for _ in 0..100 {
            sender.send(Recipients::One(net.ids[0].clone()), Message::<Id>::Want(0, true).encode(), false);
        }
        let mut turns = 0;
        let deadline = net.context.current() + Duration::from_secs(2);
        loop {
            select! {
                _ = net.context.sleep_until(deadline) => break,
                message = receiver.recv() => turns += usize::from(message.unwrap().1.as_ref()[0] == 3),
            }
        }
        assert!((1..=16).contains(&turns), "{turns}");
    });
}

#[test]
fn extreme_fields_stop_no_node() {
    Runner::seeded(34).start(|context| async move {
        let options = Options { hear_blocked: true, ..Options::default() };
        let mut net = Testnet::new(context, params(50, 0), 4, 4, options).await;
        net.start_all(0..3).await;
        net.reach(&[0], 2).await;
        let domain = net.genesis.header().digest();
        let signature = Signature::new(vec![0; 3309].into()).unwrap();
        let mut messages = vec![Message::<Id>::Want(u64::MAX, true), Message::Nothing(u64::MAX)];
        for (height, index) in [(u64::MAX, 3), (u64::MAX, u32::MAX), (0, 3)] {
            let signature = signature.clone();
            messages.push(Message::Attest(Attestation { height, digest: [0; 48], index, signature }));
        }
        for height in [0, 1, u64::MAX] {
            let (next, members) = (net.genesis.header().next, net.genesis.named().unwrap().clone());
            let header = Header { height, parent: [0; 48], domain, next, body: [0; 48] };
            let turn = Turn { header, attestations: Default::default(), members };
            messages.push(Message::Turn(turn, Default::default(), Default::default()));
        }
        let mut sender = net.channel(3, GOSSIP).await.0;
        for message in messages {
            sender.send(Recipients::All, message.encode(), false);
        }
        net.reach(&[0, 1, 2], 12).await;
    });
}
