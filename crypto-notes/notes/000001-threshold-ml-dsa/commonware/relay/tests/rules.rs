//! The rules one by one, on the core alone. N = 7, f = 2, and lists hold five parts.

use bytes::Bytes;
use chain_relay::{
    Layout, Lists, Settings, Whole,
    core::{Action, Peer, Relay},
    layout::{NOBODY, Shape},
    wire::{self, Kind, Message},
};
use commonware_cryptography::Sha256;
use std::{
    borrow::Cow,
    num::{NonZeroU32, NonZeroU64},
    time::Duration,
};

const N: usize = 7;
const PART: usize = 100;
const LAYOUT: Lists = Lists { before: 0, width: 2, after: 3, part: PART, offset: 0 };
const QUORUM: [u32; 5] = [0, 1, 2, 3, 4];

type Node = Relay<Lists, Sha256>;

fn ms(ms: u64) -> Duration {
    Duration::from_millis(ms)
}

fn node_with(me: Peer, settings: Settings) -> Node {
    Relay::new(settings, LAYOUT, 5, N, Some(me), 32, [me as u8; 32])
}

fn node(me: Peer) -> Node {
    node_with(me, Settings::default())
}

/// A node that neither charges nor expects a charge.
fn free(me: Peer) -> Node {
    node_with(me, Settings { share: None, ..Settings::default() })
}

/// The node's engine holds a later notarization, so turns pass over the lower ones.
fn ahead(mut node: Node) -> Node {
    announce(&mut node, Duration::ZERO, &list(Kind::Notarize, 20, &QUORUM));
    node
}

fn subject(kind: Kind, view: u64) -> Vec<u8> {
    let mut out = vec![kind as u8, 5];
    wire::write_varint(&mut out, view);
    if kind != Kind::Nullify {
        wire::write_varint(&mut out, view - 1);
        out.extend([9; 32]);
    }
    out
}

fn part(kind: Kind, view: u64, signer: u32) -> Vec<u8> {
    vec![(16 * kind as u64 + 50 * view + u64::from(signer)) as u8; PART]
}

/// A vote's signature is its part and two more bytes that no list repeats.
fn vote(kind: Kind, view: u64, signer: u32) -> Vec<u8> {
    [subject(kind, view), vec![signer as u8], part(kind, view, signer), vec![1, 2]].concat()
}

fn list(kind: Kind, view: u64, signers: &[u32]) -> Bytes {
    let bits = signers.iter().map(|signer| 1u8 << signer).sum();
    let parts: Vec<u8> = signers.iter().flat_map(|signer| part(kind, view, *signer)).collect();
    [subject(kind, view), vec![0, N as u8, bits], parts, vec![7, 7, 7]].concat().into()
}

fn hear(node: &mut Node, kind: Kind, view: u64, signers: &[u32]) {
    for signer in signers {
        node.vote(Duration::ZERO, *signer, &vote(kind, view, *signer));
    }
}

/// The one announcement that a broadcast leaves.
fn announce(node: &mut Node, now: Duration, list: &Bytes) -> Bytes {
    assert!(node.broadcast(now, list.clone()));
    match &node.take()[..] {
        [Action::Broadcast(bytes)] => bytes.clone(),
        other => panic!("{other:?}"),
    }
}

/// What `from` would announce for `list`.
fn announcement(from: Peer, list: &Bytes) -> Bytes {
    announce(&mut node(from), Duration::ZERO, list)
}

fn tick(node: &mut Node, now: Duration) -> Vec<Action> {
    node.tick(now);
    node.take()
}

fn decode(bytes: &Bytes) -> Message {
    Message::decode(bytes, 32, 32).unwrap()
}

/// The peers that `actions` ask, with the asks.
fn asks(actions: &[Action]) -> Vec<(Peer, Bytes)> {
    let ask = |action: &Action| match action {
        Action::Send(peer, bytes) if matches!(decode(bytes), Message::Ask { .. }) => {
            Some((*peer, bytes.clone()))
        }
        _ => None,
    };
    actions.iter().filter_map(ask).collect()
}

fn digest(announcement: &Bytes) -> Bytes {
    announcement.slice(1..33)
}

/// An ask that claims no vote.
fn ask_all(announcement: &Bytes) -> Bytes {
    Message::Ask { digest: digest(announcement), salt: vec![0; 16].into(), held: vec![0].into() }.encode()
}

fn refusal(announcement: &Bytes) -> Bytes {
    Message::Refuse { digest: digest(announcement) }.encode()
}

/// How many parts an answer carries, or None for a refusal.
fn answer(actions: &[Action]) -> Option<usize> {
    match actions {
        [Action::Send(_, bytes)] => match decode(bytes) {
            Message::Fill { parts, .. } => Some((parts.len() - 1) / PART),
            Message::Refuse { .. } => None,
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// Runs announcement, ask and answer between a holder (0) and an asker (6) that has heard `votes`.
/// Returns what the asker's engine is given, and the parts that travelled.
fn pull(list: &Bytes, asker: &mut Node, spoil: impl Fn(Bytes) -> Bytes) -> (Vec<Action>, usize) {
    let mut holder = node(0);
    asker.receive(ms(50), 0, announce(&mut holder, ms(0), list));
    let [(0, ask)] = &asks(&tick(asker, ms(75)))[..] else { panic!("one ask") };
    holder.receive(ms(125), 6, ask.clone());
    let actions = tick(&mut holder, ms(125));
    let [Action::Send(6, fill)] = &actions[..] else { panic!("one answer") };
    asker.receive(ms(175), 0, spoil(fill.clone()));
    (asker.take(), answer(&actions).unwrap())
}

#[test]
fn a_broadcast_becomes_a_short_announcement_and_other_messages_pass() {
    let mut holder = node(0);
    let list = list(Kind::Notarize, 3, &QUORUM);
    assert_eq!(announce(&mut holder, ms(0), &list).len(), 1 + 32 + 36 + 3 + 3);
    let other_epoch = [&[0, 6], &list[2..]].concat();
    let short = list.slice(..list.len() - PART);
    for message in [other_epoch.into(), short, Bytes::from_static(&[9, 9])] {
        assert!(!node(0).broadcast(ms(0), message));
    }
}

#[test]
fn a_peer_whose_engine_forms_the_list_asks_nothing() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for forms in [true, false] {
        let mut peer = node(6);
        peer.receive(ms(50), 0, announcement(0, &list));
        assert!(tick(&mut peer, ms(74)).is_empty());
        if forms {
            announce(&mut peer, ms(60), &self::list(Kind::Notarize, 3, &[1, 2, 3, 5, 6]));
        }
        assert_eq!(asks(&tick(&mut peer, ms(75))).len(), usize::from(!forms));
    }
}

#[test]
fn a_list_is_rebuilt_from_votes_with_no_ask() {
    let list = list(Kind::Finalize, 3, &QUORUM);
    let mut peer = node(6);
    hear(&mut peer, Kind::Finalize, 3, &QUORUM);
    peer.receive(ms(50), 0, announcement(0, &list));
    assert_eq!(tick(&mut peer, ms(75)), [Action::Deliver(0, list.clone())]);
    announce(&mut peer, ms(80), &list);
    assert!(tick(&mut peer, ms(250)).is_empty());
    assert_eq!(peer.wake(), None);
}

#[test]
fn only_the_missing_parts_travel() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (heard, sent) in [(&[0, 1, 2][..], 2), (&[1, 3, 5, 6][..], 3), (&[][..], 5)] {
        let mut peer = node(6);
        hear(&mut peer, Kind::Notarize, 3, heard);
        assert_eq!(pull(&list, &mut peer, |fill| fill), (vec![Action::Deliver(0, list.clone())], sent));
    }
}

#[test]
fn a_vote_with_other_bytes_than_the_list_holds_is_replaced() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 3, &[0, 1, 2, 3]);
    let mut other = vote(Kind::Notarize, 3, 4);
    other[40] ^= 1;
    peer.vote(ms(0), 4, &other);
    assert_eq!(pull(&list, &mut peer, |fill| fill), (vec![Action::Deliver(0, list)], 1));
}

#[test]
fn a_vote_counts_only_from_its_signer() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (sender, named, sent) in [(4, 4, 1), (5, 4, 2), (4, 5, 2)] {
        let mut peer = node(6);
        hear(&mut peer, Kind::Notarize, 3, &[0, 1, 2]);
        let mut vote = vote(Kind::Notarize, 3, 4);
        vote[36] = named;
        peer.vote(ms(0), sender, &vote);
        assert_eq!(pull(&list, &mut peer, |fill| fill).1, sent);
    }
}

#[test]
fn an_answer_that_misses_the_digest_never_reaches_the_engine() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let flip = |fill: Bytes| {
        let mut bytes = fill.to_vec();
        *bytes.last_mut().unwrap() ^= 1;
        bytes.into()
    };
    let cut = |fill: Bytes| fill.slice(..fill.len() - 1);
    let omit = |fill: Bytes| [&fill[..33], &[0][..]].concat().into();
    assert!(pull(&list, &mut node(6), flip).0.is_empty());
    assert!(pull(&list, &mut node(6), cut).0.is_empty());
    assert!(pull(&list, &mut node(6), omit).0.is_empty());
    assert_eq!(pull(&list, &mut node(6), |fill| fill).0.len(), 1);
}

#[test]
fn an_answer_that_was_not_asked_for_is_dropped() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut holder = node(0);
    let announced = announce(&mut holder, ms(0), &list);
    holder.receive(ms(100), 6, ask_all(&announced));
    let [Action::Send(6, fill)] = &tick(&mut holder, ms(100))[..] else { panic!("one answer") };
    for asked in [false, true] {
        let mut peer = node(6);
        peer.receive(ms(50), 0, announced.clone());
        if asked {
            tick(&mut peer, ms(75));
        }
        peer.receive(ms(150), 0, fill.clone());
        assert_eq!(peer.take().len(), usize::from(asked));
    }
}

#[test]
fn a_claimed_vote_stays_until_the_answer_though_its_signer_floods_and_is_blocked() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (at, rebuilt) in [(175, true), (2100, false)] {
        let (mut holder, mut peer) = (node(0), node(6));
        hear(&mut peer, Kind::Notarize, 3, &[1]);
        peer.receive(ms(50), 0, announce(&mut holder, ms(0), &list));
        let [(0, ask)] = &asks(&tick(&mut peer, ms(75)))[..] else { panic!("one ask") };
        holder.receive(ms(125), 6, ask.clone());
        let [Action::Send(6, fill)] = &tick(&mut holder, ms(125))[..] else { panic!("one answer") };
        (10..100).for_each(|view| peer.vote(ms(at), 1, &vote(Kind::Nullify, view, 1)));
        peer.block(ms(at), 1, true);
        peer.receive(ms(at), 0, fill.clone());
        assert_eq!(peer.take().len(), usize::from(rebuilt));
    }
}

#[test]
fn false_lists_pin_at_most_half_of_a_signer_s_places() {
    let mut peer = node_with(6, Settings { votes: 4, ..Settings::default() });
    let mut claimed = Vec::new();
    for view in 1..5 {
        hear(&mut peer, Kind::Notarize, view, &[1]);
        peer.receive(ms(0), 5, announcement(5, &list(Kind::Notarize, view, &QUORUM)));
        claimed.push(asks(&tick(&mut peer, ms(25)))[0].1.len() > 50);
    }
    assert_eq!(claimed, [true, true, false, false]);
}

#[test]
fn the_width_of_a_round_counts_the_parts_that_are_asked_for() {
    // With two places for each signer one vote can be pinned, so the second slot can claim nothing.
    let mut peer = node_with(6, Settings { votes: 2, ..Settings::default() });
    let mut widths = Vec::new();
    for view in 1..3 {
        hear(&mut peer, Kind::Notarize, view, &[0, 1, 2, 3]);
        let list = list(Kind::Notarize, view, &QUORUM);
        (0..6).for_each(|from| peer.receive(ms(0), from, announcement(from, &list)));
        widths.push(asks(&tick(&mut peer, ms(25))).len());
    }
    assert_eq!(widths, [3, 1]);
}

#[test]
fn rounds_that_cheaters_ran_up_on_their_own_slot_do_not_widen_a_finalization() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    let mut peer = node(6);
    for step in 0..6 {
        for from in [4, 5] {
            peer.receive(ms(30 * step), from, announcement(from, &low));
        }
        for (to, _) in asks(&tick(&mut peer, ms(30 * step + 25))) {
            peer.receive(ms(30 * step + 26), to, refusal(&announcement(to, &low)));
        }
    }
    (0..6).for_each(|from| peer.receive(ms(180), from, announcement(from, &high)));
    let wanted = digest(&announcement(0, &high));
    let count = |actions: Vec<Action>| asks(&actions).iter().filter(|(_, ask)| digest(ask) == wanted).count();
    assert_eq!((count(tick(&mut peer, ms(181))), count(tick(&mut peer, ms(205)))), (0, 1));
}

#[test]
fn a_slot_with_few_announcers_keeps_its_own_rounds_beside_a_finalization() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    let mut peer = node(6);
    peer.receive(ms(0), 5, announcement(5, &low));
    tick(&mut peer, ms(25));
    peer.receive(ms(100), 0, announcement(0, &low));
    (1..6).for_each(|from| peer.receive(ms(210), from, announcement(from, &high)));
    assert_eq!(asks(&tick(&mut peer, ms(225)))[0].0, 0);
}

#[test]
fn a_failure_weighs_more_than_a_want_of_credit() {
    let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    // Validator 5 stays silent when asked. Each other one is asked once for a list that our engine then forms.
    let first = list(Kind::Nullify, 1, &QUORUM);
    peer.receive(ms(0), 5, announcement(5, &first));
    tick(&mut peer, ms(25));
    tick(&mut peer, ms(225));
    announce(&mut peer, ms(230), &first);
    for from in 0..5 {
        let list = list(Kind::Nullify, 2 + u64::from(from), &QUORUM);
        peer.receive(ms(300), from, announcement(from, &list));
        tick(&mut peer, ms(325));
        announce(&mut peer, ms(330), &list);
    }
    // It then repeats an old announcement, which looks like fresh credit.
    (0..5).for_each(|_| peer.receive(ms(400), 5, announcement(5, &first)));
    let next = list(Kind::Nullify, 9, &QUORUM);
    (0..6).for_each(|from| peer.receive(ms(2000), from, announcement(from, &next)));
    assert_ne!(asks(&tick(&mut peer, ms(2025)))[0].0, 5);
}

#[test]
fn parts_are_found_behind_a_prefix_of_list_and_vote() {
    let layout = Lists { before: 2, offset: 1, ..LAYOUT };
    let relay = |me| Relay::<_, Sha256>::new(Settings::default(), layout, 5, N, Some(me), 32, [0; 32]);
    let (plain, at) = (list(Kind::Notarize, 3, &QUORUM), subject(Kind::Notarize, 3).len());
    let list = Bytes::from([&plain[..at], &[8, 8], &plain[at..]].concat());
    let (mut holder, mut peer) = (relay(0), relay(6));
    for signer in QUORUM {
        let vote = vote(Kind::Notarize, 3, signer);
        peer.vote(ms(0), signer, &[&vote[..at + 1], &[8], &vote[at + 1..]].concat());
    }
    peer.receive(ms(0), 0, announce(&mut holder, ms(0), &list));
    assert_eq!(tick(&mut peer, ms(25)), [Action::Deliver(0, list)]);
}

#[test]
fn an_empty_answer_does_not_widen_the_next_ask() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 3, &[0, 1, 2]);
    let announced = announcement(5, &list);
    peer.receive(ms(0), 5, announced.clone());
    tick(&mut peer, ms(25));
    peer.receive(ms(30), 5, Message::Fill { digest: digest(&announced), parts: vec![0].into() }.encode());
    tick(&mut peer, ms(30));
    assert_eq!(pull(&list, &mut peer, |fill| fill), (vec![Action::Deliver(0, list)], 2));
}

#[test]
fn validators_are_answered_before_outsiders() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    for seed in 0..10 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let announced = announce(&mut holder, ms(0), &list(Kind::Nullify, 1, &QUORUM));
        for peer in [7, 8, 9, 6] {
            holder.receive(ms(10), peer, ask_all(&announced));
        }
        assert!(matches!(tick(&mut holder, ms(100))[0], Action::Send(6, _)));
    }
}

#[test]
fn silent_holders_double_the_asks_up_to_what_credit_bears() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (mut peer, widths) in [(ahead(free(6)), [1, 2, 3, 0, 0]), (ahead(node(6)), [1, 2, 2, 1, 0])] {
        for from in 0..6 {
            peer.receive(ms(50), from, announcement(from, &list));
        }
        peer.take();
        let mut asked = Vec::new();
        for (round, width) in widths.into_iter().enumerate() {
            let at = 75 + 200 * round as u64;
            assert!(tick(&mut peer, ms(at - 1)).is_empty());
            let round = asks(&tick(&mut peer, ms(at)));
            assert_eq!(round.len(), width, "at {at}");
            asked.extend(round.into_iter().map(|(to, _)| to));
        }
        asked.sort();
        assert_eq!(asked, [0, 1, 2, 3, 4, 5]);
        assert_eq!(peer.wake(), None);
        // Repeats start a new search.
        (0..6).for_each(|from| peer.receive(ms(2000), from, announcement(from, &list)));
        assert_eq!([2025, 2225].map(|at| asks(&tick(&mut peer, ms(at))).len()), [1, 2]);
    }
}

#[test]
fn a_cheater_that_fails_again_and_again_widens_a_round_by_one() {
    let (list, other) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Notarize, 3, &[1, 2, 3, 4, 5]));
    let mut peer = free(6);
    let false_offer = announcement(5, &other);
    peer.receive(ms(0), 5, false_offer.clone());
    for step in 0..10 {
        assert_eq!(asks(&tick(&mut peer, ms(25 + step))).len(), 1);
        peer.receive(ms(25 + step), 5, false_offer.clone());
        if step == 9 {
            (0..5).for_each(|from| peer.receive(ms(34), from, announcement(from, &list)));
        }
        peer.receive(ms(25 + step), 5, refusal(&false_offer));
    }
    assert_eq!(asks(&tick(&mut peer, ms(35))).len(), 2);
}

#[test]
fn a_holder_that_repeats_is_reached_though_cheaters_keep_the_search_alive() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    // Holder 0 has failed while links were bad.
    for view in 10..13 {
        let old = self::list(Kind::Nullify, view, &QUORUM);
        peer.receive(ms(0), 0, announcement(0, &old));
        tick(&mut peer, ms(25));
        tick(&mut peer, ms(225));
        announce(&mut peer, ms(225), &old);
    }
    // The cheaters name lists of which we lack less, so that all other keys favour them.
    let cheaper = self::list(Kind::Notarize, 3, &[1, 2, 3, 4, 5]);
    hear(&mut peer, Kind::Notarize, 3, &[5]);
    let mut asked = Vec::new();
    for round in 0..12 {
        for from in [4, 5] {
            peer.receive(ms(1000 + 200 * round), from, announcement(from, &cheaper));
        }
        if round % 4 == 0 {
            peer.receive(ms(1000 + 200 * round), 0, announcement(0, &list));
        }
        asked.extend(asks(&tick(&mut peer, ms(1025 + 200 * round))).into_iter().map(|(to, _)| to));
    }
    assert_eq!(asked.iter().filter(|to| **to == 0).count(), 3);
}

#[test]
fn a_list_of_which_less_is_missing_is_asked_for_first() {
    let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    for view in 1..20 {
        hear(&mut peer, Kind::Nullify, view, &[0, 1]);
        let (near, far) = (list(Kind::Nullify, view, &QUORUM), list(Kind::Nullify, view, &[1, 2, 3, 4, 5]));
        peer.receive(ms(1000 * view), 0, announcement(0, &near));
        peer.receive(ms(1000 * view), 1, announcement(1, &far));
        assert_eq!(asks(&tick(&mut peer, ms(1000 * view + 25)))[0].0, 0);
        announce(&mut peer, ms(1000 * view + 30), &near);
    }
}

/// Validator 0 has failed once. It then answers an ask for `given`, and our engine sends `sent`.
/// Gives the holder that the next search asks first, where all else favours validator 0.
fn first_after(given: &Bytes, sent: Option<&Bytes>, me: Option<Peer>) -> Peer {
    let mut peer = Node::new(Settings::default(), LAYOUT, 5, N, me, 32, [6; 32]);
    peer.receive(ms(0), 0, announcement(0, &list(Kind::Nullify, 1, &QUORUM)));
    tick(&mut peer, ms(25));
    tick(&mut peer, ms(225));
    pull(given, &mut peer, |fill| fill);
    if let Some(sent) = sent {
        peer.broadcast(ms(300), sent.clone());
    }
    let next = list(Kind::Notarize, 9, &QUORUM);
    hear(&mut peer, Kind::Notarize, 9, &[0]);
    (0..2).for_each(|from| peer.receive(ms(5000), from, announcement(from, &next)));
    asks(&tick(&mut peer, ms(5025)))[0].0
}

#[test]
fn a_failure_is_forgiven_only_for_an_answer_that_the_engine_takes_up() {
    let (given, other) = (list(Kind::Nullify, 3, &QUORUM), list(Kind::Nullify, 3, &[1, 2, 3, 4, 5]));
    for me in [Some(6), None] {
        assert_eq!(first_after(&given, Some(&given), me), 0);
        assert_eq!(first_after(&given, Some(&other), me), 1);
        assert_eq!(first_after(&given, None, me), 1);
    }
}

#[test]
fn a_certificate_under_our_finalization_is_not_announced() {
    let top = list(Kind::Finalize, 5, &QUORUM);
    let cases =
        [(Kind::Notarize, 5, 0), (Kind::Finalize, 4, 0), (Kind::Finalize, 5, 1), (Kind::Nullify, 6, 1)];
    for (kind, view, sent) in cases {
        let mut holder = node(0);
        announce(&mut holder, ms(0), &top);
        assert!(holder.broadcast(ms(10), list(kind, view, &QUORUM)));
        assert_eq!(holder.take().len(), sent);
    }
}

#[test]
fn one_certificate_forgives_one_failure() {
    let given = list(Kind::Nullify, 3, &QUORUM);
    let mut peer = node(6);
    let mut holders = [node(0), node(1)];
    for (from, holder) in holders.iter_mut().enumerate() {
        peer.receive(ms(0), from as Peer, announce(holder, ms(0), &given));
    }
    // Both are asked, let their rounds pass, and answer together.
    let asked: Vec<_> = [25, 225, 425].into_iter().flat_map(|at| asks(&tick(&mut peer, ms(at)))).collect();
    for (to, ask) in asked {
        holders[to as usize].receive(ms(500), 6, ask);
        let [Action::Send(6, fill)] = &tick(&mut holders[to as usize], ms(500))[..] else {
            panic!("an answer")
        };
        peer.receive(ms(500), to, fill.clone());
    }
    peer.broadcast(ms(505), given);
    let next = list(Kind::Notarize, 9, &QUORUM);
    hear(&mut peer, Kind::Notarize, 9, &[0, 1]);
    (0..3).for_each(|from| peer.receive(ms(5000), from, announcement(from, &next)));
    let order: Vec<Peer> =
        [5025, 5225].into_iter().flat_map(|at| asks(&tick(&mut peer, ms(at)))).map(|(to, _)| to).collect();
    assert_eq!(order[1], 2);
}

#[test]
fn a_holder_that_is_being_asked_for_one_slot_comes_second_for_another() {
    for busy in [true, false] {
        let mut peer = node(6);
        if busy {
            peer.receive(ms(0), 0, announcement(0, &list(Kind::Nullify, 1, &QUORUM)));
            tick(&mut peer, ms(25));
        }
        let next = list(Kind::Notarize, 9, &QUORUM);
        hear(&mut peer, Kind::Notarize, 9, &[0]);
        (0..2).for_each(|from| peer.receive(ms(50), from, announcement(from, &next)));
        assert_eq!(asks(&tick(&mut peer, ms(75)))[0].0, Peer::from(busy));
    }
}

#[test]
fn of_those_that_failed_the_earliest_goes_first() {
    let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    for (view, from) in [(1, 2), (2, 0), (3, 1)] {
        peer.receive(ms(1000 * view), from, announcement(from, &list(Kind::Nullify, view, &QUORUM)));
        tick(&mut peer, ms(1000 * view + 25));
        tick(&mut peer, ms(1000 * view + 225));
    }
    let next = list(Kind::Nullify, 9, &QUORUM);
    // Without the marks, validator 1 would go first, since its vote has come.
    hear(&mut peer, Kind::Nullify, 9, &[1]);
    (0..3).for_each(|from| peer.receive(ms(9000), from, announcement(from, &next)));
    let order = [9025, 9225, 9425].map(|at| asks(&tick(&mut peer, ms(at)))[0].0);
    assert_eq!(order, [2, 0, 1]);
}

#[test]
fn a_cheater_that_changes_its_digest_after_each_ask_widens_a_round_by_one() {
    let mut peer = free(6);
    let lie = |step: u64| {
        let mut bytes = announcement(5, &list(Kind::Notarize, 3, &QUORUM)).to_vec();
        bytes[1] = step as u8;
        Bytes::from(bytes)
    };
    peer.receive(ms(0), 5, lie(0));
    for step in 0..10 {
        assert_eq!(asks(&tick(&mut peer, ms(25 + 200 * step))).len(), 1);
        peer.receive(ms(30 + 200 * step), 5, lie(step + 1));
    }
    let list = list(Kind::Notarize, 3, &QUORUM);
    (0..5).for_each(|from| peer.receive(ms(2000), from, announcement(from, &list)));
    assert_eq!(asks(&tick(&mut peer, ms(2025))).len(), 2);
}

#[test]
fn an_ask_counts_as_f_parts_though_all_are_claimed() {
    // All votes are held, one with other bytes than the list has. Each ask claims all and counts as two
    // parts. Five asks would just fit two lists, and the rounding of fractions leaves four.
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    for signer in QUORUM {
        let mut other = vote(Kind::Notarize, 3, signer);
        other[50] ^= u8::from(signer == 4);
        peer.vote(ms(0), signer, &other);
    }
    (0..6).for_each(|from| peer.receive(ms(0), from, announcement(from, &list)));
    assert_eq!(asks(&tick(&mut peer, ms(25))).len(), 4);
}

#[test]
fn the_asks_of_one_peer_are_answered_in_the_order_of_their_arrival() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    for seed in 0..10 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let announced: Vec<Bytes> =
            (1..=4).map(|view| announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM))).collect();
        announced.iter().for_each(|bytes| holder.receive(ms(10), 5, ask_all(bytes)));
        let mut order = Vec::new();
        while let Some(now) = holder.wake() {
            for action in tick(&mut holder, now) {
                let Action::Send(_, fill) = action else { panic!("an answer") };
                order.push(digest(&fill));
            }
        }
        assert_eq!(order, announced.iter().map(digest).collect::<Vec<_>>());
    }
}

#[test]
fn a_block_ends_asks_answers_and_replays_for_that_peer() {
    for blocked in [true, false] {
        let mut peer = node(6);
        let ours = announce(&mut peer, ms(0), &list(Kind::Nullify, 1, &QUORUM));
        peer.receive(ms(0), 1, ask_all(&ours));
        // A pinned vote outlasts the block.
        hear(&mut peer, Kind::Notarize, 9, &[1]);
        peer.receive(ms(0), 2, announcement(2, &list(Kind::Notarize, 9, &QUORUM)));
        tick(&mut peer, ms(25));
        peer.receive(ms(30), 1, announcement(1, &list(Kind::Nullify, 5, &QUORUM)));
        peer.block(ms(40), 1, blocked);
        assert_eq!(asks(&tick(&mut peer, ms(55))).is_empty(), blocked);
        assert_eq!(tick(&mut peer, ms(100)).is_empty(), blocked);
        peer.vote(ms(110), 6, &vote(Kind::Notarize, 8, 6));
        assert_eq!(tick(&mut peer, ms(112)).is_empty(), blocked);
    }
}

#[test]
fn a_vote_of_another_epoch_is_not_remembered() {
    for epoch in [5, 6] {
        let mut peer = node(6);
        let mut bytes = vote(Kind::Notarize, 3, 1);
        bytes[1] = epoch;
        peer.vote(ms(0), 1, &bytes);
        assert_eq!(peer.stored() > 0, epoch == 5);
    }
}

#[test]
fn only_the_highest_slots_are_remembered_as_held() {
    let mut peer = node(6);
    for view in 1..=1025 {
        announce(&mut peer, ms(0), &list(Kind::Nullify, view, &QUORUM));
    }
    for (view, held) in [(2, true), (1, false)] {
        peer.receive(ms(0), 0, announcement(0, &list(Kind::Nullify, view, &QUORUM)));
        assert_eq!(peer.wake().is_none(), held);
    }
}

#[test]
fn a_small_gap_is_asked_of_several_holders_at_once() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (heard, width) in [(&[0, 1, 2, 3][..], 3), (&[0, 1, 2][..], 2), (&[0, 1][..], 1)] {
        let mut peer = node(6);
        hear(&mut peer, Kind::Notarize, 3, heard);
        for from in 0..6 {
            peer.receive(ms(50), from, announcement(from, &list));
        }
        assert_eq!(asks(&tick(&mut peer, ms(75))).len(), width);
    }
}

#[test]
fn a_holder_that_failed_is_asked_last_the_next_time() {
    let mut peer = node(6);
    peer.receive(ms(0), 1, announcement(1, &list(Kind::Nullify, 3, &QUORUM)));
    tick(&mut peer, ms(25));
    tick(&mut peer, ms(225));
    for view in 4..20 {
        let list = list(Kind::Nullify, view, &QUORUM);
        let now = 1000 * view;
        peer.receive(ms(now), 1, announcement(1, &list));
        peer.receive(ms(now), 2, announcement(2, &list));
        assert_eq!(asks(&tick(&mut peer, ms(now + 25)))[0].0, 2);
        announce(&mut peer, ms(now + 30), &list);
    }
}

#[test]
fn repeated_false_announcements_do_not_get_ahead_of_a_new_holder() {
    let mut peer = node(6);
    // Holder 2 has failed while links were bad.
    for view in 1..4 {
        peer.receive(ms(1000 * view), 2, announcement(2, &list(Kind::Nullify, view, &QUORUM)));
        tick(&mut peer, ms(1000 * view + 25));
        tick(&mut peer, ms(1000 * view + 225));
    }
    let list = list(Kind::Notarize, 9, &QUORUM);
    peer.receive(ms(9000), 1, announcement(1, &list));
    tick(&mut peer, ms(9025));
    peer.receive(ms(9100), 1, announcement(1, &list));
    peer.receive(ms(9101), 2, announcement(2, &list));
    assert_eq!(asks(&tick(&mut peer, ms(9225)))[0].0, 2);
}

#[test]
fn a_refusal_starts_the_next_round_at_once() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for refused in [true, false] {
        let mut peer = node(6);
        for from in 0..3 {
            peer.receive(ms(50), from, announcement(from, &list));
        }
        let first = asks(&tick(&mut peer, ms(75)))[0].0;
        if refused {
            peer.receive(ms(100), first, refusal(&announcement(first, &list)));
        }
        assert_eq!(asks(&tick(&mut peer, ms(100))).len(), if refused { 2 } else { 0 });
    }
}

#[test]
fn a_holder_waits_for_the_hold_and_answers_once_for_each_announcement() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut holder = node(0);
    let announced = announce(&mut holder, ms(0), &list);
    holder.receive(ms(10), 6, ask_all(&announced));
    holder.receive(ms(20), 6, ask_all(&announced));
    assert!(tick(&mut holder, ms(99)).is_empty());
    assert_eq!(answer(&tick(&mut holder, ms(100))), Some(5));
    holder.receive(ms(200), 6, ask_all(&announced));
    assert_eq!(answer(&tick(&mut holder, ms(200))), None);
    assert_eq!(announce(&mut holder, ms(1000), &list), announced);
    holder.receive(ms(1100), 6, ask_all(&announced));
    assert_eq!(answer(&tick(&mut holder, ms(1100))), Some(5));
}

#[test]
fn an_announcement_withdraws_the_asks_that_it_covers() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let later = [
        (Kind::Notarize, 3, true),
        (Kind::Finalize, 4, true),
        (Kind::Notarize, 4, false),
        (Kind::Finalize, 2, false),
    ];
    for (kind, view, withdrawn) in later {
        let mut holder = node(0);
        let announced = announce(&mut holder, ms(0), &list);
        holder.receive(ms(10), 6, ask_all(&announced));
        holder.receive(ms(90), 6, announcement(6, &self::list(kind, view, &QUORUM)));
        holder.take();
        assert_eq!(tick(&mut holder, ms(100)).is_empty(), withdrawn);
    }
}

/// How many of `lists` certificates a peer draws from a holder that hears `others` announce each.
fn drawn(settings: Settings, others: u32, lists: u64) -> usize {
    let mut holder = node_with(0, settings);
    let mut drawn = 0;
    for view in 1..=lists {
        let list = list(Kind::Finalize, view, &QUORUM);
        let announced = announce(&mut holder, ms(200 * view), &list);
        for from in 1..=others {
            holder.receive(ms(200 * view + 50), from, announced.clone());
        }
        holder.take();
        holder.receive(ms(200 * view + 60), 6, ask_all(&announced));
        drawn += usize::from(answer(&tick(&mut holder, ms(200 * view + 100))).is_some());
    }
    drawn
}

#[test]
fn the_price_rises_with_the_holders_that_the_asker_could_turn_to() {
    let one = Settings { share: NonZeroU32::new(1), ..Settings::default() };
    assert_eq!(drawn(one, 0, 120), 120);
    assert_eq!(drawn(one, 3, 120), 120);
    // Lists have 542 bytes, of which 500 are parts, so a little more than a half and a third is drawn.
    for (others, least, most) in [(4, 60, 70), (5, 40, 46)] {
        assert!((least..=most).contains(&drawn(one, others, 120)), "{others}");
    }
    assert_eq!(drawn(Settings { share: None, ..one }, 5, 120), 120);
}

/// How many of 300 asks a holder answers for a peer that spends its credit at once, when the lists are
/// new or one list is repeated. At a share of 1 and a price of 3 the credit covers a third of them.
fn served(others: u32, repeat: bool) -> usize {
    let mut holder = node_with(0, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    let mut serve = |step: u64| {
        let list = list(Kind::Nullify, if repeat { 1 } else { step }, &QUORUM);
        let announced = announce(&mut holder, ms(1000 * step), &list);
        for from in 1..=others {
            holder.receive(ms(1000 * step + 50), from, announced.clone());
        }
        holder.take();
        holder.receive(ms(1000 * step + 70), 6, ask_all(&announced));
        answer(&tick(&mut holder, ms(1000 * step + 100))).is_some()
    };
    (1..=300).filter(|step| serve(*step)).count()
}

#[test]
fn a_lone_holder_serves_free_and_a_holder_that_repeats_serves_by_lot() {
    assert_eq!(served(2, false), 300);
    assert!((95..=110).contains(&served(5, false)), "{}", served(5, false));
    assert!((140..=190).contains(&served(5, true)), "{}", served(5, true));
}

#[test]
fn newer_finalizations_inherit_the_width_of_failed_rounds() {
    let mut peer = free(6);
    let mut widths = Vec::new();
    for view in 1..=3 {
        let list = list(Kind::Finalize, view, &QUORUM);
        for from in 0..6 {
            peer.receive(ms(200 * view), from, announcement(from, &list));
        }
        widths.push(asks(&tick(&mut peer, ms(200 * view + 25))).len());
    }
    // The third tick also holds a turn, with one ask in each half.
    assert_eq!(widths, [1, 2, 4 + 2]);
}

#[test]
fn a_peer_that_hears_no_votes_draws_every_list_from_the_holders_in_turn() {
    let mut holders: Vec<Node> = (0..7).map(node).collect();
    let mut observer = Relay::<_, Sha256>::new(Settings::default(), LAYOUT, 5, N, None, 32, [8; 32]);
    for view in 1..=60 {
        let (list, now) = (list(Kind::Finalize, view, &QUORUM), 200 * view);
        let announced: Vec<Bytes> =
            holders.iter_mut().map(|holder| announce(holder, ms(now), &list)).collect();
        for (from, bytes) in announced.iter().enumerate() {
            observer.receive(ms(now + 50), from as Peer, bytes.clone());
            for (_, holder) in holders.iter_mut().enumerate().filter(|(to, _)| *to != from) {
                holder.receive(ms(now + 50), from as Peer, bytes.clone());
            }
        }
        holders.iter_mut().for_each(|holder| drop(holder.take()));
        let [(to, ask)] = &asks(&tick(&mut observer, ms(now + 75)))[..] else { panic!("one ask") };
        holders[*to as usize].receive(ms(now + 125), 7, ask.clone());
        let [Action::Send(7, fill)] = &tick(&mut holders[*to as usize], ms(now + 125))[..] else {
            panic!("one answer")
        };
        observer.receive(ms(now + 175), *to, fill.clone());
        assert_eq!(observer.take(), [Action::Deliver(*to, list.clone())]);
        assert!(observer.broadcast(ms(now + 180), list));
        assert!(observer.take().is_empty());
    }
}

#[test]
fn the_pace_spaces_answers_and_peers_take_turns_in_a_secret_order() {
    // An answer has 534 bytes, so it takes 10 ms.
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    let mut first = Vec::new();
    for seed in 0..20 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let announced: Vec<Bytes> =
            (1..=4).map(|view| announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM))).collect();
        for bytes in &announced {
            holder.receive(ms(10), 5, ask_all(bytes));
        }
        holder.receive(ms(20), 6, ask_all(&announced[0]));
        let mut order = Vec::new();
        while let Some(now) = holder.wake() {
            for action in tick(&mut holder, now) {
                let Action::Send(peer, _) = action else { panic!("an answer") };
                order.push((peer, now.as_millis()));
            }
        }
        let peers: Vec<Peer> = order.iter().map(|(peer, _)| *peer).collect();
        assert!(peers == [5, 6, 5, 5, 5] || peers == [6, 5, 5, 5, 5]);
        assert!(order.windows(2).all(|pair| pair[1].1 >= pair[0].1 + 7), "{order:?}");
        first.push(peers[0]);
    }
    assert!(first.contains(&5) && first.contains(&6));
}

/// Peer 8 is no validator and asks for four certificates, and peer 9 for one.
#[test]
fn peers_outside_the_committee_take_turns() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    for seed in 0..20 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let announced: Vec<Bytes> =
            (1..=4).map(|view| announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM))).collect();
        announced.iter().for_each(|bytes| holder.receive(ms(10), 8, ask_all(bytes)));
        holder.receive(ms(10), 9, ask_all(&announced[0]));
        let first = [tick(&mut holder, ms(100)), tick(&mut holder, ms(110))].concat();
        assert!(first.iter().any(|action| matches!(action, Action::Send(9, _))), "{seed}");
    }
}

/// Member 6 withdraws its ask for the first certificate after member 5 was served, and gains no place.
#[test]
fn a_withdrawn_ask_saves_no_place() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    let mut first = Vec::new();
    for seed in 0..20 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let (old, new) = (list(Kind::Nullify, 1, &QUORUM), list(Kind::Nullify, 2, &QUORUM));
        let announced = announce(&mut holder, ms(0), &old);
        [5, 6].iter().for_each(|peer| holder.receive(ms(0), *peer, ask_all(&announced)));
        if !matches!(tick(&mut holder, ms(100))[..], [Action::Send(5, _)]) {
            continue;
        }
        holder.receive(ms(101), 6, announcement(6, &old));
        holder.take();
        let announced = announce(&mut holder, ms(1000), &new);
        [5, 6].iter().for_each(|peer| holder.receive(ms(1000), *peer, ask_all(&announced)));
        first.push(matches!(tick(&mut holder, ms(1100))[..], [Action::Send(5, _)]));
    }
    assert!(first.contains(&true) && first.contains(&false));
}

/// Member 6 skips the first certificate, and gains no place ahead of member 5 for the second.
#[test]
fn a_skipped_certificate_saves_no_place() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    let mut first = Vec::new();
    for seed in 0..20 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        for (view, askers) in [(1, &[5][..]), (2, &[5, 6])] {
            let at = ms(1000 * view);
            let announced = announce(&mut holder, at, &list(Kind::Nullify, view, &QUORUM));
            askers.iter().for_each(|peer| holder.receive(at, *peer, ask_all(&announced)));
            let Some(Action::Send(peer, _)) = tick(&mut holder, at + ms(100)).first().cloned() else {
                panic!("an answer")
            };
            first.extend((view == 2).then_some(peer));
        }
    }
    assert!(first.contains(&5) && first.contains(&6));
}

#[test]
fn a_blocked_peer_is_not_heard_and_what_it_sends_whole_stops_no_round() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for blocked in [true, false] {
        let mut peer = node(6);
        peer.block(ms(0), 1, blocked);
        peer.receive(ms(10), 1, announcement(1, &list));
        assert_eq!(peer.wake().is_none(), blocked);
        peer.receive(ms(10), 2, announcement(2, &list));
        peer.receive(ms(20), 1, list.clone());
        assert_eq!(asks(&tick(&mut peer, ms(35))).len(), usize::from(blocked));
    }
}

#[test]
fn a_holder_whose_vote_we_have_is_asked_first() {
    let mut peer = node(6);
    for view in 1..20 {
        let list = list(Kind::Nullify, view, &QUORUM);
        hear(&mut peer, Kind::Nullify, view, &[2]);
        peer.receive(ms(1000 * view), 1, announcement(1, &list));
        peer.receive(ms(1000 * view), 2, announcement(2, &list));
        assert_eq!(asks(&tick(&mut peer, ms(1000 * view + 25)))[0].0, 2);
        announce(&mut peer, ms(1000 * view + 30), &list);
    }
}

#[test]
fn a_holder_at_which_credit_may_fall_short_is_asked_last() {
    let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
    let offer = |peer: &mut Node, view: u64| {
        let list = list(Kind::Nullify, view, &QUORUM);
        (0..6).for_each(|from| peer.receive(ms(1000 * view), from, announcement(from, &list)));
        list
    };
    let list = offer(&mut peer, 1);
    let drained = asks(&tick(&mut peer, ms(1025)))[0].0;
    announce(&mut peer, ms(1030), &list);
    // All else favours it: we hold its vote, and lack one part of its list where we lack two of the others.
    let rest: Vec<u32> = (0..6).filter(|other| *other != drained).collect();
    let mut near = vec![drained, rest[0], rest[1], rest[2], rest[3]];
    near.sort();
    hear(&mut peer, Kind::Nullify, 2, &[drained, rest[0], rest[1], rest[2]]);
    for from in 0..6 {
        let list = self::list(Kind::Nullify, 2, if from == drained { &near } else { &rest });
        peer.receive(ms(2000), from, announcement(from, &list));
    }
    assert_ne!(asks(&tick(&mut peer, ms(2025)))[0].0, drained);
}

#[test]
fn a_holder_whose_list_the_engine_ignores_goes_to_the_back_each_time() {
    let (list, other) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Notarize, 3, &[1, 2, 3, 4, 5]));
    let mut peer = ahead(node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() }));
    let mut holder = node(0);
    hear(&mut peer, Kind::Notarize, 3, &[0]);
    let mut asked = Vec::new();
    for round in 0..4 {
        let at = 200 * round;
        peer.receive(ms(at), 0, announce(&mut holder, ms(at), &list));
        peer.receive(ms(at), 1, announcement(1, &other));
        let [(to, ask)] = &asks(&tick(&mut peer, ms(at + 125)))[..] else { panic!("one ask") };
        asked.push(*to);
        if *to == 0 {
            holder.receive(ms(at + 125), 6, ask.clone());
            let [Action::Send(6, fill)] = &tick(&mut holder, ms(at + 125))[..] else { panic!("an answer") };
            peer.receive(ms(at + 125), 0, fill.clone());
            peer.take();
        }
    }
    assert_eq!(asked, [0, 1, 0, 1]);
}

#[test]
fn a_round_that_a_block_cuts_short_marks_nobody() {
    for late in [false, true] {
        let mut peer = node(6);
        let first = list(Kind::Nullify, 1, &QUORUM);
        peer.receive(ms(0), 0, announcement(0, &first));
        tick(&mut peer, ms(25));
        peer.receive(ms(30), 5, list(Kind::Nullify, 1, &[1, 2, 3, 4, 5]));
        let at = if late { 225 } else { 35 };
        peer.block(ms(at), 5, true);
        tick(&mut peer, ms(at));
        assert_eq!(peer.wake().is_some(), !late);
        announce(&mut peer, ms(230), &first);
        let next = list(Kind::Notarize, 9, &QUORUM);
        hear(&mut peer, Kind::Notarize, 9, &[0]);
        (0..2).for_each(|from| peer.receive(ms(1000), from, announcement(from, &next)));
        assert_eq!(asks(&tick(&mut peer, ms(1025)))[0].0, Peer::from(late));
    }
}

#[test]
fn only_a_validator_s_certificate_stops_the_rounds() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for (from, stops) in [(1, true), (7, false)] {
        let mut peer = node(6);
        peer.receive(ms(0), 0, announcement(0, &list));
        peer.receive(ms(10), from, list.clone());
        assert_eq!(asks(&tick(&mut peer, ms(25))).is_empty(), stops);
    }
}

#[test]
fn view_zero_is_never_wanted() {
    for view in [0, 1] {
        let mut peer = node(6);
        peer.receive(ms(0), 0, announcement(0, &list(Kind::Nullify, view, &QUORUM)));
        assert_eq!(peer.wake().is_some(), view == 1);
    }
}

#[test]
fn votes_that_come_before_the_engine_has_voted_are_replayed() {
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 1, &[2]);
    peer.vote(ms(10), 6, &vote(Kind::Nullify, 1, 6));
    hear(&mut peer, Kind::Notarize, 1, &[3]);
    assert_eq!(tick(&mut peer, ms(12)), [Action::Replay(2, vote(Kind::Notarize, 1, 2).into())]);
}

#[test]
fn an_offer_with_a_running_ask_does_not_give_way() {
    for asked in [true, false] {
        let mut peer = node_with(6, Settings { announced: 1, ..Settings::default() });
        let (first, mut holder) = (list(Kind::Nullify, 1, &QUORUM), node(0));
        peer.receive(ms(0), 0, announce(&mut holder, ms(0), &first));
        let sent = asks(&tick(&mut peer, ms(if asked { 25 } else { 24 })));
        peer.receive(ms(30), 0, announcement(0, &list(Kind::Nullify, 2, &QUORUM)));
        assert_eq!(asks(&tick(&mut peer, ms(55))).len(), 1);
        for (_, ask) in sent {
            holder.receive(ms(100), 6, ask);
            let [Action::Send(6, fill)] = &tick(&mut holder, ms(100))[..] else { panic!("an answer") };
            peer.receive(ms(100), 0, fill.clone());
            assert_eq!(peer.take(), [Action::Deliver(0, first.clone())]);
        }
    }
}

#[test]
fn an_offer_is_not_asked_again_while_its_ask_is_young() {
    for (at, again) in [(35, 0), (225, 1)] {
        let mut peer = node(6);
        let first = list(Kind::Nullify, 1, &QUORUM);
        peer.receive(ms(0), 0, announcement(0, &first));
        tick(&mut peer, ms(25));
        peer.receive(ms(30), 0, announcement(0, &first));
        peer.receive(ms(30), 5, list(Kind::Nullify, 1, &[1, 2, 3, 4, 5]));
        peer.block(ms(at), 5, true);
        assert_eq!(asks(&tick(&mut peer, ms(at))).len(), again);
    }
}

#[test]
fn a_repeat_does_not_start_the_hold_again() {
    let list = list(Kind::Nullify, 3, &QUORUM);
    let mut holder = node(0);
    let announced = announce(&mut holder, ms(0), &list);
    announce(&mut holder, ms(60), &list);
    holder.receive(ms(70), 6, ask_all(&announced));
    assert_eq!(holder.wake(), Some(ms(100)));
}

#[test]
fn offers_with_running_asks_at_most_double_the_places() {
    let mut peer = node_with(6, Settings { announced: 2, ..Settings::default() });
    let mut stored = Vec::new();
    for view in 1..7 {
        peer.receive(ms(26 * view), 0, announcement(0, &list(Kind::Nullify, view, &QUORUM)));
        tick(&mut peer, ms(26 * view + 25));
        stored.push(peer.stored() / 9);
    }
    assert_eq!(stored, [1, 2, 3, 4, 4, 4]);
}

#[test]
fn a_refusal_marks_a_holder_for_other_slots_too() {
    for refuses in [true, false] {
        let mut peer = node(6);
        let first = list(Kind::Nullify, 1, &QUORUM);
        peer.receive(ms(0), 0, announcement(0, &first));
        tick(&mut peer, ms(25));
        if refuses {
            peer.receive(ms(100), 0, refusal(&announcement(0, &first)));
        }
        announce(&mut peer, ms(110), &first);
        let next = list(Kind::Notarize, 9, &QUORUM);
        hear(&mut peer, Kind::Notarize, 9, &[0]);
        (0..2).for_each(|from| peer.receive(ms(1000), from, announcement(from, &next)));
        assert_eq!(asks(&tick(&mut peer, ms(1025)))[0].0, Peer::from(refuses));
    }
}

#[test]
fn a_list_that_waited_in_vain_starts_at_the_width_of_the_finalization() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    let mut peer = ahead(free(6));
    (0..6).for_each(|from| peer.receive(ms(50), from, announcement(from, &low)));
    (1..6).for_each(|from| peer.receive(ms(60), from, announcement(from, &high)));
    for (at, width) in [(75, 1), (275, 2), (475, 2)] {
        assert_eq!(asks(&tick(&mut peer, ms(at))).len(), width);
    }
    (1..6).for_each(|from| peer.receive(ms(500), from, refusal(&announcement(from, &high))));
    tick(&mut peer, ms(500));
    assert_eq!(asks(&tick(&mut peer, ms(675))).len(), 4);
}

/// A layout that does not fit the lists that it is given.
#[derive(Clone)]
struct Askew;

impl Layout for Askew {
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        LAYOUT.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        LAYOUT.shape(n, frame).map(|shape| Shape { part: shape.part - 1, ..shape })
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LAYOUT.part(signature)
    }
}

#[test]
fn a_list_that_would_not_join_again_passes_whole() {
    let mut holder = Relay::<_, Sha256>::new(Settings::default(), Askew, 5, N, Some(0), 32, [0; 32]);
    assert!(!holder.broadcast(ms(0), list(Kind::Notarize, 3, &QUORUM)));
}

/// The engine's body has one byte less than the list, or one more, or is a constant of its length. The call that
/// cuts the byte off, or that gives the constant, borrows.
#[derive(Clone, Copy)]
enum Lends {
    Less,
    More,
    Other,
}

static OTHER: [u8; 5 * PART + 6] = [1; 5 * PART + 6];

impl Layout for Lends {
    fn arrange<'a>(&self, _: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        Some(match self {
            Lends::Less => Cow::Owned([body, &[7]].concat()),
            Lends::More => Cow::Borrowed(body.split_last()?.1),
            Lends::Other => Cow::Owned(list(Kind::Notarize, 3, &QUORUM)[36..].to_vec()),
        })
    }

    fn restore<'a>(&self, _: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        Some(match self {
            Lends::Less => Cow::Borrowed(arranged.split_last()?.1),
            Lends::More => Cow::Owned([arranged, &[7]].concat()),
            Lends::Other => Cow::Borrowed(&OTHER),
        })
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        LAYOUT.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        LAYOUT.shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LAYOUT.part(signature)
    }
}

#[test]
fn a_layout_may_lend_other_bytes_than_its_input() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let (less, more) = (list[..list.len() - 1].to_vec(), [&list[..], &[7]].concat());
    for (layout, whole) in
        [(Lends::Less, less), (Lends::More, more), (Lends::Other, [&list[..36], &OTHER].concat())]
    {
        let relay = |me| Relay::<_, Sha256>::new(Settings::default(), layout, 5, N, Some(me), 32, [6; 32]);
        let (mut holder, mut peer) = (relay(0), relay(6));
        assert!(holder.broadcast(ms(0), whole.clone().into()));
        let [Action::Broadcast(announced)] = &holder.take()[..] else { panic!("one announcement") };
        QUORUM.into_iter().for_each(|signer| peer.vote(ms(0), signer, &vote(Kind::Notarize, 3, signer)));
        peer.receive(ms(0), 0, announced.clone());
        peer.tick(ms(25));
        assert_eq!(peer.take(), [Action::Deliver(0, whole.into())]);
    }
}

/// A layout that gives one shape for each frame, and a frame of one byte for each body.
#[derive(Clone)]
struct Fixed(Shape);

impl Layout for Fixed {
    fn frame(&self, _: usize, body: &[u8]) -> Option<Vec<u8>> {
        Some(body[..1].to_vec())
    }

    fn shape(&self, _: usize, _: &[u8]) -> Option<Shape> {
        Some(self.0.clone())
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LAYOUT.part(signature)
    }
}

#[test]
fn a_shape_with_no_part_or_beyond_its_frame_is_malformed() {
    for (parts, head, tail, fits) in
        [(1, 1, 0, true), (1, 0, 1, true), (0, 1, 0, false), (1, 2, 0, false), (1, 0, 2, false)]
    {
        let layout = Fixed(Shape { signers: vec![0; parts], part: PART, head, tail });
        let relay =
            |me| Relay::<_, Sha256>::new(Settings::default(), layout.clone(), 5, N, Some(me), 32, [6; 32]);
        let body = vec![7; head + parts * PART + tail];
        assert_eq!(relay(0).broadcast(ms(0), [subject(Kind::Notarize, 3), body].concat().into()), fits);
        let mut peer = relay(6);
        let (subject, frame, digest) =
            (subject(Kind::Notarize, 3).into(), vec![7].into(), vec![5; 32].into());
        peer.receive(ms(0), 5, Message::Announce { subject, frame, digest }.encode());
        peer.tick(ms(25));
        assert_eq!(
            (asks(&peer.take()).len(), peer.take_counts().malformed),
            (usize::from(fits), u64::from(!fits))
        );
    }
}

#[test]
fn a_shape_with_too_many_or_too_long_parts_is_malformed() {
    let (most, longest) = (N + 1, u32::MAX as usize);
    for (parts, part, fits) in [
        (2, 1 << 63, false),
        (2, longest + 1, false),
        (2, longest, true),
        (most + 1, 0, false),
        (most, 0, true),
    ] {
        let layout = Fixed(Shape { signers: vec![NOBODY; parts], part, head: 1, tail: 0 });
        let relay =
            |me| Relay::<_, Sha256>::new(Settings::default(), layout.clone(), 5, N, Some(me), 32, [6; 32]);
        let mut peer = relay(6);
        let (subject, frame, digest): (Bytes, Bytes, Bytes) =
            (subject(Kind::Notarize, 3).into(), vec![7].into(), vec![5; 32].into());
        let whole = [&subject[..], &frame].concat();
        peer.receive(ms(0), 5, Message::Announce { subject, frame, digest: digest.clone() }.encode());
        peer.tick(ms(25));
        let seen = (asks(&peer.take()).len(), peer.take_counts().malformed);
        // An answer that names all parts and holds no byte of them.
        let mut named = Vec::new();
        wire::write_bits(&mut named, &vec![true; parts]);
        peer.receive(ms(30), 5, Message::Fill { digest, parts: named.into() }.encode());
        assert_eq!(seen, (usize::from(fits), u64::from(!fits)), "{parts} {part}");
        assert_eq!(relay(0).broadcast(ms(0), whole.into()), fits && part == 0, "{parts} {part}");
    }
}

/// Lists, and beside them a form that is one part.
#[derive(Clone)]
struct Mixed;

impl Layout for Mixed {
    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        LAYOUT.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        let one = || Shape { signers: vec![NOBODY], part: PART, head: 1, tail: 0 };
        if frame == [2] { Some(one()) } else { LAYOUT.shape(n, frame) }
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LAYOUT.part(signature)
    }
}

#[test]
fn an_offer_of_one_part_does_not_pass_a_list_of_which_two_are_missing() {
    let mut peer = Relay::<_, Sha256>::new(Settings::default(), Mixed, 5, N, Some(6), 32, [6; 32]);
    for signer in [0, 1, 2, 5] {
        peer.vote(ms(0), signer, &vote(Kind::Notarize, 3, signer));
    }
    let (subject, frame, digest) = (subject(Kind::Notarize, 3).into(), vec![2].into(), vec![5; 32].into());
    peer.receive(ms(0), 5, Message::Announce { subject, frame, digest }.encode());
    peer.receive(ms(0), 0, announcement(0, &list(Kind::Notarize, 3, &QUORUM)));
    peer.tick(ms(25));
    assert_eq!(asks(&peer.take())[0].0, 0);
}

#[test]
fn a_blocked_sender_reopens_the_slot() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    for blocked in [0, 3] {
        let mut peer = node(6);
        pull(&list, &mut peer, |fill| fill);
        peer.receive(ms(180), 1, announcement(1, &list));
        assert!(tick(&mut peer, ms(185)).is_empty());
        peer.block(ms(190), blocked, true);
        assert_eq!(asks(&tick(&mut peer, ms(190))).len(), usize::from(blocked == 0));
    }
}

#[test]
fn a_list_that_the_engine_never_took_up_is_fetched_again_from_one_holder_at_a_time() {
    let list = list(Kind::Nullify, 3, &QUORUM);
    let mut peer = node(6);
    pull(&list, &mut peer, |fill| fill);
    (1..6).for_each(|from| peer.receive(ms(200), from, announcement(from, &list)));
    assert!(tick(&mut peer, ms(374)).is_empty());
    assert_eq!(asks(&tick(&mut peer, ms(375))).len(), 1);
}

#[test]
fn a_finalization_that_the_engine_never_judged_holds_lower_lists_back_once() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 900, &QUORUM));
    let mut peer = node(6);
    pull(&high, &mut peer, |fill| fill);
    peer.receive(ms(200), 1, announcement(1, &low));
    let first = (200..3000).find(|now| {
        peer.receive(ms(*now), 0, high.clone());
        !asks(&tick(&mut peer, ms(*now))).is_empty()
    });
    assert!((375..=575).contains(&first.unwrap()));
}

#[test]
fn a_sender_whose_list_is_ignored_is_marked_though_it_announces_higher_slots() {
    let first_asked = |wipe: bool| {
        let mut peer = node(6);
        for round in 0..5u64 {
            let (at, top) = (190 * round, 916 + 16 * round);
            for view in (top - 15..top).filter(|_| wipe) {
                peer.receive(ms(at), 5, announcement(5, &list(Kind::Nullify, view, &QUORUM)));
            }
            let last = list(Kind::Finalize, top, &QUORUM);
            peer.receive(ms(at), 5, announcement(5, &last));
            peer.receive(ms(at), 5, last);
            (at..at + if round < 4 { 190 } else { 100 }).for_each(|now| drop(tick(&mut peer, ms(now))));
        }
        let fresh = list(Kind::Notarize, 5000, &QUORUM);
        peer.vote(ms(860), 5, &vote(Kind::Notarize, 5000, 5));
        peer.receive(ms(860), 0, announcement(0, &fresh));
        peer.receive(ms(860), 5, announcement(5, &fresh));
        let wanted = digest(&announcement(0, &fresh));
        asks(&tick(&mut peer, ms(885))).iter().find(|(_, ask)| digest(ask) == wanted).unwrap().0
    };
    assert_eq!((first_asked(false), first_asked(true)), (0, 0));
}

#[test]
fn an_answer_that_the_engine_takes_up_leaves_no_mark_though_higher_slots_are_announced() {
    let first_asked = |pushed: bool| {
        let (mut peer, mut holder, given) = (node(6), node(0), list(Kind::Nullify, 3, &QUORUM));
        peer.receive(ms(50), 0, announce(&mut holder, ms(0), &given));
        let [(0, ask)] = &asks(&tick(&mut peer, ms(75)))[..] else { panic!("one ask") };
        (4..20).for_each(|v| peer.receive(ms(80), 0, announcement(0, &list(Kind::Nullify, v, &QUORUM))));
        holder.receive(ms(100), 6, ask.clone());
        let [Action::Send(6, fill)] = &tick(&mut holder, ms(100))[..] else { panic!("an answer") };
        peer.receive(ms(104), 0, fill.clone());
        assert_eq!(peer.take(), [Action::Deliver(0, given.clone())]);
        if pushed {
            peer.receive(ms(104), 0, announcement(0, &list(Kind::Nullify, 20, &QUORUM)));
        }
        peer.broadcast(ms(104), given);
        peer.broadcast(ms(104), list(Kind::Finalize, 30, &QUORUM));
        let next = list(Kind::Notarize, 40, &QUORUM);
        hear(&mut peer, Kind::Notarize, 40, &[0]);
        (0..2).for_each(|from| peer.receive(ms(5000), from, announcement(from, &next)));
        asks(&tick(&mut peer, ms(5025)))[0].0
    };
    assert_eq!((first_asked(false), first_asked(true)), (0, 0));
}

#[test]
fn a_sender_stops_one_slot_once_though_it_announces_higher_slots() {
    let high = list(Kind::Finalize, 900, &QUORUM);
    let run = |wipe: bool| {
        let mut peer = node(6);
        peer.receive(ms(0), 5, announcement(5, &high));
        peer.receive(ms(1), 5, high.clone());
        for view in (901..917).filter(|_| wipe) {
            peer.receive(ms(2), 5, announcement(5, &list(Kind::Nullify, view, &QUORUM)));
        }
        peer.receive(ms(100), 0, announcement(0, &list(Kind::Finalize, 900, &[0, 1, 2, 3, 6])));
        peer.receive(ms(101), 5, high.clone());
        (100..1000).find(|now| asks(&tick(&mut peer, ms(*now))).iter().any(|(to, _)| *to == 0)).unwrap()
    };
    let (plain, wiped) = (run(false), run(true));
    assert!(wiped <= plain, "first ask to the honest holder: plain {plain} ms, wiped {wiped} ms");
}

#[test]
fn a_sender_that_pushes_out_what_it_gave_is_marked() {
    let first_asked = |slots: u64| {
        let mut peer = node(6);
        for view in 900..900 + slots {
            let whole = list(Kind::Nullify, view, &QUORUM);
            peer.receive(ms(0), 5, announcement(5, &whole));
            peer.receive(ms(0), 5, whole);
        }
        peer.broadcast(ms(1), list(Kind::Finalize, 2000, &QUORUM));
        let fresh = list(Kind::Notarize, 5000, &QUORUM);
        peer.vote(ms(10), 5, &vote(Kind::Notarize, 5000, 5));
        peer.receive(ms(10), 0, announcement(0, &fresh));
        peer.receive(ms(10), 5, announcement(5, &fresh));
        asks(&tick(&mut peer, ms(35)))[0].0
    };
    assert_eq!((first_asked(32), first_asked(33)), (5, 0));
}

#[test]
fn a_finalization_that_an_honest_validator_holds_goes_before_lower_lists() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    for (holders, wanted) in [(3, &high), (2, &low)] {
        let mut peer = node(6);
        peer.receive(ms(50), 0, announcement(0, &low));
        for from in 1..=holders {
            peer.receive(ms(70), from, announcement(from, &high));
        }
        let early = asks(&tick(&mut peer, ms(75)));
        assert_eq!(early.is_empty(), holders == 3);
        let round = [early, asks(&tick(&mut peer, ms(95)))].concat();
        assert_eq!(round.len(), if holders == 3 { 1 } else { 2 });
        assert_eq!(digest(&round[0].1), digest(&announcement(0, wanted)));
    }
}

#[test]
fn a_lower_list_stops_waiting_when_the_finalization_fails() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    let wants_low = |actions: Vec<Action>| {
        asks(&actions).iter().any(|(_, ask)| digest(ask) == digest(&announcement(0, &low)))
    };
    // The honest holder 3 was asked long ago in vain, and two more announcements prove nothing.
    let mut peer = node(6);
    peer.receive(ms(0), 3, announcement(3, &high));
    tick(&mut peer, ms(25));
    tick(&mut peer, ms(225));
    peer.receive(ms(2100), 0, announcement(0, &low));
    peer.receive(ms(2110), 1, announcement(1, &high));
    peer.receive(ms(2110), 2, announcement(2, &high));
    assert!(wants_low(tick(&mut peer, ms(2125))));

    // A false finalization is with the engine until its sender is blocked.
    let mut peer = node(6);
    pull(&high, &mut peer, |fill| fill);
    peer.receive(ms(200), 1, announcement(1, &low));
    assert!(!wants_low(tick(&mut peer, ms(225))));
    peer.block(ms(230), 0, true);
    assert!(wants_low(tick(&mut peer, ms(230))));
}

#[test]
fn early_votes_are_replayed_when_the_engine_arrives() {
    for replay in [true, false] {
        let mut peer = node_with(6, Settings { replay, ..Settings::default() });
        hear(&mut peer, Kind::Notarize, 1, &[2]);
        hear(&mut peer, Kind::Notarize, 9, &[1]);
        hear(&mut peer, Kind::Notarize, 10, &[1]);
        announce(&mut peer, ms(10), &list(Kind::Finalize, 8, &QUORUM));
        let expected = Action::Replay(1, vote(Kind::Notarize, 9, 1).into());
        assert_eq!(tick(&mut peer, ms(12)), if replay { vec![expected] } else { vec![] });
        peer.vote(ms(20), 6, &vote(Kind::Notarize, 9, 6));
        let expected = Action::Replay(1, vote(Kind::Notarize, 10, 1).into());
        assert_eq!(tick(&mut peer, ms(22)), if replay { vec![expected] } else { vec![] });
    }
}

#[test]
fn whole_certificates_from_peers_pass_unchanged() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    peer.receive(ms(50), 0, announcement(0, &list));
    peer.receive(ms(60), 1, list.clone());
    assert_eq!(peer.take(), [Action::Deliver(1, list)]);
    assert!(tick(&mut peer, ms(75)).is_empty());
}

#[test]
fn floods_leave_memory_and_waiting_asks_bounded() {
    let mut peer = node(6);
    for view in 1..5000 {
        let list = list(Kind::Nullify, view, &QUORUM);
        peer.receive(ms(view), 5, announcement(5, &list));
        hear(&mut peer, Kind::Nullify, view, &[5]);
        tick(&mut peer, ms(view));
    }
    assert!(peer.stored() < 32 * 110 + 16 * 20, "{}", peer.stored());

    let mut holder = node(0);
    let mut refused = 0;
    for view in 1..5000 {
        let announced = announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM));
        holder.receive(ms(0), 5, ask_all(&announced));
        refused += holder.take().len();
    }
    assert!(holder.stored() <= 64 * 520, "{}", holder.stored());
    assert_eq!(refused, 4999 - 4);
    assert_eq!(tick(&mut holder, ms(100)).len(), 4);
}

#[test]
fn old_lists_are_forgotten_and_then_refused() {
    for (at, kept) in [(1900, true), (2100, false)] {
        let mut holder = node_with(0, Settings { keep_least: 1, ..Settings::default() });
        let announced = announce(&mut holder, ms(0), &list(Kind::Nullify, 3, &QUORUM));
        announce(&mut holder, ms(at), &list(Kind::Nullify, 4, &QUORUM));
        holder.receive(ms(at), 6, ask_all(&announced));
        assert_eq!(answer(&tick(&mut holder, ms(at))).is_some(), kept);
    }
}

#[test]
fn announcements_of_outsiders_and_of_other_epochs_are_ignored() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut other = announcement(0, &list).to_vec();
    other[34] = 6;
    for (from, bytes, wanted) in
        [(7, announcement(0, &list), false), (0, other.into(), false), (0, announcement(0, &list), true)]
    {
        let mut peer = ahead(node(6));
        peer.receive(ms(0), from, bytes);
        assert_eq!((peer.wake().is_some(), !peer.take().is_empty()), (wanted, wanted));
    }
}

#[test]
fn no_input_makes_the_relay_panic() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut holder = node(0);
    let announced = announce(&mut holder, ms(0), &list);
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 3, &[1, 2]);
    peer.receive(ms(0), 0, announced.clone());
    let ask = asks(&tick(&mut peer, ms(25)))[0].1.clone();
    holder.receive(ms(100), 6, ask.clone());
    let [Action::Send(6, fill)] = &tick(&mut holder, ms(100))[..] else { panic!("one answer") };
    let samples =
        [announced.clone(), ask, fill.clone(), refusal(&announced), list, vote(Kind::Nullify, 3, 1).into()];
    let mut state = 1u64;
    for round in 0..200_000u64 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut bytes = samples[(state >> 60) as usize % samples.len()].to_vec();
        let at = (state >> 20) as usize % bytes.len();
        match state >> 58 & 3 {
            0 => bytes.truncate(at),
            1 => bytes[at] = (state >> 8) as u8,
            2 => bytes.insert(at, (state >> 8) as u8),
            _ => {}
        }
        let (now, from) = (ms(100 + round / 10), (state >> 40) as Peer % 9);
        for node in [&mut holder, &mut peer] {
            node.vote(now, from, &bytes);
            node.receive(now, from, bytes.clone().into());
            node.tick(now);
            node.take();
            if round % 1000 == 0 {
                node.broadcast(now, bytes.clone().into());
                node.block(now, from, round % 2000 == 0);
            }
        }
    }
    let (holder, peer) = (holder.take_counts(), peer.take_counts());
    assert!(peer.malformed > 1000 && peer.asked > 20 && holder.refused > 1000, "{holder:?} {peer:?}");
}

#[test]
fn layouts_refuse_frames_that_do_not_fit() {
    assert!(LAYOUT.shape(N, &[0, 7, 0b11111, 7, 7, 7]).is_some());
    for frame in [
        &[0, 8, 0b11111, 7, 7, 7][..],
        &[0, 7, 0x9f, 7, 7, 7],
        &[0, 7, 0, 7, 7, 7],
        &[0, 7, 0b1111, 7, 7, 7],
        &[0, 7, 0b11111, 7, 7],
        &[0; 20],
    ] {
        assert!(LAYOUT.shape(N, frame).is_none(), "{frame:?}");
    }
    assert!(LAYOUT.shape(N, &[0, 7, 0b111111, 0, 0, 0, 0, 0, 7, 7, 7]).is_some());
    assert!(LAYOUT.shape(N, &[0, 7, 0b11111, 0, 0, 0, 0, 0, 0, 7, 7, 7]).is_none());
    assert!(LAYOUT.part(&[0; PART + 256]).is_some());
    assert!(LAYOUT.part(&[0; PART + 257]).is_none() && LAYOUT.part(&[0; PART - 1]).is_none());
    assert!(Whole { max: 10 }.shape(N, &[0, 0, 0, 10]).is_some());
    assert!(Whole { max: 10 }.shape(N, &[0, 0, 0, 11]).is_none());
}

#[test]
fn encodings_are_strict() {
    assert_eq!(wire::read_varint(&[0x80, 1], 0), Some((128, 2)));
    assert_eq!(wire::read_varint(&[0x80, 0], 0), None);
    let mut widest = [0xff; 10];
    widest[9] = 1;
    assert_eq!(wire::read_varint(&widest, 0), Some((u64::MAX, 10)));
    widest[9] = 2;
    assert_eq!(wire::read_varint(&widest, 0), None);
    let refusal = Message::Refuse { digest: vec![1; 32].into() }.encode();
    assert!(Message::decode(&refusal, 32, 32).is_some());
    assert!(Message::decode(&[&refusal[..], &[0]].concat().into(), 32, 32).is_none());
}

#[test]
fn an_ask_with_too_few_prints_is_dropped_and_spends_no_right() {
    let mut holder = node(0);
    let announced = announce(&mut holder, ms(0), &list(Kind::Notarize, 3, &QUORUM));
    let short = Message::Ask { digest: digest(&announced), salt: vec![0; 16].into(), held: vec![1].into() };
    holder.receive(ms(100), 6, short.encode());
    assert!(tick(&mut holder, ms(100)).is_empty());
    holder.receive(ms(100), 6, ask_all(&announced));
    assert_eq!(answer(&tick(&mut holder, ms(100))), Some(5));
}

#[test]
fn the_votes_of_a_blocked_peer_are_forgotten() {
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 3, &[1]);
    assert!(peer.stored() > PART);
    peer.block(ms(0), 1, true);
    hear(&mut peer, Kind::Notarize, 4, &[1]);
    assert_eq!(peer.stored(), 0);
}

#[test]
fn equal_holders_are_asked_in_turn() {
    let mut peer = free(6);
    let mut asked = Vec::new();
    for view in 1..12 {
        let list = list(Kind::Nullify, view, &QUORUM);
        (0..2).for_each(|from| peer.receive(ms(1000 * view), from, announcement(from, &list)));
        asked.push(asks(&tick(&mut peer, ms(1000 * view + 25)))[0].0);
        announce(&mut peer, ms(1000 * view + 30), &list);
    }
    assert!(asked.windows(2).all(|pair| pair[0] != pair[1]));
}

#[test]
fn a_peer_that_is_blocked_later_is_neither_asked_nor_answered_nor_replayed() {
    for blocked in [true, false] {
        let mut peer = node(6);
        let ours = announce(&mut peer, ms(0), &list(Kind::Notarize, 1, &QUORUM));
        peer.receive(ms(0), 1, ask_all(&ours));
        hear(&mut peer, Kind::Notarize, 9, &[1]);
        peer.receive(ms(0), 2, announcement(2, &list(Kind::Notarize, 9, &QUORUM)));
        tick(&mut peer, ms(25));
        peer.receive(ms(30), 1, announcement(1, &list(Kind::Nullify, 3, &QUORUM)));
        peer.block(ms(40), 1, blocked);
        peer.vote(ms(40), 6, &vote(Kind::Notarize, 8, 6));
        let about = |action: &&Action| matches!(action, Action::Send(1, _) | Action::Replay(1, _));
        assert_eq!(tick(&mut peer, ms(100)).iter().filter(about).count(), if blocked { 0 } else { 3 });
    }
}

#[test]
fn votes_of_other_epochs_are_not_kept() {
    for (epoch, kept) in [(5, true), (6, false)] {
        let mut peer = node(6);
        let mut vote = vote(Kind::Notarize, 3, 1);
        vote[1] = epoch;
        peer.vote(ms(0), 1, &vote);
        assert_eq!(peer.stored() > 0, kept);
    }
}

#[test]
fn a_long_run_without_a_finalization_forgets_its_oldest_slots() {
    let mut peer = node(6);
    for view in 1..=1025 {
        announce(&mut peer, ms(view), &list(Kind::Nullify, view, &QUORUM));
    }
    for (view, wanted) in [(2, false), (1, true)] {
        peer.receive(ms(2000), 0, announcement(0, &list(Kind::Nullify, view, &QUORUM)));
        assert_eq!(peer.wake().is_some(), wanted);
    }
}

#[test]
fn a_sender_whose_whole_list_is_ignored_is_marked_also_before_the_first_draw() {
    for (drawn, twice) in [(true, false), (true, true), (false, false), (false, true)] {
        let mut peer = node_with(6, Settings { share: NonZeroU32::new(1), ..Settings::default() });
        if drawn {
            let ours = announce(&mut peer, ms(0), &list(Kind::Nullify, 1, &QUORUM));
            peer.receive(ms(0), 3, ask_all(&ours));
            tick(&mut peer, ms(100));
        }
        let wanted = list(Kind::Notarize, 3, &QUORUM);
        // All other keys of the order favour validator 0.
        hear(&mut peer, Kind::Notarize, 3, &[0]);
        (0..2).for_each(|from| peer.receive(ms(1000), from, announcement(from, &wanted)));
        peer.receive(ms(1010), 0, wanted.clone());
        if twice {
            peer.receive(ms(1011), 0, wanted.clone());
        }
        assert_eq!(asks(&tick(&mut peer, ms(1210)))[0].0, 1);
    }
}

#[test]
fn more_asks_give_a_peer_no_more_lots() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    let mut ahead = [0, 0];
    for (case, fillers) in [0usize, 3].into_iter().enumerate() {
        for seed in 0..1000u32 {
            let mut bytes = [0; 32];
            bytes[..4].copy_from_slice(&seed.to_be_bytes());
            let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, bytes);
            let old: Vec<Bytes> = (1..=3)
                .map(|view| announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM)))
                .collect();
            let new = announce(&mut holder, ms(1000), &list(Kind::Nullify, 4, &QUORUM));
            (1..6).for_each(|from| holder.receive(ms(1050), from, ask_all(&new)));
            // Peer 6 keeps the link busy while peer 5 adds asks for old lists.
            holder.receive(ms(1095), 6, ask_all(&old[0]));
            assert_eq!(tick(&mut holder, ms(1095)).len(), 1);
            old[..fillers].iter().for_each(|bytes| holder.receive(ms(1096), 5, ask_all(bytes)));
            let now = holder.wake().unwrap();
            let Action::Send(to, _) = tick(&mut holder, now).remove(0) else { panic!("an answer") };
            ahead[case] += usize::from(to == 5);
        }
    }
    assert!(ahead[0] > 100 && ahead[1] <= ahead[0] + 60, "{ahead:?}");
}

#[test]
fn a_second_rebuild_from_one_sender_stops_no_round() {
    // A list of the held votes with one more byte before the parts, which the layout lets pass.
    let (plain, at) = (list(Kind::Notarize, 3, &QUORUM), subject(Kind::Notarize, 3).len() + 3);
    let junk: Bytes = [&plain[..at], &[0xff], &plain[at..]].concat().into();
    let (lie, truth) = (announcement(5, &junk), announcement(1, &list(Kind::Notarize, 3, &[1, 2, 3, 4, 5])));
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 3, &QUORUM);
    peer.receive(ms(0), 5, lie.clone());
    peer.receive(ms(5), 1, truth);
    // The first is waited for, and the engine never judges it.
    assert_eq!(tick(&mut peer, ms(25)), [Action::Deliver(5, junk.clone())]);
    peer.receive(ms(200), 5, lie);
    let round = tick(&mut peer, ms(225));
    assert!(round.contains(&Action::Deliver(5, junk)));
    assert_eq!(asks(&round).len(), 1);
}

#[test]
fn a_wait_that_timed_out_hands_no_reach_to_a_finalization() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Finalize, 9, &QUORUM));
    let mut peer = free(6);
    (0..3).for_each(|from| peer.receive(ms(0), from, announcement(from, &low)));
    for now in [25, 26] {
        for (to, _) in asks(&tick(&mut peer, ms(now))) {
            peer.receive(ms(now + 1), to, refusal(&announcement(to, &low)));
        }
    }
    (0..3).for_each(|from| peer.receive(ms(27), from, announcement(from, &low)));
    peer.receive(ms(27), 4, low.clone());
    (1..4).for_each(|from| peer.receive(ms(220), from, announcement(from, &high)));
    assert_eq!(asks(&tick(&mut peer, ms(227))).len(), 1);
}

#[test]
fn an_offer_that_gave_way_and_came_back_widens_no_round() {
    let wanted = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node_with(6, Settings { share: None, announced: 1, ..Settings::default() });
    for round in 0..4 {
        let now = 200 * round;
        (4..6).for_each(|from| peer.receive(ms(now), from, announcement(from, &wanted)));
        tick(&mut peer, ms(now + 25));
        peer.receive(ms(now + 30), 5, refusal(&announcement(5, &wanted)));
        tick(&mut peer, ms(now + 30));
        let other = list(Kind::Nullify, 4 + round, &QUORUM);
        peer.receive(ms(now + 35), 5, announcement(5, &other));
        announce(&mut peer, ms(now + 40), &other);
    }
    (0..6).for_each(|from| peer.receive(ms(800), from, announcement(from, &wanted)));
    assert_eq!(asks(&tick(&mut peer, ms(830))).len(), 3);
}

#[test]
fn two_quick_steps_of_the_engine_lose_no_replay() {
    let mut peer = node(6);
    hear(&mut peer, Kind::Notarize, 9, &[1]);
    peer.vote(ms(10), 6, &vote(Kind::Notarize, 9, 6));
    peer.vote(ms(11), 6, &vote(Kind::Nullify, 10, 6));
    assert_eq!(tick(&mut peer, ms(12)), [Action::Replay(1, vote(Kind::Notarize, 9, 1).into())]);
}

#[test]
fn idle_offers_give_way_before_awaited_ones() {
    let lists = [3, 4, 5].map(|view| announcement(5, &list(Kind::Notarize, view, &QUORUM)));
    let mut peer = node_with(6, Settings { announced: 1, ..Settings::default() });
    peer.receive(ms(0), 5, lists[0].clone());
    assert_eq!(asks(&tick(&mut peer, ms(25))).len(), 1);
    peer.receive(ms(30), 5, lists[1].clone());
    peer.receive(ms(35), 5, lists[2].clone());
    // The first offer is still there, so its refusal counts.
    peer.receive(ms(40), 5, refusal(&lists[0]));
    assert_eq!(peer.wake(), Some(ms(40)));
}

#[test]
fn a_blocked_sender_leaves_no_wait_beside_another() {
    let wanted = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    (0..2).for_each(|from| peer.receive(ms(0), from, announcement(from, &wanted)));
    peer.receive(ms(10), 0, wanted.clone());
    peer.receive(ms(200), 5, wanted.clone());
    assert!(asks(&tick(&mut peer, ms(200))).is_empty());
    assert_eq!(peer.wake(), Some(ms(400)));
    peer.block(ms(201), 5, true);
    assert_eq!(peer.wake(), Some(ms(210)));
}

#[test]
fn an_ask_of_an_earlier_round_holds_up_no_later_one() {
    let wanted = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    peer.receive(ms(0), 0, announcement(0, &wanted));
    assert_eq!(asks(&tick(&mut peer, ms(25))).len(), 1);
    peer.receive(ms(26), 1, announcement(1, &wanted));
    peer.receive(ms(30), 5, wanted.clone());
    peer.block(ms(31), 5, true);
    assert_eq!(asks(&tick(&mut peer, ms(31)))[0].0, 1);
    peer.receive(ms(35), 2, announcement(2, &wanted));
    peer.receive(ms(40), 1, refusal(&announcement(1, &wanted)));
    assert_eq!(asks(&tick(&mut peer, ms(40)))[0].0, 2);
}

#[test]
fn rounds_widen_again_after_a_wait_that_timed_out() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node(6);
    let again =
        |peer: &mut Node, now| (4..6).for_each(|from| peer.receive(ms(now), from, announcement(from, &list)));
    again(&mut peer, 0);
    assert_eq!([25, 225].map(|now| asks(&tick(&mut peer, ms(now))).len()), [1, 1]);
    peer.receive(ms(230), 3, list.clone());
    again(&mut peer, 400);
    assert_eq!(asks(&tick(&mut peer, ms(430))).len(), 1);
    again(&mut peer, 600);
    assert_eq!(asks(&tick(&mut peer, ms(630))).len(), 2);
}

/// Lists of which the relay keeps a second copy.
#[derive(Clone)]
struct Copied;

impl Layout for Copied {
    fn arrange<'a>(&self, _: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        Some(Cow::Owned(body.to_vec()))
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        LAYOUT.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        LAYOUT.shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LAYOUT.part(signature)
    }
}

#[test]
fn a_second_copy_counts_as_stored() {
    let mut holder = Relay::<_, Sha256>::new(Settings::default(), Copied, 5, N, Some(0), 32, [0; 32]);
    assert!(holder.broadcast(ms(0), list(Kind::Notarize, 3, &QUORUM)));
    assert!(holder.stored() > 2 * QUORUM.len() * PART);
}

/// Lists whose parts travel at twice their length.
#[derive(Clone)]
struct Padded;

const WIDE: Lists = Lists { part: 2 * PART, ..LAYOUT };

impl Layout for Padded {
    fn arrange<'a>(&self, _: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        let (parts, tail) = body[3..].split_at(body.len() - 6);
        let wide: Vec<u8> = parts.chunks(PART).flat_map(|part| part.repeat(2)).collect();
        Some(Cow::Owned([&body[..3], &wide, tail].concat()))
    }

    fn restore<'a>(&self, _: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        let (parts, tail) = arranged[3..].split_at(arranged.len() - 6);
        let narrow: Vec<u8> = parts.chunks(2 * PART).flat_map(|part| part[..PART].to_vec()).collect();
        Some(Cow::Owned([&arranged[..3], &narrow, tail].concat()))
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        WIDE.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        WIDE.shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        WIDE.part(signature)
    }
}

#[test]
fn full_credit_covers_a_whole_answer_of_padded_parts() {
    let mut holder = Relay::<_, Sha256>::new(Settings::default(), Padded, 5, N, Some(0), 32, [0; 32]);
    assert!(holder.broadcast(ms(0), list(Kind::Notarize, 3, &QUORUM)));
    let [Action::Broadcast(announced)] = &holder.take()[..] else { panic!("an announcement") };
    (1..=5).for_each(|from| holder.receive(ms(50), from, announced.clone()));
    holder.take();
    holder.receive(ms(70), 6, ask_all(announced));
    holder.tick(ms(100));
    assert_eq!(answer(&holder.take()), Some(10));
}

/// Member 6 has its only due ask dropped by a fifth ask (rule 6) after member 5 was served, and gains no place.
#[test]
fn an_ask_dropped_by_a_fifth_saves_no_place() {
    let settings = Settings { rate: NonZeroU64::new(53_400), ..Settings::default() };
    let mut first = Vec::new();
    for seed in 0..40 {
        let mut holder = Node::new(settings, LAYOUT, 5, N, Some(0), 32, [seed; 32]);
        let old = announce(&mut holder, ms(0), &list(Kind::Nullify, 1, &QUORUM));
        holder.receive(ms(0), 5, ask_all(&old));
        let new: Vec<Bytes> =
            (2..=5).map(|view| announce(&mut holder, ms(50), &list(Kind::Nullify, view, &QUORUM))).collect();
        [&new[0], &old, &new[1], &new[2]].iter().for_each(|bytes| holder.receive(ms(60), 6, ask_all(bytes)));
        if !matches!(tick(&mut holder, ms(100))[..], [Action::Send(5, _)]) {
            continue;
        }
        holder.receive(ms(101), 6, ask_all(&new[3]));
        assert_eq!(holder.take(), [Action::Send(6, refusal(&old))]);
        holder.receive(ms(102), 5, ask_all(&new[0]));
        // No ask is due from 101 to 150 ms, so rule 7 has ended the cycle.
        assert!(tick(&mut holder, ms(120)).is_empty());
        let Some(Action::Send(peer, _)) = tick(&mut holder, ms(150)).first().cloned() else {
            panic!("an answer")
        };
        first.push(peer);
    }
    assert!(first.contains(&5) && first.contains(&6), "first answered: {first:?}");
}

#[test]
fn newer_asks_do_not_push_out_the_oldest() {
    for (waiting, refused) in [(4, vec![1, 2]), (0, vec![0, 1, 2, 3, 4, 5])] {
        let mut holder = node_with(0, Settings { waiting, ..Settings::default() });
        let lists: Vec<Bytes> =
            (1..=6).map(|view| announce(&mut holder, ms(0), &list(Kind::Nullify, view, &QUORUM))).collect();
        lists.iter().for_each(|bytes| holder.receive(ms(10), 6, ask_all(bytes)));
        let refused: Vec<_> = refused.iter().map(|k| Action::Send(6, refusal(&lists[*k]))).collect();
        assert_eq!(holder.take(), refused);
    }
}

/// A node whose rounds never come, so that only turns ask.
fn patient(me: Peer) -> Node {
    node_with(me, Settings { grace: Duration::from_secs(3600), ..Settings::default() })
}

/// The validators that the tick asks, each with the view and kind for which it is asked.
fn turn(peer: &mut Node, at: u64, offers: &[(Peer, Bytes)]) -> Vec<(Peer, usize)> {
    let place = |(to, ask): (Peer, Bytes)| {
        (to, offers.iter().position(|(from, offer)| *from == to && digest(offer) == digest(&ask)).unwrap())
    };
    asks(&tick(peer, ms(at))).into_iter().map(place).collect()
}

#[test]
fn turns_ask_each_validator_once_for_its_highest_offer() {
    let mut peer = patient(6);
    let offers: Vec<_> = [(0, 3), (0, 5), (1, 4), (2, 6), (2, 2)]
        .map(|(from, view)| (from, announcement(from, &list(Kind::Notarize, view, &QUORUM))))
        .into();
    offers.iter().for_each(|(from, offer)| peer.receive(ms(0), *from, offer.clone()));
    // The first turn notes the goals. Among equals the highest slot goes first, and then each waits for the others.
    let asked: Vec<_> = (1..=7).map(|k| turn(&mut peer, 200 * k, &offers)).collect();
    assert_eq!(asked, [vec![], vec![(2, 3)], vec![(0, 1)], vec![(1, 2)], vec![(2, 4)], vec![(0, 0)], vec![]]);
    assert_eq!(peer.wake(), Some(ms(3_600_000)));
}

#[test]
fn a_turn_asks_only_while_its_goal_is_not_reached() {
    for (held, first, last) in [(3, 1, 1), (5, 0, 1), (6, 0, 1)] {
        let mut peer = patient(6);
        let offer = |kind, view| (kind as Peer, announcement(0, &list(kind, view, &QUORUM)));
        let offers = [offer(Kind::Finalize, 2), offer(Kind::Notarize, 5), offer(Kind::Notarize, 7)];
        offers[..2].iter().for_each(|(from, offer)| peer.receive(ms(0), *from, offer.clone()));
        assert!(tick(&mut peer, ms(200)).is_empty());
        announce(&mut peer, ms(300), &list(Kind::Notarize, held, &QUORUM));
        peer.receive(ms(350), offers[2].0, offers[2].1.clone());
        let asked = turn(&mut peer, 400, &offers);
        assert_eq!(asked.iter().filter(|(_, offer)| *offer > 0).count(), first, "{held}");
        assert_eq!(asked.iter().filter(|(_, offer)| *offer == 0).count(), last, "{held}");
    }
    // A finalization that is held ends a goal of the second half.
    let mut peer = ahead(patient(6));
    peer.receive(ms(0), 0, announcement(0, &list(Kind::Finalize, 2, &QUORUM)));
    tick(&mut peer, ms(200));
    announce(&mut peer, ms(300), &list(Kind::Finalize, 2, &QUORUM));
    peer.receive(ms(350), 0, announcement(0, &list(Kind::Finalize, 4, &QUORUM)));
    assert!(asks(&tick(&mut peer, ms(400))).is_empty());
    assert_eq!(asks(&tick(&mut peer, ms(600))).len(), 1);
}

#[test]
fn turns_end_when_only_slots_below_a_held_one_are_on_offer() {
    let mut peer = ahead(patient(6));
    peer.receive(ms(0), 0, announcement(0, &list(Kind::Notarize, 3, &QUORUM)));
    tick(&mut peer, ms(200));
    assert_eq!(peer.wake(), Some(ms(3_600_000)));
}

#[test]
fn a_liar_far_ahead_brings_no_ask_to_holders_whose_slots_are_reached() {
    let (mut peer, lie) = (patient(6), announcement(5, &list(Kind::Finalize, 99, &QUORUM)));
    for view in 1..9 {
        let (list, at) = (list(Kind::Finalize, view, &QUORUM), 200 * view);
        peer.receive(ms(at - 50), 5, lie.clone());
        peer.receive(ms(at - 50), 0, announcement(0, &list));
        let asked = asks(&tick(&mut peer, ms(at)));
        assert!(asked.iter().all(|(to, _)| *to == 5) && asked.len() == usize::from(view > 2));
        peer.receive(ms(at + 1), 5, refusal(&lie));
        announce(&mut peer, ms(at + 20), &list);
    }
}

#[test]
fn each_half_has_its_own_order_and_passes_over_an_ask_that_runs() {
    let mut peer = ahead(patient(6));
    let offers = [(0, Kind::Notarize, 30), (0, Kind::Finalize, 3), (1, Kind::Finalize, 3)];
    let offers = offers.map(|(from, kind, view)| (from, announcement(from, &list(kind, view, &QUORUM))));
    offers.iter().for_each(|(from, offer)| peer.receive(ms(0), *from, offer.clone()));
    tick(&mut peer, ms(200));
    assert_eq!(turn(&mut peer, 400, &offers), [(0, 0), (0, 1)]);
    peer.receive(ms(450), 0, offers[0].1.clone());
    assert_eq!(turn(&mut peer, 600, &offers), [(1, 2)]);
}

#[test]
fn a_turn_leaves_out_blocked_validators_and_slots_that_are_with_the_engine() {
    let (low, high) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Notarize, 5, &QUORUM));
    for (given, asked) in [(Kind::Notarize, vec![(1, 2)]), (Kind::Finalize, vec![])] {
        let (mut peer, given) = (patient(6), list(given, 5, &QUORUM));
        let offers = [(0, &low), (0, &high), (1, &low), (2, &given), (3, &low)];
        let offers = offers.map(|(from, list)| (from, announcement(from, list)));
        peer.receive(ms(0), 3, offers[4].1.clone());
        offers[..4].iter().for_each(|(from, offer)| peer.receive(ms(0), *from, offer.clone()));
        peer.block(ms(0), 3, true);
        tick(&mut peer, ms(200));
        peer.receive(ms(300), 4, given.clone());
        assert_eq!(turn(&mut peer, 400, &offers), asked);
    }
}

#[test]
fn an_ask_in_a_turn_leaves_reach_and_time_of_the_search() {
    let list = list(Kind::Notarize, 3, &QUORUM);
    let mut peer = node_with(6, Settings { grace: ms(450), share: None, ..Settings::default() });
    (0..6).for_each(|from| peer.receive(ms(0), from, announcement(from, &list)));
    let widths = [200, 400, 449, 450].map(|at| asks(&tick(&mut peer, ms(at))).len());
    assert_eq!(widths, [0, 1, 0, 1]);
}

#[test]
fn an_ask_in_a_turn_sets_a_round_if_none_is_set() {
    let (mut peer, list) = (free(6), list(Kind::Notarize, 3, &QUORUM));
    (0..4).for_each(|from| peer.receive(ms(0), from, announcement(from, &list)));
    for (at, blocked) in [(1, true), (30, false)] {
        tick(&mut peer, ms(at - 1));
        (0..4).for_each(|from| peer.block(ms(at), from, blocked));
    }
    assert_eq!([200, 400, 600].map(|at| asks(&tick(&mut peer, ms(at))).len()), [0, 1, 2]);
}

#[test]
fn an_announcement_shows_a_validator_that_the_engine_has_not_heard() {
    let (old, new) = (list(Kind::Notarize, 3, &QUORUM), list(Kind::Notarize, 4, &QUORUM));
    let told = announcement(1, &old);
    let mut holder = node(0);
    holder.receive(ms(0), 1, told.clone());
    assert!(holder.take().is_empty(), "nothing is kept");
    announce(&mut holder, ms(0), &old);
    announce(&mut holder, ms(0), &new);
    let mut shown = |at, from| {
        holder.receive(ms(at), from, told.clone());
        holder.vote(ms(at + 50), 2, &vote(Kind::Notarize, 9, 2));
        holder.take()
    };
    assert_eq!(shown(10, 1), [Action::Deliver(1, new.clone())]);
    assert!(shown(209, 1).is_empty() && shown(209, 2).is_empty() && shown(209, 7).is_empty());
    assert_eq!(shown(210, 1), [Action::Deliver(1, new.clone())]);
    assert!(shown(459, 2).is_empty());
    assert_eq!(shown(709, 2), [Action::Deliver(2, new)]);
}
