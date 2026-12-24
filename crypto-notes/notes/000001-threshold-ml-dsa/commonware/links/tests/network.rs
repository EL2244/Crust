//! The handshake under Commonware's record layer and both of its p2p networks.
use chain_links::{
    Error,
    handshake::{Refusal, composite},
    identity::{NamedKey, PrivateKey},
    links,
};
use commonware_codec::{Encode, varint::UInt};
use commonware_cryptography::{ChaCha20Poly1305, Signer};
use commonware_macros::select;
use commonware_p2p::{
    Address, AddressableManager as _, Manager as _, Receiver, Recipients, Sender,
    authenticated::{discovery, lookup},
};
use commonware_runtime::{
    Clock, Metrics, Network, Quota, Resolver, Runner as _, Sink as _, Spawner, Supervisor as _,
    deterministic, mocks, tokio,
};
use commonware_stream::{
    Receiver as _, SakeCups, Sender as _, Upgrader,
    cups::{self, Cups},
    sake::{self, Sake},
    utils::codec::Error as FrameError,
};
use commonware_utils::{
    NZU32, NZUsize,
    channel::mpsc,
    ordered::{Map, Set},
};
use rand_core::CryptoRng;
use std::{
    collections::BTreeSet,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    time::Duration,
};

const SPACE: &[u8] = b"chain-a";
const MAX: u32 = 1 << 16;

fn classical<S: Signer>(signer: S) -> SakeCups<S, ChaCha20Poly1305> {
    let window = Duration::from_secs(5);
    let sake =
        Sake { signer, synchrony_bound: window, max_handshake_age: window, version: sake::Version::V1 };
    Cups::new(sake, cups::Version::V1)
}

/// Whether dial and listen succeed. Where both do, a message goes each way.
fn connect<D, L>(dialer: D, listener: L, admit: bool) -> (bool, bool)
where
    D: Upgrader<PublicKey = L::PublicKey>,
    L: Upgrader<PublicKey: Clone + PartialEq + Send + 'static>,
{
    deterministic::Runner::timed(Duration::from_secs(30)).start(|context| async move {
        let (sink_d, stream_l) = mocks::Channel::init();
        let (sink_l, stream_d) = mocks::Channel::init();
        let (name_d, name_l) = (dialer.public_key(), listener.public_key());
        let listen = context.child("listener").spawn(move |context| async move {
            let bouncer = |_| async move { admit };
            listener.listen(context, SPACE, MAX, bouncer, stream_l, sink_l).await.ok()
        });
        let dialed = dialer.dial(context.child("dialer"), SPACE, MAX, name_l, stream_d, sink_d).await.ok();
        let dial_passed = dialed.is_some();
        let listened = listen.await.unwrap();
        let listen_passed = listened.is_some();
        if let (Some((mut to_l, mut from_l)), Some((peer, mut to_d, mut from_d))) = (dialed, listened) {
            assert!(peer == name_d);
            to_l.send(&b"ping"[..]).await.unwrap();
            assert_eq!(from_d.recv().await.unwrap().coalesce(), &b"ping"[..]);
            to_d.send(&b"pong"[..]).await.unwrap();
            assert_eq!(from_l.recv().await.unwrap().coalesce(), &b"pong"[..]);
        }
        (dial_passed, listen_passed)
    })
}

#[test]
fn two_peers_exchange_records() {
    let (d, l) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
    assert_eq!(connect(links::<NamedKey>(d), links(l), true), (true, true));
    let (d, l) = (PrivateKey::from_seed(1), PrivateKey::from_seed(2));
    assert_eq!(connect(links::<PrivateKey>(d), links(l), true), (true, true));
}

#[test]
fn the_bouncer_can_refuse() {
    let (d, l) = (NamedKey::from_seed(1), NamedKey::from_seed(2));
    assert_eq!(connect(links::<NamedKey>(d), links(l), false), (false, false));
}

/// Nothing is negotiated, so a peer on the classical handshake has no common ground with these links.
#[test]
fn there_is_no_fallback_to_the_classical_handshake() {
    let (d, l) = (NamedKey::<_>::from_seed(1), NamedKey::from_seed(2));
    assert_eq!(connect(classical::<NamedKey>(d.clone()), classical(l.clone()), true), (true, true));
    assert_eq!(connect(classical(d.clone()), links(l.clone()), true), (false, false));
    assert_eq!(connect(links(d), classical(l), true), (false, false));
}

/// What a listener makes of these raw bytes, after which the connection closes.
fn listen_to(bytes: Vec<u8>) -> Error {
    deterministic::Runner::timed(Duration::from_secs(30)).start(|context| async move {
        let (mut sink_d, stream_l) = mocks::Channel::init();
        let (sink_l, _stream_d) = mocks::Channel::init();
        sink_d.send(bytes).await.unwrap();
        drop(sink_d);
        let listener = links(NamedKey::<_>::from_seed(2) as NamedKey);
        listener.listen(context, SPACE, MAX, |_| async { true }, stream_l, sink_l).await.err().unwrap()
    })
}

#[test]
fn malformed_frames_are_refused() {
    let frame = |bytes: &[u8]| [&UInt(bytes.len() as u32).encode()[..], bytes].concat();
    let hello = frame(&[1; 48]);
    let with_point = |byte| frame(&[&[byte; 1568], &composite::generate(&[1; 32]).1[1568..]].concat());
    let syn = with_point(1);
    assert!(matches!(listen_to(frame(&[1; 47])), Error::Name));
    assert!(matches!(listen_to(frame(&[1; 49])), Error::Frame(FrameError::RecvTooLarge(49))));
    assert!(matches!(listen_to(hello[..20].to_vec()), Error::Frame(FrameError::RecvFailed(_))));
    let after_hello = |rest: &[u8]| listen_to([&hello, rest].concat());
    assert!(matches!(after_hello(&frame(&[0; 1700])), Error::Refused(Refusal::Length)));
    assert!(matches!(after_hello(&frame(&[0; 1702])), Error::Frame(FrameError::RecvTooLarge(1702))));
    assert!(matches!(after_hello(&with_point(0xff)), Error::Refused(Refusal::EncapsulationKey)));
    assert!(matches!(after_hello(&with_point(0)), Error::Refused(Refusal::EncapsulationKey)));
    assert!(matches!(after_hello(&frame(&[1; 1701])), Error::Refused(Refusal::EncapsulationKey)));
    // A well-formed Syn is answered, and the run then waits for the Ack.
    assert!(matches!(after_hello(&syn), Error::Frame(FrameError::RecvFailed(_))));
    let after_syn = |rest: &[u8]| after_hello(&[&syn, rest].concat());
    assert!(matches!(after_syn(&frame(&[0; 5292])), Error::Refused(Refusal::Length)));
    assert!(matches!(after_syn(&frame(&[0; 5293])), Error::Refused(Refusal::Signature)));
    assert!(matches!(after_syn(&frame(&[0; 5294])), Error::Frame(FrameError::RecvTooLarge(5294))));
}

#[derive(Clone, Copy)]
enum Kind {
    /// Peers know one bootstrapper and learn the others from signed records.
    Discovery,
    /// Peers know all addresses.
    Lookup,
}

/// What sets the last peer apart from the others.
#[derive(Clone, Copy, PartialEq)]
enum Last {
    Member,
    OtherNamespace,
    /// It holds another key than the one that the peer set lists.
    OtherKey,
}

const TOPIC: u64 = 7;
const PAUSE: Duration = Duration::from_millis(350);
const FIRST_SEED: u64 = 500;
const STRANGER_SEED: u64 = 9_000;

/// The peer that received a message, the authenticated sender, and the message.
type Heard<P> = (usize, P, Vec<u8>);

/// The one message that the holder of `key` sends.
fn greeting(key: &impl Encode) -> Vec<u8> {
    [&b"greetings from "[..], &key.encode()[..]].concat()
}

/// Sends `words` to all linked peers again and again, and logs what arrives.
fn chat<R: Receiver>(
    context: impl Clock + Spawner,
    slot: usize,
    words: Vec<u8>,
    (mut mouth, mut ear): (impl Sender, R),
    log: mpsc::Sender<Heard<R::PublicKey>>,
) {
    context.spawn(move |context| async move {
        let mut due = context.current();
        loop {
            select! {
                _ = context.sleep_until(due) => {
                    let _ = mouth.send(Recipients::All, words.clone(), false);
                    due = context.current() + PAUSE;
                },
                heard = ear.recv() => {
                    let Ok((from, body)) = heard else { return };
                    if log.send((slot, from, body.as_ref().to_vec())).await.is_err() {
                        return;
                    }
                },
            }
        }
    });
}

/// Starts `n` peers and returns the pairs (receiver, sender) between which a message arrived, once
/// all ordered pairs are there or `limit` has passed.
async fn run<S: Signer>(
    context: impl Clock + CryptoRng + Metrics + Network + Resolver + Spawner,
    kind: Kind,
    last: Last,
    n: usize,
    port: u16,
    limit: Duration,
) -> BTreeSet<(usize, usize)> {
    let end = context.current() + limit;
    let differs = |slot: usize, how: Last| slot + 1 == n && last == how;
    let socket = |slot: usize| SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port + slot as u16);
    let member = |slot: usize| S::from_seed(FIRST_SEED + slot as u64);
    let signer =
        |slot: usize| if differs(slot, Last::OtherKey) { S::from_seed(STRANGER_SEED) } else { member(slot) };
    let listed: Vec<_> = (0..n).map(|slot| member(slot).public_key()).collect();
    let held: Vec<_> = (0..n).map(|slot| signer(slot).public_key()).collect();
    let (size, mailbox, rate) = (NZUsize!(n), NZUsize!(256), Quota::per_second(NZU32!(24)));

    let (log, mut inbox) = mpsc::channel(64);
    for slot in 0..n {
        let space: &[u8] = if differs(slot, Last::OtherNamespace) { b"chain-z" } else { SPACE };
        // Every peer takes itself for a member, so a stranger dials as the others do.
        let mut view = listed.clone();
        view[slot] = held[slot].clone();
        let upgrader = links(signer(slot));
        let wire = context.child("wire").with_attribute("slot", slot);
        let talk = context.child("talk").with_attribute("slot", slot);
        let (here, words) = (socket(slot), greeting(&held[slot]));
        match kind {
            Kind::Discovery => {
                let entry = if slot == 0 { vec![] } else { vec![(view[0].clone(), socket(0).into())] };
                let config = discovery::Config::local(upgrader, space, here, here, entry, size, MAX, mailbox);
                let (mut network, mut oracle) = discovery::Network::new(wire, config);
                let _ = oracle.track(1, Set::try_from(view).unwrap());
                let ends = network.register(TOPIC, rate);
                network.start();
                chat(talk, slot, words, ends, log.clone());
            }
            Kind::Lookup => {
                let book: Vec<_> = view.into_iter().zip((0..n).map(socket).map(Address::from)).collect();
                let config = lookup::Config::local(upgrader, space, here, size, MAX, mailbox);
                let (mut network, mut oracle) = lookup::Network::new(wire, config);
                let _ = oracle.track(1, Map::try_from(book).unwrap());
                let ends = network.register(TOPIC, rate);
                network.start();
                chat(talk, slot, words, ends, log.clone());
            }
        }
    }

    let mut pairs = BTreeSet::new();
    while pairs.len() < n * (n - 1) {
        select! {
            _ = context.sleep_until(end) => {
                break;
            },
            heard = inbox.recv() => {
                let (receiver, from, body) = heard.expect("this function keeps the log open");
                let sender = held.iter().position(|key| *key == from).expect("a key that no peer holds");
                assert!(body == greeting(&from), "peer {receiver} got a false message from peer {sender}");
                pairs.insert((receiver, sender));
            },
        }
    }
    pairs
}

fn simulated<S: Signer>(kind: Kind, last: Last) -> BTreeSet<(usize, usize)> {
    let limit = Duration::from_secs(60);
    deterministic::Runner::default().start(|context| run::<S>(context, kind, last, 5, 3000, limit))
}

#[test]
fn all_peers_link_in_both_networks() {
    for kind in [Kind::Discovery, Kind::Lookup] {
        assert_eq!(simulated::<NamedKey>(kind, Last::Member).len(), 20);
        assert_eq!(simulated::<PrivateKey>(kind, Last::Member).len(), 20);
    }
}

#[test]
fn a_peer_of_another_namespace_or_key_stays_out() {
    for kind in [Kind::Discovery, Kind::Lookup] {
        for last in [Last::OtherNamespace, Last::OtherKey] {
            let pairs = simulated::<NamedKey>(kind, last);
            assert_eq!(pairs.len(), 12);
            assert!(pairs.iter().all(|&(receiver, sender)| receiver < 4 && sender < 4));
        }
    }
}

#[test]
fn all_peers_link_over_tcp() {
    for (kind, port) in [(Kind::Discovery, 24310), (Kind::Lookup, 24320)] {
        let limit = Duration::from_secs(90);
        let config = tokio::Config::new();
        let folder = config.storage_directory().clone();
        let pairs = tokio::Runner::new(config)
            .start(|context| run::<NamedKey>(context, kind, Last::Member, 4, port, limit));
        std::fs::remove_dir_all(folder).unwrap();
        assert_eq!(pairs.len(), 12);
    }
}
