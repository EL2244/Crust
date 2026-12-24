//! A search at 100 validators beside cheaters that announce a new digest after each ask.
use bytes::Bytes;
use chain_relay::{
    Lists, Settings,
    core::{Action, Peer, Relay},
    wire::{self, Message},
};
use commonware_cryptography::Sha256;
use std::time::Duration;

const N: usize = 100;
type Node = Relay<Lists, Sha256>;
fn ms(x: u64) -> Duration {
    Duration::from_millis(x)
}
fn node(me: Peer, seed: u8) -> Node {
    Relay::new(Settings::default(), Lists::ML_DSA_65, 5, N, Some(me), 32, [seed; 32])
}
fn subject(view: u64, block: u8) -> Vec<u8> {
    let mut out = vec![0u8, 5];
    wire::write_varint(&mut out, view);
    wire::write_varint(&mut out, view - 1);
    out.extend([block; 32]);
    out
}
fn part(signer: u32, block: u8) -> Vec<u8> {
    let mut p = vec![signer as u8; 3309];
    p[0] = block;
    p
}
fn vote(view: u64, block: u8, signer: u32) -> Vec<u8> {
    [subject(view, block), vec![signer as u8], part(signer, block)].concat()
}
fn frame(signers: &[u32]) -> Vec<u8> {
    let mut out = vec![0u8, N as u8];
    let mut bits = vec![0u8; N.div_ceil(8)];
    for s in signers {
        bits[*s as usize / 8] |= 1 << (*s % 8);
    }
    out.extend(bits);
    out
}
fn list(view: u64, block: u8, signers: &[u32]) -> Bytes {
    let parts: Vec<u8> = signers.iter().flat_map(|s| part(*s, block)).collect();
    [subject(view, block), frame(signers), parts].concat().into()
}

fn lie(view: u64, block: u8, bits: &[u32], tag: u8) -> Bytes {
    let mut bits = bits.to_vec();
    bits.sort();
    bits.dedup();
    Message::Announce {
        subject: subject(view, block).into(),
        frame: frame(&bits).into(),
        digest: vec![tag; 32].into(),
    }
    .encode()
}
/// Of the cheaters 0..33, 0..31 show their votes on the true block. Honest 33..68 voted. The victim holds 66 votes. The holder's list
/// has all 33 cheaters and honest 33..67, so the victim lacks 2. Each cheater names the 66 held votes and one more.
/// Runs until the victim's engine has the list. Gives the ms of the first ask to the holder, the asks before, and the time at the end.
fn attack(
    victim: &mut Node,
    start: u64,
    view: u64,
    mut each_ms: impl FnMut(&mut Node, u64),
) -> (u64, Vec<Peer>, u64) {
    let signers: Vec<u32> = (0..67).collect();
    let truth = list(view, 1, &signers);
    let mut holder = node(33, 1);
    assert!(holder.broadcast(ms(start), truth.clone()));
    let [Action::Broadcast(true_one)] = &holder.take()[..] else { panic!() };
    for s in (0..31).chain(33..68) {
        victim.vote(ms(start), s, &vote(view, 1, s));
    }
    victim.receive(ms(start), 33, true_one.clone());
    let named: Vec<u32> = (0..31).chain(33..69).collect();
    assert_eq!(named.len(), 67);
    for c in 0..31u32 {
        victim.receive(ms(start), c, lie(view, 1, &named, c as u8));
    }
    let (mut before, mut first) = (Vec::new(), u64::MAX);
    for now in start..start + 20_000 {
        each_ms(victim, now);
        victim.tick(ms(now));
        for action in victim.take() {
            match action {
                Action::Send(33, ask) if ask[0] == 0x81 => {
                    first = first.min(now - start);
                    let mut fresh = node(33, 1);
                    assert!(fresh.broadcast(ms(0), truth.clone()));
                    fresh.take();
                    fresh.receive(ms(200), 99, ask);
                    fresh.tick(ms(200));
                    let [Action::Send(99, fill)] = &fresh.take()[..] else { panic!() };
                    victim.receive(ms(now), 33, fill.clone());
                    let got = victim.take();
                    assert!(got.iter().any(|a| *a == Action::Deliver(33, truth.clone())), "{}", got.len());
                    assert!(victim.broadcast(ms(now), truth.clone()));
                    victim.take();
                    return (first, before, now);
                }
                Action::Send(to, ask) if ask[0] == 0x81 && to < 31 => before.push(to),
                _ => {}
            }
        }
    }
    (first, before, start + 20_000)
}

#[test]
fn cheaters_that_change_their_digest_are_not_asked_anew() {
    let mut victim = node(99, 0);
    let named: Vec<u32> = (0..31).chain(33..69).collect();
    let (first, mut before, _) = attack(&mut victim, 0, 3, |node, now| {
        if now % 200 == 100 {
            for c in 0..31u32 {
                node.receive(ms(now), c, lie(3, 1, &named, (u64::from(c) + now / 200) as u8));
            }
        }
    });
    assert!(first < 2_000, "the holder was first asked after {first} ms");
    let asks = before.len();
    before.sort();
    before.dedup();
    assert!(asks > 0 && asks == before.len(), "{asks} asks went to {} cheaters", before.len());
}
