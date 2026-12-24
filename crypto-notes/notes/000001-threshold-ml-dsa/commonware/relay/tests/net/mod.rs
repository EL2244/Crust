//! A small network of real relay cores with a toy engine. A part is valid if its first 8 bytes are right.
#![allow(dead_code)]
use bytes::Bytes;
use chain_relay::{
    Lists, Settings,
    core::{Action, Peer, Relay},
    wire::{self, Kind, Message, Slot},
};
use commonware_cryptography::{Hasher, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

pub const PART: usize = 100;
pub const LAYOUT: Lists = Lists { before: 0, width: 2, after: 0, part: PART, offset: 0 };
pub type Node = Relay<Lists, Sha256>;
pub fn ms(v: u64) -> Duration {
    Duration::from_millis(v)
}

pub fn subject(kind: Kind, view: u64, payload: u8) -> Vec<u8> {
    let mut out = vec![kind as u8, 5];
    wire::write_varint(&mut out, view);
    if kind != Kind::Nullify {
        wire::write_varint(&mut out, view - 1);
        out.extend([payload; 32]);
    }
    out
}
pub fn part(subject: &[u8], signer: u32, variant: u8) -> Vec<u8> {
    let mut out = vec![variant; PART];
    out[..8].copy_from_slice(&Sha256::hash(&[subject, &signer.to_be_bytes()]).as_ref()[..8]);
    out
}
pub fn vote(subject: &[u8], signer: u32, variant: u8) -> Bytes {
    let mut out = subject.to_vec();
    wire::write_varint(&mut out, signer.into());
    out.extend(part(subject, signer, variant));
    out.into()
}
pub fn frame(n: usize, signers: &[u32]) -> Vec<u8> {
    let mut out = (n as u16).to_be_bytes().to_vec();
    let bits: Vec<bool> = (0..n as u32).map(|i| signers.contains(&i)).collect();
    wire::write_bits(&mut out, &bits);
    out
}
pub fn list(n: usize, subject: &[u8], signers: &[u32]) -> Bytes {
    let mut signers = signers.to_vec();
    signers.sort();
    let mut out = [subject, &frame(n, &signers)].concat();
    for s in signers {
        out.extend(part(subject, s, 0));
    }
    out.into()
}
pub fn false_announce(n: usize, subject: &[u8], signers: &[u32], salt: u32) -> Bytes {
    let digest = Bytes::copy_from_slice(Sha256::hash(&[subject, &salt.to_be_bytes()]).as_ref());
    Message::Announce { subject: subject.to_vec().into(), frame: frame(n, signers).into(), digest }.encode()
}
pub fn valid(n: usize, bytes: &[u8]) -> bool {
    let Some(s) = wire::read_subject(bytes, 32) else { return false };
    let body = &bytes[s.len..];
    let Some(bits) = wire::read_bits(&body[2..], n) else { return false };
    let signers: Vec<u32> = (0..n as u32).filter(|i| bits[*i as usize]).collect();
    let at = 2 + n.div_ceil(8);
    signers.len() == n - (n - 1) / 3
        && body.len() == at + signers.len() * PART
        && signers
            .iter()
            .enumerate()
            .all(|(j, i)| body[at + j * PART..at + j * PART + 8] == part(&bytes[..s.len], *i, 0)[..8])
}

pub enum Ev {
    Cert(Peer, Peer, Bytes),
    Vote(Peer, Peer, Bytes),
    Engine(Peer, Bytes),
    Block(Peer, Peer),
}

pub struct Net {
    pub n: usize,
    pub lat: u64,
    pub e: u64,
    pub now: u64,
    pub nodes: BTreeMap<Peer, Node>,
    pub queue: BTreeMap<(u64, u64), Ev>,
    pub seq: u64,
    /// When each honest node's engine first sent each slot.
    pub held: BTreeMap<Peer, BTreeMap<Slot, u64>>,
    /// Time, sender, receiver, first byte and length of each message that an honest relay sends to one peer.
    pub sent: Vec<(u64, Peer, Peer, u8, usize)>,
    pub blocked: BTreeSet<(Peer, Peer)>,
    /// Messages to cheaters, for the script.
    pub inbox: Vec<(Peer, Peer, Bytes)>,
    /// Before this time answers to asks are lost (the links are not yet timely).
    pub lossy_until: u64,
    /// Holders announce to validator 0 alone, so that every answer is free.
    pub free: bool,
}

impl Net {
    pub fn new(n: usize, honest: &[Peer], settings: Settings, seed: u8) -> Self {
        let nodes = honest
            .iter()
            .map(|i| {
                let mut s = [seed; 32];
                s[0] = *i as u8;
                (*i, Relay::new(settings, LAYOUT, 5, n, Some(*i), 32, s))
            })
            .collect();
        Self {
            n,
            lat: 50,
            e: 5,
            now: 0,
            nodes,
            queue: BTreeMap::new(),
            seq: 0,
            held: BTreeMap::new(),
            sent: Vec::new(),
            blocked: BTreeSet::new(),
            inbox: Vec::new(),
            lossy_until: 0,
            free: false,
        }
    }
    pub fn at(&mut self, time: u64, ev: Ev) {
        self.seq += 1;
        self.queue.insert((time, self.seq), ev);
    }
    pub fn holds(&self, who: Peer, slot: Slot) -> Option<u64> {
        self.held.get(&who)?.iter().filter(|(s, _)| s.covers(&slot)).map(|(_, t)| *t).min()
    }
    pub fn step(&mut self) {
        let now = self.now;
        while let Some(entry) = self.queue.first_entry() {
            if entry.key().0 > now {
                break;
            }
            match entry.remove() {
                Ev::Cert(to, from, bytes) => match self.nodes.get_mut(&to) {
                    Some(node) => node.receive(ms(now), from, bytes),
                    None => self.inbox.push((to, from, bytes)),
                },
                Ev::Vote(to, from, bytes) => {
                    if let Some(node) = self.nodes.get_mut(&to) {
                        node.vote(ms(now), from, &bytes)
                    }
                }
                Ev::Engine(who, list) => {
                    let slot = wire::read_subject(&list, 32).unwrap().slot;
                    self.held.entry(who).or_default().entry(slot).or_insert(now);
                    assert!(self.nodes.get_mut(&who).unwrap().broadcast(ms(now), list));
                }
                Ev::Block(who, peer) => {
                    self.blocked.insert((who, peer));
                    self.nodes.get_mut(&who).unwrap().block(ms(now), peer, true)
                }
            }
        }
        let ids: Vec<Peer> = self.nodes.keys().copied().collect();
        for id in ids {
            let node = self.nodes.get_mut(&id).unwrap();
            if node.wake().is_some_and(|w| w <= ms(now)) {
                node.tick(ms(now));
            }
            for action in node.take() {
                match action {
                    Action::Broadcast(bytes) => {
                        for to in 0..self.n as Peer {
                            if to != id && (!self.free || to == 0 || id == 0) {
                                self.at(now + self.lat, Ev::Cert(to, id, bytes.clone()));
                            }
                        }
                    }
                    Action::Send(to, bytes) => {
                        self.sent.push((now, id, to, bytes[0], bytes.len()));
                        if bytes[0] != 0x81 && now < self.lossy_until {
                            continue;
                        }
                        self.at(now + self.lat, Ev::Cert(to, id, bytes));
                    }
                    Action::Deliver(from, bytes) => {
                        let slot = wire::read_subject(&bytes, 32).unwrap().slot;
                        let known = self.held.get(&id).is_some_and(|h| h.contains_key(&slot));
                        if known {
                            continue;
                        }
                        if valid(self.n, &bytes) {
                            // The first valid one is kept and sent once.
                            self.held.entry(id).or_default().insert(slot, now + self.e);
                            self.at(now + self.e, Ev::Engine(id, bytes));
                        } else {
                            self.at(now + self.e, Ev::Block(id, from));
                        }
                    }
                    Action::Replay(..) => {}
                }
            }
        }
        self.now += 1;
    }
}
