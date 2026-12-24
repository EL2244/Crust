//! Cheaters that use all their means at once.

#![allow(dead_code)]

use crate::testnet::Testnet;
use bytes::Bytes;
use chain_prepared::{
    board::{Board, Entry, Parties, Session},
    mocks::{Act, Cheat},
    service::{record, setup},
    streams::{BUNDLE, Name, SHARD, fragment},
};
use commonware_cryptography::Digestible;
use std::sync::Arc;
use varve::Setup;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Serves {
    Nothing,
    Spoiled,
    AnotherPiece,
}

/// In each step all cheaters deny heads and parts to one run of f honest members, and bundles to the run that
/// starts one later. Receipts name no honest data, blocks hold no honest entry, and no true fragment leaves.
pub struct Worst {
    pub setup: Setup,
    pub me: u16,
    pub serves: Serves,
}

impl Worst {
    fn honest(&self) -> Parties {
        (1 << self.setup.t) - 1
    }
}

impl Cheat for Worst {
    fn hides(&self, kind: u8, step: u8) -> Parties {
        let (t, turn) = (self.setup.t, usize::from(step) + usize::from(kind == BUNDLE));
        (0..self.setup.f).fold(0, |set, k| set | 1 << ((turn + k) % t))
    }

    fn claims(&self, session: &Session, entry: &mut Entry) -> Act {
        let those = |shown: bool| {
            let senders = (1..=self.setup.n as u16).filter_map(|j| Some((j, session.post(j)?)));
            let senders = senders.filter(|(_, at)| !shown || at.show.is_some());
            senders.fold(0, |set, (j, _)| set | 1 << (j - 1)) & !self.honest()
        };
        match entry {
            Entry::Heads { heads, parts, .. } => {
                (*heads, *parts) = (those(false), those(false) & session.bound())
            }
            Entry::Bundles { bundles, .. } => *bundles = those(true),
            _ => return Act::Keeps,
        }
        Act::Changes
    }

    fn includes(&self, entry: &Entry) -> bool {
        entry.place().is_some_and(|(.., j)| usize::from(j) > self.setup.t)
    }

    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        match self.serves {
            _ if name.0 & SHARD == 0 => Some(bytes),
            Serves::Nothing => None,
            Serves::Spoiled => Some([&bytes[..bytes.len() - 1], &[!bytes[bytes.len() - 1]]].concat().into()),
            Serves::AnotherPiece => Some(fragment(self.setup.n, self.me, b"another piece")),
        }
    }
}

pub fn first_setup<const H: usize>(net: &Testnet<H>) -> Setup {
    setup(net.shape.plan, &net.genesis.digest().0, 1, net.genesis.extras()).unwrap()
}

/// For each round of the first session, the senders whose posts counted.
pub async fn counted<const H: usize>(net: &Testnet<H>) -> Vec<Parties> {
    let (shape, mut board, mut rounds) = (net.shape, Board::default(), Vec::new());
    for height in shape.length - shape.quiet - 1..shape.length - 1 {
        let record = record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap();
        let opens = board.session.is_none().then(|| Arc::new(first_setup(net)));
        board = board.step(shape.window, height, false, opens, &record).unwrap();
        if let Some(closed) = &board.session.as_ref().unwrap().closed {
            rounds.push(
                (0..).zip(closed.iter()).filter(|(_, at)| at.is_some()).fold(0, |set, (j, _)| set | 1 << j),
            );
        }
    }
    rounds
}
