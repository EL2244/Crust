//! What a party receives when it has fixed both of its seeds. Only the stream of the other two is
//! left to hide anything, so a pad that does not come from it is the same in every run.

use std::sync::{Arc, Mutex};
use tf_core::{BitMatrix, Gf128};
use tf_mpc::{Abb, Field, Input, Product, Result, Security, Shared};
use tf_net::{Link, memory};
use tf_rep3::Rep3;

/// The pairs that each block of the check leaves in its last opening.
const PAIRS: usize = 16;

type Messages = Vec<Vec<u8>>;

/// Logs what is sent after the setup. Both ends of a link end the setup with the seed `[seed; 32]`,
/// as if one had chosen its part after seeing the other's.
struct Tap {
    link: Box<dyn Link>,
    seed: u8,
    own_part: Option<Vec<u8>>,
    sent: Arc<Mutex<Option<Messages>>>,
}

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        match &mut *self.sent.lock().unwrap() {
            Some(sent) => sent.push(message.to_vec()),
            none => (*none, self.own_part) = (Some(Vec::new()), Some(message.to_vec())),
        }
        self.link.send(depth, message)
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        let depth = self.link.recv(message)?;
        if let Some(part) = self.own_part.take() {
            message.iter_mut().zip(part).for_each(|(theirs, own)| *theirs = own ^ self.seed);
        }
        Ok(depth)
    }
}

/// Inputs, one layer of each kind, a check and an empty opening. The operands have all-zero shares,
/// so that the first message of each layer and the vectors of the check are bare pads.
fn program(abb: &mut Rep3, tiles: usize) -> Result<()> {
    let (me, value) = (abb.net().me(), BitMatrix::zero(1, 256));
    abb.input(&[0, 1, 2].map(|owner| Input {
        owner,
        shape: (1, 256),
        value: (owner == me).then_some(&value),
    }))?;
    let zero = |rows| Shared::zero(2, rows, tiles * 64 * 512);
    let product = Product { field: Field::Gf2, scalar: &zero(1), vector: &zero(2) };
    abb.mul(&[product])?;
    abb.mul_masked(product, &zero(2))?;
    abb.gf256_inverse(&zero(8))?;
    abb.chi(&zero(5))?;
    abb.gf128_mul(&Shared::zero(2, 600, 128), &Shared::zero(2, 600, 128))?;
    abb.open(&[]).map(drop)
}

/// What `watcher` sends to its predecessor, and what it hears from its predecessor and its successor.
fn view(watcher: usize, tiles: usize) -> [Messages; 3] {
    let logs: [[Arc<Mutex<_>>; 3]; 3] = Default::default();
    std::thread::scope(|scope| {
        for (from, links) in memory::mesh(3).into_iter().enumerate() {
            let tap = |(to, link): (usize, Option<_>)| {
                if from != watcher && to != watcher {
                    return link;
                }
                let (seed, sent) = ((from + to) as u8, Arc::clone(&logs[from][to]));
                Some(Box::new(Tap { link: link?, seed, own_part: None, sent }) as Box<dyn Link>)
            };
            let net = memory::named(links.into_iter().enumerate().map(tap).collect());
            scope
                .spawn(move || program(&mut Rep3::new(net, Security::Malicious128).unwrap(), tiles).unwrap());
        }
    });
    let (prev, next) = ((watcher + 2) % 3, (watcher + 1) % 3);
    [(watcher, prev), (prev, watcher), (next, watcher)]
        .map(|(from, to)| logs[from][to].lock().unwrap().take().unwrap())
}

/// A share of `u` in the last opening of the check, block by block.
fn blocks_of_u(messages: &Messages) -> Vec<Vec<Gf128>> {
    // It holds u, v and the sum; the empty opening occupies the last message.
    let (elements, rest) = messages[messages.len() - 2].as_chunks::<16>();
    assert!(rest.is_empty() && elements.len() > 1 && elements.len() % (2 * PAIRS) == 1);
    let u = elements[..elements.len() / 2].iter().map(|&element| Gf128::from_bytes(element));
    u.collect::<Vec<_>>().chunks(PAIRS).map(Vec::from).collect()
}

/// One tile of each kind is checked in one step, and nine in two.
#[test]
fn every_pad_comes_from_the_stream_that_its_receiver_lacks() {
    for (watcher, tiles) in (0..3).flat_map(|watcher| [(watcher, 1), (watcher, 9)]) {
        let [[sent, heard @ ..], [sent_again, heard_again @ ..]] = [(); 2].map(|()| view(watcher, tiles));
        // The watcher's own input and products show that its streams have not changed.
        assert!(sent[..3] == sent_again[..3]);
        for (first, second) in heard.iter().zip(&heard_again) {
            for (index, (first, second)) in first.iter().zip(second).enumerate() {
                let repeat = first.chunks(16).zip(second.chunks(16)).position(|(a, b)| a == b);
                assert_eq!(repeat, None, "party {watcher} knows a part of message {index}");
            }
            // Each block of u is scaled by coins, which change even if its random part does not.
            for (first, second) in blocks_of_u(first).iter().zip(blocks_of_u(second)) {
                let proportional = |i: usize| first[i] * second[i - 1] == first[i - 1] * second[i];
                assert!(!(1..PAIRS).any(proportional), "party {watcher} knows a random part of u");
            }
        }
    }
}
