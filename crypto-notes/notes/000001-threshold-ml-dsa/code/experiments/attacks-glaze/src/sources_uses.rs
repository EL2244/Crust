//! Two uses of one nonce, after two starts of the engine on one value.
use crate::algebra::from_responses;
use crate::plain::{World, answer, each, load, start, unpack};
use glaze::session::{Abort, Coins, Signer};
use mldsa::Poly;
use mldsa::ring::{centre, reduce_signed, sub};
use std::collections::HashSet;

/// The one message that the applications of honest parties have approved.
pub const APPROVED: &[u8] = b"approved";

/// What stands between two pools on one request.
#[derive(Clone, Copy, PartialEq)]
pub enum Between {
    /// Nothing.
    Nothing,
    /// The first step of a pool on another request.
    Pool,
    /// A new signer on the stored key.
    Signer,
}

/// What the cheaters hold after the play.
#[derive(Default)]
pub struct Gain {
    pools: usize,
    ids: HashSet<[u8; 32]>,
    refusal: Option<Abort>,
    /// The responses of the honest party less their masks, with block, attempt and challenge.
    seen: Vec<(usize, usize, [Poly; 5], Poly)>,
    share: Option<[Poly; 5]>,
}

/// The pool id and the coins of each place from a session of the engine. It takes the number of the draw that the
/// cheaters use there, and whether the request is the one between.
pub type Made<'a> = dyn FnMut(u64, bool) -> ([u8; 32], Vec<Coins>) + 'a;

/// All parties but hit are corrupt. They ask for two pools of so many blocks and repeat their bytes in the second, but
/// one of them draws anew at Commit, which changes the challenges. If no two responses give a short quotient, they
/// try once more on other bytes at the engine. later turns the ordinal of a pool or block into the number of the
/// draw that the source of hit gives to Pool1 and Pool5, or to Commit and Score.
pub fn two_uses(
    w: &World,
    hit: usize,
    blocks: usize,
    between: Between,
    later: fn(u64) -> u64,
    made: &mut Made,
) -> Gain {
    let new = |i: usize| Signer::new(w.group.clone(), load(&w.group, &w.stores[i]));
    let (mut s, mut gain): (Vec<Signer>, _) = ((0..w.set.len()).map(new).collect(), Gain::default());
    for run in 0..4 {
        if run % 2 == 1 && between == Between::Pool {
            let (id, mut coins) = made(run / 2, true);
            s[hit].take_coins(coins.swap_remove(hit));
            s[hit]
                .pool_start(&start(&id, &w.set, 1), &w.bytes("pool", hit, later(16 * run)))
                .expect("a pool between");
        }
        let (id, coins) = made(run / 2, false);
        for (i, own) in coins.into_iter().enumerate() {
            if i != hit || between == Between::Signer {
                s[i] = new(i);
            }
            s[i].take_coins(own);
        }
        gain.pools += 1;
        gain.ids.insert(id);
        let draw = |i: usize| if i == hit { later(16 * run + 1) } else { 0 };
        if let Err(refusal) = w.pool(&mut s, &id, blocks, draw) {
            gain.refusal = Some(refusal);
            return gain;
        }
        for b in 0..blocks {
            let draw = |i: usize| if i == hit { later(16 * run + 2 + b as u64) } else { 0 };
            let commit = |i: usize| if i == (hit + 1) % w.set.len() { run } else { draw(i) };
            let block = w.scored(&mut s, &id, b, APPROVED, commit, draw).expect("scores");
            let mut order =
                gain.seen.iter().rev().filter(|x| x.0 == b).map(|x| x.1).chain(0..w.group.per_block());
            let Some((k, (pick, request))) = order.find_map(|k| Some((k, w.call(&block, k)?))) else {
                continue;
            };
            let proofs = each(&mut s, |_, x| x.prove(&request)).expect("proofs");
            let sent = unpack(&s[hit].answer(&answer(&request[..34], &proofs, hit)).expect("a response"));
            let masks = w.masks(hit, &proofs[hit][..64], b * w.group.per_block() + k);
            let z =
                std::array::from_fn(|j| std::array::from_fn(|i| sub(sent[256 * j + i], masks[256 * j + i])));
            let c = pick.c.map(reduce_signed);
            gain.share = gain.seen.iter().find_map(|x| from_responses(&z, &c, &x.2, &x.3));
            gain.seen.push((b, k, z, c));
            if gain.share.is_some() {
                return gain;
            }
        }
    }
    gain
}

impl Gain {
    /// The verdict of the judge, which reads the store of hit.
    pub fn verdict(&self, w: &World, hit: usize) -> String {
        let end = match (&self.share, self.refusal) {
            (Some(x), _) => judged(w, hit, &x.map(|p| p.map(|v| centre(v) as i64))),
            (None, Some(refusal)) => format!("refused with {refusal:?}"),
            (None, None) => "no pair gives a share".into(),
        };
        format!("pools {}, ids {}, releases {}, {end}", self.pools, self.ids.len(), self.seen.len())
    }
}

/// Whether x is the first part of the share of hit, and whether it forges beside the shares of the others.
pub fn judged(w: &World, hit: usize, x: &[[i64; 256]]) -> String {
    let mut key = w.first_parts((0..w.set.len()).filter(|&i| i != hit));
    key.as_flattened_mut().iter_mut().zip(x.as_flattened()).for_each(|(s, x)| *s += x);
    let (right, forged) = (x == &w.stores[hit].share[..5], crate::forges(&w.group.public().pk, &key));
    format!("share {}, forgery {}", yes(right), yes(forged))
}

/// A truth value in a printed line.
pub fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
