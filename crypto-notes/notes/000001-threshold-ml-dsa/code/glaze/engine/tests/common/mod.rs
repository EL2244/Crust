//! The run of a pool on the engine through the coordinator, and of a whole signature on its coins, shared by the
//! tests, the demo and the benchmark.
use glaze::dealer;
use glaze::params::{P, UNITS_PER_LN2};
use glaze::session::{Coin, Coins, Group, Key, Signer};
use glaze::tables::COMB;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use std::sync::Arc;

#[allow(dead_code)]
#[path = "../../../core/tests/common/mod.rs"]
pub mod glaze_run;
pub use glaze_run::Fail;
mod session;
pub use session::*;

/// A key at T of T from the dealer (key generation is not this crate's), and its signers.
pub fn deal(t: usize, seeds: Seeds) -> Result<(Arc<Group>, Vec<Key>), Fail> {
    (0..8)
        .find_map(|s| dealer::deal(t, t, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok())
        .ok_or(Fail::Coordinator("no key passed its check"))
}

/// The first t parties of a key dealt at 8 of 8 as a group of their own, with another chain and size of blocks. Below
/// eight it cannot sign, but it serves the engine and the check of the MACs, which read no share of the key.
pub fn cut(t: usize, chain: usize, per_block: usize, seeds: Seeds) -> Result<(Arc<Group>, Vec<Key>), Fail> {
    let (group, mut keys) = deal(8, seeds)?;
    let mut group = Arc::into_inner(group).ok_or(Fail::Coordinator("the group has one owner"))?;
    let parts = group.parts();
    (parts.row.t, parts.row.n, parts.row.signers) = (t, t, t);
    (parts.row.chain, *parts.per_block) = (chain, per_block);
    keys.truncate(t);
    for key in keys.iter_mut() {
        key.set.truncate(t);
        key.pairs.truncate(t);
    }
    Ok((Arc::new(group), keys))
}

/// Copies of the coins, by place and attempt, for tests that read them.
pub fn read(made: &mut [Coins]) -> Vec<Vec<Coin>> {
    made.iter_mut().map(|m| glaze_run::copy_coins(m.shares_mut())).collect()
}

/// The sum of the signers' shares of one value of attempt k.
pub fn sum(coins: &[Vec<Coin>], k: usize, f: impl Fn(&Coin) -> Fp) -> Fp {
    coins.iter().fold(Fp::new(0), |s, c| s + f(&c[k]))
}

/// K and J of a value of E, or None if it has neither form: K ln 2 + COMB[J] for K below the chain's length, or
/// far + COMB[J] for a chain of ones.
pub fn split(e: u64, chain: usize, far: u64) -> Option<(usize, usize)> {
    let (unit, over) = (UNITS_PER_LN2, (e + P - far) % P);
    let (k, rest) = if over < unit { (chain, over) } else { ((e / unit) as usize, e % unit) };
    if over >= unit && k >= chain {
        return None;
    }
    Some((k, COMB.iter().position(|&c| c == rest)?))
}

/// Whether each of the five MACs of attempt k is the key times its value plus shift.
pub fn macs_hold(coins: &[Vec<Coin>], k: usize, shift: u64) -> [bool; 15] {
    core::array::from_fn(|i| {
        let (v, l) = (i / 3, i % 3);
        let value = sum(coins, k, |c| if v == 0 { c.e } else { c.mu[v - 1] }) + Fp::new(shift);
        sum(coins, k, |c| c.macs[v][l]) == sum(coins, k, |c| c.key[l]) * value
    })
}

/// A ready pool: the engine's session, a change of its coins before the signers take them, and glaze's rounds of the
/// pool. It gives the signers, their set and the pool.
#[allow(clippy::type_complexity)]
pub fn pool<E: Engine + Send>(
    meter: &mut Meter,
    group: &Arc<Group>,
    keys: Vec<Key>,
    blocks: usize,
    seeds: Seeds,
    change: &dyn Fn(&mut [Coins]),
) -> Result<(Vec<Signer>, Vec<usize>, glaze_run::Prepared), Fail> {
    let request = request(group, blocks);
    let mut crs = Crs::new();
    request.expand(&mut crs).map_err(|e| why(usize::MAX, e))?;
    let (id, mut coins) = coins::<E>(meter, &crs, &keys, &request, seeds, 0)?;
    change(&mut coins);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let set = request.set().to_vec();
    for (place, c) in coins.into_iter().enumerate() {
        signers[set[place]].take_coins(c);
    }
    let pre = glaze_run::pool_rounds(meter, &mut signers, &set, id, blocks, seeds, 0)?;
    Ok((signers, set, pre))
}

/// A whole signature at T of T on the engine's coins: the engine, the pool's rounds of glaze, and signing. It gives
/// the public key and the signature, which the stock verifiers must accept.
pub fn whole<E: Engine + Send>(
    meter: &mut Meter,
    t: usize,
    blocks: usize,
    seeds: Seeds,
) -> Result<(Vec<u8>, Vec<u8>), Fail> {
    whole_changed::<E>(meter, t, blocks, seeds, &|_| {})
}

/// The same, with a change of the engine's coins before the signers take them.
pub fn whole_changed<E: Engine + Send>(
    meter: &mut Meter,
    t: usize,
    blocks: usize,
    seeds: Seeds,
    change: &dyn Fn(&mut [Coins]),
) -> Result<(Vec<u8>, Vec<u8>), Fail> {
    let (group, keys) = deal(t, seeds)?;
    meter.begin(Phase::Offline);
    let (mut signers, set, pre) = pool::<E>(meter, &group, keys, blocks, seeds, change)?;
    let mut next = 0;
    let msg = b"a message".to_vec();
    let sig = glaze_run::sign(meter, &group, &mut signers, &set, &pre, &mut next, &msg, seeds, 0)?;
    if !harness::stock::verifies(&group.public().pk, &[], &msg, &sig) {
        return Err(Fail::Coordinator("a signature that the verifiers refuse"));
    }
    Ok((group.public().pk.clone(), sig))
}
