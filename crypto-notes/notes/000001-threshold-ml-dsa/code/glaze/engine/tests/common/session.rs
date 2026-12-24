//! The engine's session for a pool through the coordinator.
use super::glaze_run::{self, Fail};
use glaze::session::{Coins, Group, Key, Signer};
use glaze_engine::{Pool, Request};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Lattice};
use moulin_mpc::error::Abort;
use moulin_mpc::session::{Coordinator, Party, Step};
use std::borrow::Borrow;
use std::sync::Arc;

pub fn why(place: usize, e: impl core::fmt::Debug) -> Fail {
    Fail::Party(place, format!("{e:?}"))
}

/// The request of a pool of the given blocks for the first signers of a group.
pub fn request(g: &Group, blocks: usize) -> Request {
    let set: Vec<usize> = (0..g.row().signers).collect();
    Request::new(g, &set, blocks)
}

/// The engine's session for one pool: the pool's id and every signer's coins, by place, once all have passed the final
/// check and agree with the coordinator on the id.
pub fn coins<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    keys: &[impl Borrow<Key> + Sync],
    request: &Request,
    seeds: Seeds,
    pool: u64,
) -> Result<([u8; 32], Vec<Coins>), Fail> {
    let ids: Vec<usize> = request.set().to_vec();
    let (mut coordinator, task): (Coordinator<Pool<E>>, Vec<u8>) =
        meter.coordinator(|| Pool::coordinator(request)).map_err(|e| why(usize::MAX, e))?;
    let start = |i: usize, (), task: &[u8]| {
        Pool::<E>::party(crs, keys[i].borrow(), request, task, &seeds.get::<64>("engine", i, pool))
    };
    let started = all(meter.round_by_value(&ids, vec![(); ids.len()], To::All(&task), start))
        .map_err(|(place, e)| why(ids[place], e))?;
    let (mut parties, mut messages): (Vec<Party<Pool<E>>>, Vec<Vec<u8>>) = started.into_iter().unzip();
    loop {
        for (place, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(place, message)).map_err(|e| why(usize::MAX, e))?;
        }
        let turn = meter.coordinator(|| coordinator.close(crs)).map_err(|e| why(usize::MAX, e))?;
        let replies: Vec<Vec<u8>> =
            meter.coordinator(|| (0..ids.len()).map(|place| turn.replies.to(place)).collect());
        if let Some(id) = turn.done {
            let end = |_, party: &mut Party<Pool<E>>, reply: &[u8]| match party.round(crs, reply)? {
                Step::Done(made) => Ok(made),
                _ => Err(Abort::OutOfTurn),
            };
            let made = all(meter.deliver(&ids, &mut parties, To::Each(&replies), end))
                .map_err(|(place, e)| why(ids[place], e))?;
            if made.iter().any(|m| m.pool() != id) {
                return Err(Fail::Coordinator("the pool's id differs"));
            }
            return Ok((id, made));
        }
        let step = |_, party: &mut Party<Pool<E>>, reply: &[u8]| match party.round(crs, reply)? {
            Step::Send(message) => Ok(message),
            _ => Err(Abort::OutOfTurn),
        };
        messages = all(meter.round(&ids, &mut parties, To::Each(&replies), step))
            .map_err(|(place, e)| why(ids[place], e))?;
    }
}

/// The reference string of a request, whose expansion counts at each party. The coordinator's calls take a string and
/// read none of it. The bare one that would serve it (Crs::new) and the copy that the run shares lie off the meter.
pub fn expanded(meter: &mut Meter, request: &Request) -> Result<Crs, Fail> {
    let expand = || {
        let mut crs = Crs::new();
        request.expand(&mut crs).map(|()| crs).map_err(|e| why(usize::MAX, e))
    };
    let mut parties = vec![(); request.set().iter().max().map_or(0, |last| last + 1)];
    meter
        .local(request.set(), &mut parties, |_, _| expand().map(drop))
        .into_iter()
        .collect::<Result<(), _>>()?;
    expand()
}

/// A ready pool on the lattice engine for signers that hold their keys, with all work counted as offline.
pub fn prepare(
    meter: &mut Meter,
    group: &Arc<Group>,
    signers: &mut [Signer],
    set: &[usize],
    blocks: usize,
    seeds: Seeds,
    pool: u64,
) -> Result<glaze_run::Prepared, Fail> {
    meter.begin(Phase::Offline);
    let request = Request::new(group, set, blocks);
    let crs = expanded(meter, &request)?;
    let keys: Vec<&Key> = signers.iter().map(Signer::key).collect();
    let (id, coins) = coins::<Lattice>(meter, &crs, &keys, &request, seeds, pool)?;
    for (place, c) in coins.into_iter().enumerate() {
        signers[set[place]].take_coins(c);
    }
    glaze_run::pool_rounds(meter, signers, set, id, blocks, seeds, pool)
}
