//! The run of a pool's session through the coordinator, shared by the tests and the examples.
use glaze::params::{P, UNITS_PER_LN2};
use glaze_joined::form::Form;
use glaze_joined::keys::{Group, Key};
use glaze_joined::pool::{Pool, Public, Ready, Request, View};
use glaze_proof::Fp;
use harness::meter::{Meter, Silence, To, all};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::Abort;
use moulin_mpc::session::{Party, Step};

/// The place that stopped, or usize::MAX for the coordinator, with the round whose reply it refused and its reason.
pub type Stop = (usize, usize, Silence<Abort>);

fn hub(round: usize, e: Abort) -> Stop {
    (usize::MAX, round, Silence::Aborted(e))
}

/// What a hostile coordinator may do: read the messages of a round, and change the replies by place.
pub type Change<'a> = &'a mut dyn FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]);

/// The session of one pool, for the keys of the request's set in its order. The number is the count of starts.
#[allow(clippy::vec_box)]
pub fn session<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    keys: &[Key],
    request: &Request,
    seeds: Seeds,
    number: u64,
) -> Result<(Vec<Box<Ready>>, Public), Stop> {
    changed::<E>(meter, crs, keys, request, seeds, number, &mut |_, _, _| ())
}

/// The same under a coordinator that changes its replies. Round 0 holds the nonces.
#[allow(clippy::vec_box)]
pub fn changed<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    keys: &[Key],
    request: &Request,
    seeds: Seeds,
    number: u64,
    change: Change,
) -> Result<(Vec<Box<Ready>>, Public), Stop> {
    let ids = request.setting().set.clone();
    let place = |id: usize| ids.iter().position(|&x| x == id).expect("a member");
    let opened = meter.coordinator(|| Pool::<E>::coordinator(request));
    let (mut coordinator, task) = opened.map_err(|e| hub(0, e))?;
    let start = |i: usize, (), task: &[u8]| {
        Pool::<E>::party(crs, &keys[place(i)], request, task, number, &seeds.get::<64>("pool", i, number))
    };
    let started = all(meter.round_by_value(&ids, vec![(); ids.len()], To::All(&task), start));
    let (mut parties, mut messages): (Vec<Party<Pool<E>>>, Vec<Vec<u8>>) =
        started.map_err(|(p, e)| (p, 0, e))?.into_iter().unzip();
    for round in 0.. {
        for (p, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(p, message)).map_err(|e| hub(round, e))?;
        }
        let turn = meter.coordinator(|| coordinator.close(crs)).map_err(|e| hub(round, e))?;
        let mut replies: Vec<Vec<u8>> =
            meter.coordinator(|| (0..ids.len()).map(|p| turn.replies.to(p)).collect());
        change(round, &messages, &mut replies);
        if let Some(public) = turn.done {
            let end = |_, party: &mut Party<Pool<E>>, reply: &[u8]| match party.round(crs, reply)? {
                Step::Done(ready) => Ok(ready),
                _ => Err(Abort::OutOfTurn),
            };
            let ready =
                all(meter.deliver_by_value(&ids, parties.iter_mut().collect(), To::Each(&replies), end));
            return Ok((ready.map_err(|(p, e)| (p, round, e))?, public));
        }
        let step = |_, party: &mut Party<Pool<E>>, reply: &[u8]| match party.round(crs, reply)? {
            Step::Send(message) => Ok(((), message)),
            _ => Err(Abort::OutOfTurn),
        };
        let sent = all(meter.round_by_value(&ids, parties.iter_mut().collect(), To::Each(&replies), step));
        messages = sent.map_err(|(p, e)| (p, round, e))?.into_iter().map(|x| x.1).collect();
    }
    unreachable!()
}

/// The sum of one value over the views.
pub fn sum(views: &[View], f: impl Fn(&View) -> Fp) -> Fp {
    views.iter().fold(Fp::ZERO, |s, v| s + f(v))
}

/// K and J of a value of E, or None if it has neither form: K ln 2 + e_J for K below the chain's length, or far + e_J.
pub fn split(e: u64, chain: usize, far: u64, comb: &[u64]) -> Option<(usize, usize)> {
    let (unit, over) = (UNITS_PER_LN2, (e + P - far) % P);
    let (k, rest) = if over < unit { (chain, over) } else { ((e / unit) as usize, e % unit) };
    if over >= unit && k >= chain {
        return None;
    }
    Some((k, comb.iter().position(|&c| c == rest)?))
}

/// Keys dealt at 5 of 5, cut to a set among the five under another threshold, chain, size of blocks and comb. They
/// cannot sign, but they serve a pool, which reads no share of the key.
pub fn cut(
    set: &[usize],
    threshold: usize,
    chain: usize,
    per_block: usize,
    comb: usize,
) -> (Group, Vec<Key>) {
    cut_in(Form::PLAIN, set, threshold, chain, per_block, comb)
}

/// The same in a form.
pub fn cut_in(
    form: Form,
    set: &[usize],
    threshold: usize,
    chain: usize,
    per_block: usize,
    comb: usize,
) -> (Group, Vec<Key>) {
    let (key, mut group) = super::bound::dealt_key(form, 207, 1, 1);
    let mut keys = key.keys(207);
    let row = &mut group.row.core;
    (row.t, row.signers, row.chain, row.per_block, group.row.comb) =
        (threshold, set.len(), chain, per_block, comb);
    keys.retain(|k| set.contains(&k.id));
    keys.iter_mut().for_each(|k| k.set = set.to_vec());
    (group, keys)
}
