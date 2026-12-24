//! The run of a set-up through the coordinator, shared by tests, examples and the benchmark.
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::setup::{Coordinator, Party, Request, Step};
use glaze_lasting::store::Store;
use harness::meter::{Meter, Silence, To};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;

/// The round whose reply was refused, and each place that refused with its reason. The coordinator has usize::MAX.
pub type Stop = (usize, Vec<(usize, Option<Abort>)>);
/// What a hostile coordinator may do: read the messages of a round, and change the replies by party.
pub type Change<'a> = &'a mut dyn FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]);

fn all<T>(round: usize, got: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Stop> {
    let why = |s: &Silence<Abort>| if let Silence::Aborted(e) = s { Some(*e) } else { None };
    let failed: Vec<_> =
        got.iter().enumerate().filter_map(|(i, r)| Some((i, why(r.as_ref().err()?)))).collect();
    if failed.is_empty() {
        Ok(got.into_iter().filter_map(Result::ok).collect())
    } else {
        Err((round, failed))
    }
}

/// A run among all members, and the name that the coordinator holds. The count is that of earlier starts.
#[allow(clippy::vec_box)]
pub fn run<E: glaze_lasting::setup::Allowed + Send>(
    meter: &mut Meter,
    crs: &Crs,
    members: &[Member],
    request: &Request,
    seeds: Seeds,
    count: u64,
) -> Result<(Vec<Box<Store>>, [u8; 64]), Stop> {
    changed::<E>(meter, crs, members, request, seeds, count, &mut |_| (), &mut |_, _, _| ())
}

/// The same with cheaters among the parties, and under a coordinator that changes its replies.
#[allow(clippy::vec_box)]
pub fn changed<E: glaze_lasting::setup::Allowed + Send>(
    meter: &mut Meter,
    crs: &Crs,
    members: &[Member],
    request: &Request,
    seeds: Seeds,
    count: u64,
    cheat: &mut dyn FnMut(&mut [Party<E>]),
    change: Change,
) -> Result<(Vec<Box<Store>>, [u8; 64]), Stop> {
    let ids = Vec::from_iter(0..members.len());
    let hub = |round, e| (round, vec![(usize::MAX, Some(e))]);
    let (mut coordinator, task) = Coordinator::<E>::new(request);
    let start = |i: usize, (), task: &[u8]| {
        Party::<E>::start(crs, &members[i], request, task, count, &seeds.get("set-up", i, count))
    };
    let started = meter.round_by_value(&ids, vec![(); ids.len()], To::All(&task), start);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = all(0, started)?.into_iter().unzip();
    cheat(&mut parties);
    for round in 0.. {
        for (p, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(p, message)).map_err(|e| hub(round, e))?;
        }
        let (mut replies, name) = meter.coordinator(|| coordinator.close()).map_err(|e| hub(round, e))?;
        change(round, &messages, &mut replies);
        if let Some(name) = name {
            let end = |_, party: &mut Party<E>, reply: &[u8]| match party.round(crs, reply)? {
                Step::Done(store) => Ok(store),
                Step::Send(_) => Err(Abort::State),
            };
            return Ok((all(round, meter.deliver(&ids, &mut parties, To::Each(&replies), end))?, name));
        }
        let step = |_, party: &mut Party<E>, reply: &[u8]| match party.round(crs, reply)? {
            Step::Send(message) => Ok(message),
            Step::Done(_) => Err(Abort::State),
        };
        messages = all(round, meter.round(&ids, &mut parties, To::Each(&replies), step))?;
    }
    unreachable!()
}
