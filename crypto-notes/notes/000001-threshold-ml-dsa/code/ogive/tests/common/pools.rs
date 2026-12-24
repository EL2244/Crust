//! The making of a pool on the meter.
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, To};
use ogive::{Abort, Group, Made, Parties, Pool, PoolRelay, Seen, Signer};

/// The pools of a set by place, and their public record. signers holds all parties, and number parts the fresh bytes
/// of the pools of one run. The caller names the phase.
pub fn pool(
    meter: &mut Meter,
    g: &Group,
    signers: &[&Signer],
    s: Parties,
    (attempts, kits): (u16, u16),
    seeds: Seeds,
    number: u64,
) -> Result<(Vec<Pool>, Seen), String> {
    let (err, silent) = (|e: Abort| format!("{e:?}"), |e| format!("{e:?}"));
    let (mut relay, request) = meter.coordinator(|| PoolRelay::begin(g, s, attempts, kits)).map_err(err)?;
    let ids: Vec<usize> = relay.places().iter().map(|&i| usize::from(i) - 1).collect();
    let toss = |i: usize, (), r: &[u8]| signers[i].toss(r, &seeds.get("pool", i, number));
    let first = meter.round_by_value(&ids, vec![(); ids.len()], To::All(&request), toss);
    let (mut states, mut replies): (Vec<_>, Vec<_>) = all(first).map_err(silent)?.into_iter().unzip();
    loop {
        let requests = meter.coordinator(|| relay.round(&replies)).map_err(err)?;
        if relay.finished() {
            let kept = meter.deliver_by_value(&ids, states, To::Each(&requests), |i, m, r| {
                match m.step(signers[i], r)? {
                    Made::Kept(pool) => Ok(*pool),
                    Made::Round(..) => Err(Abort::Refused),
                }
            });
            return Ok((all(kept).map_err(silent)?, relay.seen().map_err(err)?));
        }
        let next = meter.round_by_value(&ids, states, To::Each(&requests), |i, m, r| {
            match m.step(signers[i], r)? {
                Made::Round(m, message) => Ok((*m, message)),
                Made::Kept(_) => Err(Abort::Refused),
            }
        });
        (states, replies) = all(next).map_err(silent)?.into_iter().unzip();
    }
}
