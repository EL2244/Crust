//! A sealed set-up and key generation through the meter.
use super::keys::why;
use super::record::{Record, drawn};
use harness::meter::{Meter, To, all};
use harness::seed::Seeds;
use nunatak_cores::Abort;
use nunatak_cores::key::Share;
use nunatak_cores::keygen::Host;
use nunatak_cores::keygen::sealed::Maker;
use nunatak_cores::profile::Profile;
use seed_engine::keys::Keys;

pub use super::keys::BUILD;

/// Dealt keys under the lasting keys of their holders.
pub fn attach(keys: Vec<Keys>, seeds: Seeds) -> Vec<Keys> {
    let one = |k: Keys| {
        let lasting = seeds.get("lasting", k.me, 0);
        seed_engine::sealed::attach(k, &lasting, &mut seed_engine::sealed::Process::new(&BUILD)).unwrap()
    };
    keys.into_iter().map(one).collect()
}

/// An honest key generation in the phase that the caller has begun.
pub fn generate(
    m: &mut Meter,
    p: &Profile,
    (keys, record): (Vec<Keys>, &Record),
    seeds: Seeds,
) -> Result<(Vec<Share>, Vec<Keys>), Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let mut host = m.coordinator(|| Host::new(p, &keys[0].terms, &keys[0].name))?;
    let mut makers: Vec<_> = keys.into_iter().map(Maker::new).collect();
    let fresh = drawn(seeds, "keygen", ids.len(), 0);
    let first = |j: usize, x: &mut Maker, _: &[u8]| x.start(p, record.names(), &fresh[j]);
    let mut moves = m.round(&ids, &mut makers, To::All(&[]), first);
    loop {
        let sent = all(moves).map_err(|e| why(e.1))?;
        let replies = m.coordinator(|| host.round(&sent))?;
        if makers[0].waits_for_verdict() {
            let ends = m.deliver(&ids, &mut makers, To::Each(&replies), |_, x, reply| x.finish(&[], reply));
            return Ok((all(ends).map_err(|e| why(e.1))?, makers.into_iter().map(Maker::keys).collect()));
        }
        moves = m.round(&ids, &mut makers, To::Each(&replies), |_, x, reply| x.step(reply));
    }
}
