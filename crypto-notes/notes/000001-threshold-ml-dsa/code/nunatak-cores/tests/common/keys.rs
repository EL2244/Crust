//! A set-up and a key generation through the meter.
use super::record::{Record, drawn};
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use nunatak_cores::Abort;
use nunatak_cores::key::Share;
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::profile::Profile;
use seed_engine::keys::{Keys, Terms};
#[cfg(feature = "sealed")]
use seed_engine::sealed;
use seed_engine::setup::{self, Setup};

/// The digest of the build, for sealed keys.
pub const BUILD: [u8; 64] = [8; 64];

pub fn why(s: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = s { e } else { Abort::Order }
}

/// A set-up on ML-KEM keys, under their digest, with the record of these keys. It begins the phase of key generation.
pub fn set_up(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<(Vec<Keys>, Record), Abort> {
    set_up_as(m, terms, seeds, false)
}

/// The same, in the sealed form if asked.
pub fn set_up_as(
    m: &mut Meter,
    terms: &Terms,
    seeds: Seeds,
    sealed: bool,
) -> Result<(Vec<Keys>, Record), Abort> {
    let ids: Vec<usize> = (0..terms.n).collect();
    let (secret, fresh) = (drawn(seeds, "kem", terms.n, 0), drawn(seeds, "set-up", terms.n, 0));
    #[cfg(feature = "sealed")]
    let lasting = drawn(seeds, "lasting", terms.n, 0);
    let record = Record::run(&secret);
    let (terms, kems) = (&record.named(terms), &record.kems);
    m.begin(Phase::Keygen);
    let first = |j: usize, (), _: &[u8]| {
        #[cfg(feature = "sealed")]
        if sealed {
            let lasting = (&lasting[j], &mut seed_engine::sealed::Process::new(&BUILD));
            return Setup::sealed(terms, j, kems, &secret[j], lasting, &fresh[j]);
        }
        assert!(!sealed, "the form needs its feature");
        Setup::new(terms, j, kems, &secret[j], &fresh[j])
    };
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(terms, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            let keys = all(ends).map_err(|e| why(e.1))?;
            #[cfg(feature = "sealed")]
            if sealed {
                let load = |k: &Keys| sealed::load(&k.encode(), &mut sealed::Process::new(&BUILD));
                return Ok((keys.iter().map(load).collect::<Result<_, _>>()?, record));
            }
            return Ok((keys, record));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// What a lying coordinator does in a round.
pub type Lie<'a> = &'a mut dyn FnMut(&Host, usize, &mut Vec<Vec<u8>>);

/// A key generation in the phase that the caller has begun. lie sees the coordinator and the number of the round (0 for
/// the request, 1 for Join, and r + 1 for round r), and may change its replies. It gives the end of each holder, or the
/// first refusal before the last delivery.
pub fn generate_with(
    m: &mut Meter,
    profiles: &[Profile],
    (keys, record): (&[Keys], &Record),
    seeds: Seeds,
    run: u64,
    without: u64,
    lie: Lie,
) -> Result<Vec<Result<Share, Abort>>, Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let mut host = m.coordinator(|| Host::new(&profiles[0], &keys[0].terms, &keys[0].name))?;
    let fresh = drawn(seeds, "keygen", keys.len(), run);
    let first = |j: usize, (), _: &[u8]| {
        #[allow(unused_mut)]
        let (mut party, salt) = Keygen::new(&profiles[j], record.with(&keys[j]), &fresh[j])?;
        #[cfg(feature = "lab")]
        party.leave_out(without);
        assert!(cfg!(feature = "lab") || without == 0, "rules are left out under the feature lab");
        Ok((party, salt))
    };
    let mut moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    for round in 0.. {
        let (states, sent): (Vec<Keygen>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let mut replies = m.coordinator(|| host.round(&sent))?;
        lie(&host, round, &mut replies);
        if states[0].waits_for_verdict() {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return Ok(ends.into_iter().map(|e| e.map_err(why)).collect());
        }
        let step = |j: usize, mut s: Keygen, reply: &[u8]| s.step(&keys[j], reply).map(|out| (s, out));
        moves = m.round_by_value(&ids, states, To::Each(&replies), step);
    }
    unreachable!()
}

/// An honest key generation in the phase that the caller has begun.
pub fn generate(
    m: &mut Meter,
    p: &Profile,
    own: (&[Keys], &Record),
    seeds: Seeds,
    run: u64,
) -> Result<Vec<Share>, Abort> {
    generate_with(m, &vec![*p; own.0.len()], own, seeds, run, 0, &mut |_, _, _| {})?.into_iter().collect()
}
