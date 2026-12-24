//! A set-up and a key generation through the meter.
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Origin, Terms};
use seed_engine::setup::{self, Setup};
use yedoma::Abort;
use yedoma::key::Share;
use yedoma::keygen::{Host, Keygen};
use yedoma::profile::Profile;

fn why(s: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = s { e } else { Abort::Order }
}

/// A set-up on ML-KEM keys, under their digest. It begins the phase of key generation.
pub fn set_up(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    ran(m, terms, seeds).map(|x| x.0)
}

/// The same, with the record of the holders.
pub fn ran(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<(Vec<Keys>, Record), Abort> {
    set_up_by(m, terms, seeds, &|t, j, kems, own, fresh| Setup::new(t, j, kems, own, fresh))
}

/// The public key that authenticates the links of the dealer of set-ups.
pub const DEALER: &[u8] = &[5; 32];

/// What a caller knows of a set-up from its own record.
pub struct Record {
    /// The public key of the dealer, or none for a run.
    pub dealer: Option<&'static [u8]>,
    /// The holders' ML-KEM keys.
    pub kems: Vec<Vec<u8>>,
}

#[allow(dead_code)]
impl Record {
    /// A run among the holders whose ML-KEM keys these seeds give, if they repeat.
    pub fn run(n: usize, seeds: Seeds) -> Record {
        Record { dealer: None, kems: (0..n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect() }
    }

    /// A dealt set-up for the same holders.
    pub fn dealt(n: usize, seeds: Seeds) -> Record {
        Record { dealer: Some(DEALER), ..Record::run(n, seeds) }
    }

    pub fn origin(&self) -> Origin {
        self.dealer.map_or(Origin::Run, Origin::of)
    }

    /// These terms with the digest of the holders.
    pub fn named(&self, terms: &Terms) -> Terms {
        Terms { holders: setup::holders(&self.kems).unwrap(), ..*terms }
    }

    /// The digest of the dealer's key.
    pub fn digest(&self) -> [u8; 64] {
        self.origin().encode()[1..].try_into().unwrap()
    }

    /// The dealer's keys for all holders.
    pub fn deal(&self, terms: &Terms, seed: &[u8; 64]) -> Vec<Keys> {
        seed_engine::keys::deal(&self.named(terms), &self.digest(), seed).expect("a set-up")
    }

    /// Keys beside this record.
    pub fn with<'a>(&'a self, keys: &'a Keys) -> (&'a Keys, Option<&'a [u8]>, &'a [Vec<u8>]) {
        (keys, self.dealer, &self.kems)
    }

    /// Terms and name of a set-up, if the reports of all holders agree and name the origin of this record.
    pub fn reported(&self, keys: &[Keys]) -> Option<(Terms, [u8; 64])> {
        let report = |k: &Keys| (k.terms, k.name, k.origin());
        let (terms, name, origin) = report(&keys[0]);
        let agree = keys.len() == terms.n && keys.iter().all(|k| report(k) == report(&keys[0]));
        (agree && origin == self.origin()).then_some((terms, name))
    }
}

/// The digest of the build.
#[allow(dead_code)]
pub const BUILD: [u8; 64] = [6; 64];

/// The same in the sealed form. One process of each holder runs the set-up and reads the stored keys.
#[cfg(feature = "sealed")]
#[allow(dead_code)]
pub fn set_up_sealed(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    ran_sealed(m, terms, seeds).map(|x| x.0)
}

/// The same, with the record of the holders.
#[cfg(feature = "sealed")]
pub fn ran_sealed(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<(Vec<Keys>, Record), Abort> {
    use seed_engine::sealed::{Process, load};
    let all: Vec<_> = (0..terms.n).map(|_| std::sync::Mutex::new(Process::new(&BUILD))).collect();
    let start = |t: &Terms, j: usize, kems: &[Vec<u8>], own: &[u8; 64], fresh: &[u8; 64]| {
        Setup::sealed(t, j, kems, own, (&seeds.get("lasting", j, 0), &mut all[j].lock().unwrap()), fresh)
    };
    let (keys, record) = set_up_by(m, terms, seeds, &start)?;
    let read = keys.iter().zip(&all).map(|(k, process)| load(&k.encode(), &mut process.lock().unwrap()));
    Ok((read.collect::<Result<_, _>>()?, record))
}

type Start<'a> =
    &'a (dyn Fn(&Terms, usize, &[Vec<u8>], &[u8; 64], &[u8; 64]) -> Result<(Setup, Vec<u8>), Abort> + Sync);

/// Dealt keys under seals.
#[cfg(feature = "sealed")]
#[allow(dead_code)]
pub fn attached(keys: Vec<Keys>, seeds: Seeds) -> Vec<Keys> {
    let process = || seed_engine::sealed::Process::new(&BUILD);
    let seal = |(j, k)| seed_engine::sealed::attach(k, &seeds.get("lasting", j, 0), &mut process()).unwrap();
    keys.into_iter().enumerate().map(seal).collect()
}

/// A set-up in which each holder starts by the given call.
pub fn set_up_by(
    m: &mut Meter,
    terms: &Terms,
    seeds: Seeds,
    start: Start,
) -> Result<(Vec<Keys>, Record), Abort> {
    let ids: Vec<usize> = (0..terms.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let record = Record { dealer: None, kems: secret.iter().map(setup::kem_key).collect() };
    let (terms, kems) = (&record.named(terms), &record.kems);
    m.begin(Phase::Keygen);
    let first = |j: usize, (), _: &[u8]| start(terms, j, kems, &secret[j], &seeds.get("set-up", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(terms, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return Ok((all(ends).map_err(|e| why(e.1))?, record));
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
    let host = m.coordinator(|| Host::new(&profiles[0], &keys[0].terms, &keys[0].name))?;
    let first = |j: usize, (), _: &[u8]| {
        #[allow(unused_mut)]
        let (mut party, salt) =
            Keygen::new(&profiles[j], record.with(&keys[j]), &seeds.get("keygen", j, run))?;
        #[cfg(feature = "lab")]
        party.leave_out(without);
        assert!(cfg!(feature = "lab") || without == 0, "rules are left out under the feature lab");
        Ok((party, salt))
    };
    let moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    go_on(m, host, keys, moves, lie)
}

type Moves = Vec<Result<(Keygen, Vec<u8>), Silence<Abort>>>;

fn go_on(
    m: &mut Meter,
    mut host: Host,
    keys: &[Keys],
    mut moves: Moves,
    lie: Lie,
) -> Result<Vec<Result<Share, Abort>>, Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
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
    keys: (&[Keys], &Record),
    seeds: Seeds,
    run: u64,
) -> Result<Vec<Share>, Abort> {
    generate_with(m, &vec![*p; keys.0.len()], keys, seeds, run, 0, &mut |_, _, _| {})?.into_iter().collect()
}

/// The same in the sealed form.
#[cfg(feature = "sealed")]
#[allow(dead_code)]
pub fn generate_sealed(
    m: &mut Meter,
    p: &Profile,
    (keys, record): (&mut [Keys], &Record),
    seeds: Seeds,
) -> Result<Vec<Share>, Abort> {
    let ids: Vec<usize> = (0..p.n).collect();
    let host = m.coordinator(|| Host::new(p, &keys[0].terms, &keys[0].name))?;
    let first = |j: usize, own: &mut Keys, _: &[u8]| {
        Keygen::sealed(p, (own, record.dealer, &record.kems), &seeds.get("keygen", j, 0))
    };
    let moves = m.round_by_value(&ids, keys.iter_mut().collect(), To::All(&[]), first);
    go_on(m, host, keys, moves, &mut |_, _, _| {})?.into_iter().collect()
}
