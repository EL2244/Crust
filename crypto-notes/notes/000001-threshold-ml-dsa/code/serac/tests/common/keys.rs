//! Set-ups and keys.
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Long, Origin, Terms};
#[cfg(feature = "sealed")]
use seed_engine::sealed::{Process, load};
use seed_engine::setup::{self, Setup};
use serac::Abort;
use serac::dealer::{self, Known};
use serac::key::Share;
use serac::keygen::{Host, Keygen};
use serac::profile::Profile;
#[cfg(feature = "sealed")]
use std::sync::Mutex;

/// What a caller knows of a set-up from its own record, and the process of each holder in the present start.
pub struct Record {
    /// The public key of the dealer, or none for a run.
    pub dealer: Option<Vec<u8>>,
    /// The holders' ML-KEM keys.
    pub kems: Vec<Vec<u8>>,
    #[cfg(feature = "sealed")]
    started: Vec<Mutex<Process>>,
}

impl Record {
    pub fn of(dealer: Option<Vec<u8>>, kems: Vec<Vec<u8>>) -> Record {
        Record {
            dealer,
            #[cfg(feature = "sealed")]
            started: kems.iter().map(|_| Mutex::new(Process::new(&BUILD))).collect(),
            kems,
        }
    }

    /// A run among the holders whose ML-KEM keys these seeds give.
    pub fn run(n: usize, seeds: Seeds) -> Record {
        Record::of(None, (0..n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect())
    }

    /// The same record after all holders have started anew.
    pub fn restarted(&self) -> Record {
        Record::of(self.dealer.clone(), self.kems.clone())
    }

    /// The process of the holder reads its store.
    pub fn load(&self, keys: &Keys) -> Keys {
        #[cfg(feature = "sealed")]
        if keys.sealed() {
            return load(&keys.encode(), &mut self.started[keys.me].lock().unwrap()).unwrap();
        }
        Keys::decode(&keys.encode()).unwrap()
    }

    /// The record of all dealt set-ups among n.
    pub fn dealt(n: usize) -> Record {
        Record { dealer: Some(vec![5; 32]), ..Record::run(n, Seeds::Fixed("holders")) }
    }

    pub fn origin(&self) -> Origin {
        self.dealer.as_deref().map_or(Origin::Run, Origin::of)
    }

    /// The digest of the dealer's key.
    pub fn digest(&self) -> [u8; 64] {
        self.origin().encode()[1..].try_into().unwrap()
    }

    pub fn holders(&self) -> [u8; 64] {
        setup::holders(&self.kems).unwrap()
    }

    pub fn terms(&self, p: &Profile, long: Long) -> Terms {
        Terms { n: p.cores.n, f: p.cores.f, holders: self.holders(), long, slots: p.cores.slots }
    }

    /// Keys beside this record.
    pub fn with<'a>(&'a self, keys: &'a Keys) -> (&'a Keys, Option<&'a [u8]>, &'a [Vec<u8>]) {
        (keys, self.dealer.as_deref(), &self.kems)
    }

    /// What a holder knows before it takes a string.
    pub fn known(&self, p: &Profile) -> Known {
        Known { profile: *p, kems: self.kems.clone(), setup: self.dealer.clone(), dealer: [9; 64] }
    }
}

/// A dealt set-up, on plain keys.
pub fn set_up(p: &Profile, long: Long, seeds: Seeds) -> Vec<Keys> {
    let record = Record::dealt(p.cores.n);
    seed_engine::keys::deal(&record.terms(p, long), &record.digest(), &seeds.get("set-up", 0, 0))
        .expect("a set-up")
}

/// A dealt set-up with its record, or a run in the sealed form, which takes no dealer.
pub fn set_up_for(p: &Profile, long: Long, seeds: Seeds) -> (Vec<Keys>, Record) {
    #[cfg(feature = "sealed")]
    if p.sealed {
        return set_up_on_kem(&mut Meter::new(p.cores.n), p, long, seeds).expect("a set-up");
    }
    (set_up(p, long, seeds), Record::dealt(p.cores.n))
}

/// The digest of the build.
pub const BUILD: [u8; 64] = [4; 64];

/// A new start of the holder, whose one process reads the store once.
pub fn again(keys: &Keys) -> Keys {
    #[cfg(feature = "sealed")]
    if keys.sealed() {
        return load(&keys.encode(), &mut Process::new(&BUILD)).unwrap();
    }
    Keys::decode(&keys.encode()).unwrap()
}

/// A set-up on ML-KEM keys, counted in the phase of key generation that follows it, with the record that these keys
/// give. The process that runs it also reads the store.
pub fn set_up_on_kem(
    m: &mut Meter,
    p: &Profile,
    long: Long,
    seeds: Seeds,
) -> Result<(Vec<Keys>, Record), Abort> {
    let ids: Vec<_> = (0..p.cores.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let record = Record::of(None, secret.iter().map(setup::kem_key).collect());
    let (terms, kems) = (&record.terms(p, long), &record.kems);
    let first = |j: usize, (), _: &[u8]| {
        let fresh = seeds.get("set-up", j, 0);
        #[cfg(feature = "sealed")]
        if p.sealed {
            return Setup::sealed(
                terms,
                j,
                kems,
                &secret[j],
                (&seeds.get("lasting", j, 0), &mut record.started[j].lock().unwrap()),
                &fresh,
            );
        }
        Setup::new(terms, j, kems, &secret[j], &fresh)
    };
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(terms, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            let loaded = all(ends).map_err(|e| why(e.1))?.iter().map(|k| record.load(k)).collect();
            return Ok((loaded, record));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// What a holder on a dealt set-up knows ahead.
pub fn known(p: &Profile) -> Known {
    Record::dealt(p.cores.n).known(p)
}

/// A dealt key on a dealt set-up, whose shares admit these keys.
pub fn dealt(p: &Profile, keys: &[Keys], seeds: Seeds) -> Vec<Share> {
    // What the holders report of the set-up.
    let (terms, name, record) = (keys[0].terms, keys[0].name, Record::dealt(p.cores.n));
    assert!(keys.iter().all(|k| (k.terms, k.name, k.origin()) == (terms, name, record.origin())));
    let deal = |run| dealer::deal(p, &terms, &record.kems, (&name, &[9; 64]), &seeds.get("key", 0, run)).ok();
    let (strings, known) = ((0..4).find_map(deal).expect("a key"), record.known(p));
    let take = |j: usize| {
        dealer::take(&known, &[], &keys[j], &strings[j], &seeds.get("own", j, 0)).expect("a share")
    };
    (0..keys.len()).map(take).collect()
}

fn why(s: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = s { e } else { Abort::Order }
}

/// Starts a key generation. In the sealed form these keys draw its salt, and serve it to its end.
pub fn start(
    p: &Profile,
    (keys, record): (&mut Keys, &Record),
    salt: &[u8; 64],
    own: &[u8; 32],
) -> Result<(Keygen, Vec<u8>), Abort> {
    #[cfg(feature = "sealed")]
    if p.sealed {
        return Keygen::sealed(p, (keys, &record.kems), salt);
    }
    Keygen::new(p, record.with(keys), salt, own)
}

/// What a lying coordinator does in a round.
pub type Lie<'a> = &'a mut dyn FnMut(&Host, usize, &mut Vec<Vec<u8>>);

/// The end of each holder, or the first refusal before the last delivery.
pub type Ends = Result<Vec<Result<Share, Abort>>, Abort>;

/// The same as generate_on, on a dealt set-up.
pub fn generate_with(
    m: &mut Meter,
    profiles: &[Profile],
    keys: &[Keys],
    seeds: Seeds,
    run: u64,
    without: u64,
    lie: Lie,
) -> Ends {
    generate_on(m, profiles, (keys, &Record::dealt(keys.len())), seeds, run, without, lie)
}

/// A key generation in the phase that the caller has begun, where the process of each holder reads its store. lie
/// sees the coordinator and the number of the round (0 for the request, 1 for Join, and r + 1 for round r), and may
/// change its replies.
pub fn generate_on(
    m: &mut Meter,
    profiles: &[Profile],
    (keys, record): (&[Keys], &Record),
    seeds: Seeds,
    run: u64,
    without: u64,
    lie: Lie,
) -> Ends {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let mut host = m.coordinator(|| Host::new(&profiles[0], &keys[0].terms, &keys[0].name))?;
    let first = |j: usize, mut loaded: Keys, _: &[u8]| {
        let fresh: [u8; 96] = seeds.get("keygen", j, run);
        let (salt, own) = (fresh.first_chunk().unwrap(), fresh.last_chunk().unwrap());
        #[allow(unused_mut)]
        let (mut party, salt) = start(&profiles[j], (&mut loaded, record), salt, own)?;
        #[cfg(feature = "lab")]
        party.leave_out(without);
        assert!(cfg!(feature = "lab") || without == 0, "rules are left out under the feature lab");
        Ok(((party, loaded), salt))
    };
    let mut moves =
        m.round_by_value(&ids, keys.iter().map(|k| record.load(k)).collect(), To::All(&[]), first);
    for round in 0.. {
        let (states, sent): (Vec<(Keygen, Keys)>, Vec<_>) =
            all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let mut replies = m.coordinator(|| host.round(&sent))?;
        lie(&host, round, &mut replies);
        if states[0].0.waits_for_verdict() {
            let end = |_j: usize, (s, _loaded): (Keygen, Keys), reply: &[u8]| {
                #[cfg(feature = "sealed")]
                if profiles[_j].sealed {
                    return s.finish_sealed(&_loaded, &[], reply);
                }
                s.finish(reply)
            };
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), end);
            return Ok(ends.into_iter().map(|e| e.map_err(why)).collect());
        }
        let step = |_, (s, loaded): (Keygen, Keys), reply: &[u8]| {
            s.step(&loaded, reply).map(|(s, out)| ((s, loaded), out))
        };
        moves = m.round_by_value(&ids, states, To::Each(&replies), step);
    }
    unreachable!()
}

/// Honest runs until a key passes its test, counted as one key generation.
pub fn generate(
    m: &mut Meter,
    p: &Profile,
    set_up: (&[Keys], &Record),
    seeds: Seeds,
) -> Result<Vec<Share>, Abort> {
    let mut end = Err(Abort::Test);
    m.begin(Phase::Keygen);
    for run in 0..4 {
        if matches!(end, Err(Abort::Test)) {
            let ends = generate_on(m, &vec![*p; p.cores.n], set_up, seeds, run, 0, &mut |_, _, _| {});
            end = ends.and_then(|all| all.into_iter().collect());
        }
    }
    end
}
