//! A set-up and a key generation through the meter.
use frazil::Abort;
use frazil::fixed::{self, Moved, Mover, Names};
use frazil::key::{CAPS, Share};
use frazil::keygen::{Host, Keygen};
use frazil::profile::Profile;
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use seed_engine::family::Family;
use seed_engine::keys::{Keys, Terms};
#[cfg(feature = "sealed")]
use seed_engine::sealed::{Process, load};
use seed_engine::setup::{self, Setup};

fn why(s: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = s { e } else { Abort::Order }
}

/// The keys of all holders, and the ML-KEM keys that their digest of the holders hashes.
pub type Listed = (Vec<Keys>, Vec<Vec<u8>>);

/// The ML-KEM keys of n holders. On fixed seeds they are those of the set-ups below.
pub fn kems(n: usize, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect()
}

/// A set-up on ML-KEM keys, under their digest. It begins the phase of key generation.
pub fn set_up(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<Listed, Abort> {
    set_up_on(m, terms, || None, seeds)
}

/// The same on a covering, which each holder and the coordinator build.
pub fn set_up_on(
    m: &mut Meter,
    terms: &Terms,
    build: impl Fn() -> Option<Family> + Sync,
    seeds: Seeds,
) -> Result<Listed, Abort> {
    let ids: Vec<usize> = (0..terms.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
    let terms = &Terms { holders: setup::holders(&kems).unwrap(), ..*terms };
    m.begin(Phase::Keygen);
    let on = &m.coordinator(&build);
    let first = |j: usize, (), _: &[u8]| match &build() {
        Some(f) => Setup::on((terms, f), j, &kems, &secret[j], &seeds.get("set-up", j, 0)),
        None => Setup::new(terms, j, &kems, &secret[j], &seeds.get("set-up", j, 0)),
    };
    let mut moves = m.round_by_value(&ids, vec![(); terms.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| match on {
            Some(f) => setup::relay_on((terms, f), round, &sent),
            None => setup::relay(terms, round, &sent),
        })?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return Ok((all(ends).map_err(|e| why(e.1))?, kems));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// The digest of the build in tests.
#[cfg(feature = "sealed")]
pub const BUILD: [u8; 64] = [9; 64];

/// A sealed set-up, after which each holder starts anew.
#[cfg(feature = "sealed")]
pub fn set_up_sealed(m: &mut Meter, terms: &Terms, seeds: Seeds) -> Result<Listed, Abort> {
    let mut processes: Vec<_> = (0..terms.n).map(|_| Process::new(&BUILD)).collect();
    let (keys, kems) = set_up_in(m, terms, seeds, &mut processes)?;
    Ok((keys.iter().map(again).collect(), kems))
}

/// A sealed set-up in these processes, which store their keys and read them. It begins the phase of key generation.
#[cfg(feature = "sealed")]
pub fn set_up_in(
    m: &mut Meter,
    terms: &Terms,
    seeds: Seeds,
    processes: &mut [Process],
) -> Result<Listed, Abort> {
    let ids: Vec<usize> = (0..terms.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
    let terms = &Terms { holders: setup::holders(&kems).unwrap(), ..*terms };
    m.begin(Phase::Keygen);
    let first = |j: usize, process: &mut Process, _: &[u8]| {
        let lasting = (&seeds.get("lasting", j, 0), process);
        Setup::sealed(terms, j, &kems, &secret[j], lasting, &seeds.get("set-up", j, 0))
    };
    let mut moves = m.round_by_value(&ids, processes.iter_mut().collect(), To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(terms, round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            let made = all(ends).map_err(|e| why(e.1))?;
            let read = made.iter().zip(processes).map(|(keys, process)| load(&keys.encode(), process));
            return Ok((read.collect::<Result<_, _>>()?, kems));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// A new value on the stored form of plain or sealed keys. It starts a process.
pub fn again(keys: &Keys) -> Keys {
    #[cfg(feature = "sealed")]
    if keys.sealed() {
        return load(&keys.encode(), &mut Process::new(&BUILD)).expect("a stored form");
    }
    Keys::decode(&keys.encode()).expect("a stored form")
}

/// The same keys with another value of the first seed.
#[cfg(all(feature = "sealed", feature = "lab"))]
pub fn second_store(keys: &Keys) -> Keys {
    let (mut b, n) = (keys.encode().to_vec(), keys.terms.n);
    b[132 + 32 * (n - 1)] ^= 1;
    if !keys.sealed() {
        return Keys::forged(&b);
    }
    let (plain, end) = (b.len() - 32 - 64 * n, b.len() - 64);
    let mut first = Keys::forged(&b[..plain]).encode();
    let parts: [&[u8]; 2] = [&[keys.me as u8], &keys.name];
    let mark =
        seed_engine::hash::short(b[plain..plain + 32].try_into().unwrap(), "seed-engine/print-mark", &parts);
    let last = seed_engine::hash::digest(
        "seed-engine/sealed-form",
        &[&first[plain - 64..], &mark, &b[plain + 32..end]],
    );
    first[plain - 64..].iter_mut().for_each(|x| *x = !*x);
    load(&[&first[..], &b[plain..end], &last].concat(), &mut Process::new(&BUILD)).unwrap()
}

/// The set-up for signers, in the phase that the caller has begun.
pub fn set_up_beside(m: &mut Meter, keys: &[Keys], on: &Family, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    set_up_built(m, keys, || on.clone(), seeds)
}

/// The same on a family that each holder and the coordinator build.
pub fn set_up_built(
    m: &mut Meter,
    keys: &[Keys],
    build: impl Fn() -> Family + Sync,
    seeds: Seeds,
) -> Result<Vec<Keys>, Abort> {
    let (ids, on): (Vec<usize>, _) = ((0..keys.len()).collect(), &m.coordinator(&build));
    let first = |j: usize, (), _: &[u8]| Setup::beside(&keys[j], &build(), &seeds.get("second", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    for round in [1, 3, 4] {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay_on((&keys[0].terms, on), round, &sent))?;
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return all(ends).map_err(|e| why(e.1));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// Dealt keys, written into the stores as keys of a run. They stand in for a run where only its keys matter.
pub fn as_run(dealt: Vec<Keys>, on: Option<&Family>) -> Vec<Keys> {
    let one = |keys: Keys| {
        let mut b = keys.encode();
        let last = b.len() - 64;
        b[last - 129..last].fill(0);
        let end = seed_engine::hash::digest("seed-engine/stored", &[keys.family(), &b[..last]]);
        b[last..].copy_from_slice(&end);
        on.map_or_else(|| Keys::decode(&b), |family| Keys::decode_on(family, &b)).expect("a stored form")
    };
    dealt.into_iter().map(one).collect()
}

/// What a lying coordinator does in a round.
pub type Lie<'a> = &'a mut dyn FnMut(&Host, usize, &mut Vec<Vec<u8>>);

/// A key generation in the phase that the caller has begun. lie sees the coordinator and the number of the round (0 for
/// the request, 1 for Join, and r + 1 for round r), and may change its replies. It gives the end of each holder, or the
/// first refusal before the last delivery. lab holds the rules that are left out and the caps.
pub fn generate_with(
    m: &mut Meter,
    profiles: &[Profile],
    (keys, kems): (&[Keys], &[Vec<u8>]),
    (seeds, run): (Seeds, u64),
    lab: (u64, [u64; 2]),
    lie: Lie,
) -> Result<Vec<Result<Share, Abort>>, Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let host = m.coordinator(|| Host::new(&profiles[0], &keys[0].terms, &keys[0].name))?;
    let first = |j: usize, (), _: &[u8]| {
        #[allow(unused_mut)]
        let (mut party, salt) = Keygen::new(&profiles[j], &keys[j], kems, &seeds.get("keygen", j, run))?;
        #[cfg(feature = "lab")]
        party.leave_out(lab.0, lab.1);
        assert!(cfg!(feature = "lab") || lab == (0, CAPS), "rules are left out under the feature lab");
        Ok((party, salt))
    };
    let moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    drive(m, host, keys, moves, (seeds, run), lie)
}

/// The same on sealed keys, with no rule left out.
#[cfg(feature = "sealed")]
pub fn generate_sealed_with(
    m: &mut Meter,
    p: &Profile,
    (keys, kems): (&mut [Keys], &[Vec<u8>]),
    (seeds, run): (Seeds, u64),
    lie: Lie,
) -> Result<Vec<Result<Share, Abort>>, Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let host = m.coordinator(|| Host::new(p, &keys[0].terms, &keys[0].name))?;
    let first =
        |j: usize, own: &mut Keys, _: &[u8]| Keygen::sealed(p, own, kems, &seeds.get("keygen", j, run));
    let moves = m.round_by_value(&ids, keys.iter_mut().collect(), To::All(&[]), first);
    drive(m, host, keys, moves, (seeds, run), lie)
}

/// Honest runs on sealed keys until a key passes its test.
#[cfg(feature = "sealed")]
pub fn generate_sealed(
    m: &mut Meter,
    p: &Profile,
    (keys, kems): (&mut [Keys], &[Vec<u8>]),
    seeds: Seeds,
) -> Result<Vec<Share>, Abort> {
    for run in 0..8 {
        let ends = generate_sealed_with(m, p, (keys, kems), (seeds, run), &mut |_, _, _| {});
        match ends.and_then(|all| all.into_iter().collect()) {
            Err(Abort::Test) => {}
            end => return end,
        }
    }
    Err(Abort::Test)
}

/// The rounds after the salts.
#[allow(clippy::type_complexity)]
fn drive(
    m: &mut Meter,
    mut host: Host,
    keys: &[Keys],
    mut moves: Vec<Result<(Keygen, Vec<u8>), Silence<Abort>>>,
    (seeds, run): (Seeds, u64),
    lie: Lie,
) -> Result<Vec<Result<Share, Abort>>, Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    for round in 0.. {
        let (states, sent): (Vec<Keygen>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let mut replies = m.coordinator(|| host.round(&sent))?;
        lie(&host, round, &mut replies);
        if states[0].waits_for_verdict() {
            let end =
                |j: usize, s: Keygen, reply: &[u8]| s.finish(&keys[j], reply, &seeds.get("own", j, run));
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), end);
            return Ok(ends.into_iter().map(|e| e.map_err(why)).collect());
        }
        let step = |j: usize, mut s: Keygen, reply: &[u8]| s.step(&keys[j], reply).map(|out| (s, out));
        moves = m.round_by_value(&ids, states, To::Each(&replies), step);
    }
    unreachable!()
}

/// A move of the key, with these rules left out. lie sees the number of the round and the replies.
#[allow(clippy::type_complexity)]
pub fn move_key(
    m: &mut Meter,
    shares: &[Share],
    (keys, second): (&[Keys], &[Keys]),
    family: &Family,
    (seeds, rules): (Seeds, u64),
    lie: &mut dyn FnMut(usize, &mut Vec<Vec<u8>>),
) -> Result<(Vec<Result<Moved, Abort>>, Names), Abort> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let names = Names { signers: family.signers(), setup: second[0].name, last: [0; 64] };
    let mut host =
        m.coordinator(|| fixed::Host::new(shares[0].group(), &keys[0].terms, names.signers, &names.setup))?;
    #[cfg(feature = "lab")]
    if rules != 0 {
        host = fixed::Host::without(shares[0].group(), &keys[0].terms, names, rules)?;
    }
    let first = |j: usize, (), _: &[u8]| {
        #[cfg(feature = "lab")]
        if rules != 0 {
            return Mover::without(&shares[j], (&keys[j], &second[j]), family, &[j as u8 + 1; 64], rules);
        }
        assert_eq!(rules, 0, "rules are left out under the feature lab");
        Mover::new(&shares[j], (&keys[j], &second[j]), family, &seeds.get("move", j, 0))
    };
    let mut moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    for round in 0.. {
        let (states, sent): (Vec<Mover>, Vec<_>) = all(moves).map_err(|e| why(e.1))?.into_iter().unzip();
        let mut replies = m.coordinator(|| host.round(&sent))?;
        lie(round, &mut replies);
        if states[0].waits_for_verdict() {
            let end = |j: usize, s: Mover, reply: &[u8]| s.finish(&shares[j], (&keys[j], &second[j]), reply);
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), end);
            return Ok((ends.into_iter().map(|e| e.map_err(why)).collect(), host.names().unwrap()));
        }
        let step = |j: usize, mut s: Mover, b: &[u8]| {
            s.step(&shares[j], (&keys[j], &second[j]), b).map(|out| (s, out))
        };
        moves = m.round_by_value(&ids, states, To::Each(&replies), step);
    }
    unreachable!()
}

/// One honest run in the phase that the caller has begun. About one in a hundred ends with Test.
pub fn once(m: &mut Meter, p: &Profile, on: &Listed, seeds: Seeds, run: u64) -> Result<Vec<Share>, Abort> {
    let all = vec![*p; on.0.len()];
    generate_with(m, &all, (&on.0, &on.1), (seeds, run), (0, CAPS), &mut |_, _, _| {})?.into_iter().collect()
}

/// Honest runs until a key passes its test. All runs count toward the one key.
pub fn generate(m: &mut Meter, p: &Profile, on: &Listed, seeds: Seeds) -> Result<Vec<Share>, Abort> {
    for run in 0..8 {
        match once(m, p, on, seeds, run) {
            Err(Abort::Test) => {}
            end => return end,
        }
    }
    Err(Abort::Test)
}
