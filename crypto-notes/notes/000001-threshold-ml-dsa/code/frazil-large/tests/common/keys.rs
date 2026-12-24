//! Runs of pair keys, dealt keys and key generation, on meters.
use frazil_large::key::Share;
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::{Abort, dealer};
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use large_engine::groups;
use large_engine::keys::Keys;
use large_engine::setup::{self, Setup};

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// The last batch that the caller allows has run.
    Stop,
}

pub fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// The most slots that this many preparers fill.
pub fn slots(p: &Profile, preparers: usize) -> usize {
    ((preparers + 1 - 2 * p.terms.f) / 2).min(p.terms.slots)
}

/// The run of pair keys.
pub fn set_up(m: &mut Meter, p: &Profile, seeds: Seeds) -> Vec<Keys> {
    recorded(m, p, seeds).0
}

/// The same, with the list of the holders' ML-KEM keys.
pub fn recorded(m: &mut Meter, p: &Profile, seeds: Seeds) -> (Vec<Keys>, Vec<Vec<u8>>) {
    let ids: Vec<usize> = (0..p.terms.n).collect();
    let secret: Vec<_> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
    m.begin(Phase::Keygen);
    let first =
        |j: usize, (), _: &[u8]| Setup::new(&p.terms, j, &kems, &secret[j], &seeds.get("set-up", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).expect("a set-up").into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(&p.terms, round, &sent)).expect("a set-up");
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            let keys = all(ends).expect("a set-up");
            return (if p.groups { group_keys(m, &keys, seeds) } else { keys }, kems);
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// The caller's own record of the holders' keys.
pub fn record(p: &Profile, seeds: Seeds) -> Vec<Vec<u8>> {
    (0..p.terms.n).map(|j| setup::kem_key(&seeds.get("kem", j, 0))).collect()
}

/// Dealt pair keys under the digest of a list that stands for ML-KEM keys, and this list.
pub fn named(keys: Vec<Keys>) -> (Vec<Keys>, Vec<Vec<u8>>) {
    let kems: Vec<_> = (0..keys.len()).map(|j| vec![j as u8; 1568]).collect();
    let one = |k: &Keys| {
        let mut b = k.encode();
        let end = b.len() - 64;
        b[68..132].copy_from_slice(&setup::holders(&kems).unwrap());
        let sum = large_engine::hash::digest("large-engine/keys", &[&b[..end]]);
        b[end..].copy_from_slice(&sum);
        Keys::decode(&b).unwrap()
    };
    (keys.iter().map(one).collect(), kems)
}

/// The set-up of keys of three.
fn group_keys(m: &mut Meter, keys: &[Keys], seeds: Seeds) -> Vec<Keys> {
    let ids: Vec<usize> = (0..keys.len()).collect();
    let first = |j: usize, (), _: &[u8]| groups::Setup::new(&keys[j], &seeds.get("groups", j, 0));
    let mut moves = m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(moves).expect("a set-up").into_iter().unzip();
        let replies = m.coordinator(|| groups::relay(&keys[0].terms(), round, &sent)).expect("a set-up");
        if round == groups::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.finish(reply));
            return all(ends).expect("a set-up");
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, reply| s.step(reply));
    }
    unreachable!()
}

/// Shares from a dealer, who starts on one report from each holder of its record, all equal.
pub fn dealt(p: &Profile, holders: &[Vec<u8>], keys: &[Keys], seeds: Seeds) -> Vec<Share> {
    let reports: Vec<_> = keys.iter().map(|k| (k.name(), k.terms(), *k.holders())).collect();
    assert!(reports.len() == holders.len() && reports.iter().all(|x| *x == reports[0]));
    assert_eq!(Some(reports[0].2), setup::holders(holders));
    let (name, terms, _) = reports[0];
    let strings =
        (0..).find_map(|run| dealer::deal(p, &terms, &name, &seeds.get("deal", 0, run)).ok()).unwrap();
    let take = |(b, k): (&zeroize::Zeroizing<Vec<u8>>, &Keys)| {
        dealer::take((p, holders, k, &[3; 64]), &[], b, &seeds.get("own", k.me(), 0)).unwrap()
    };
    strings.iter().zip(keys).map(take).collect()
}

/// What a lying coordinator does to the replies of a round.
pub type Lie<'a> = &'a mut dyn FnMut(usize, &mut Vec<Vec<u8>>);

/// What a test does to each holder after its start.
pub type Change<'a> = &'a (dyn Fn(usize, &mut Keygen) + Sync);

/// The keys and the stored names that each holder passes at the end.
pub type End<'a> = &'a (dyn Fn(usize) -> (&'a Keys, &'a [[u8; 64]]) + Sync);

/// One key generation in the phase that the caller has begun. It gives the end of each holder, or the first refusal.
pub fn generate_with(
    m: &mut Meter,
    (p, holders, keys): (&Profile, &[Vec<u8>], &[Keys]),
    seeds: (Seeds, u64),
    play: (Change, Lie),
) -> Result<Vec<Result<Share, Silence<Abort>>>, Fail> {
    generate_to(m, (p, holders, keys), seeds, play, &|j| (&keys[j], &[]))
}

/// The same with other arguments at the end.
pub fn generate_to(
    m: &mut Meter,
    (p, holders, keys): (&Profile, &[Vec<u8>], &[Keys]),
    (seeds, run): (Seeds, u64),
    (change, lie): (Change, Lie),
    last: End,
) -> Result<Vec<Result<Share, Silence<Abort>>>, Fail> {
    let (ids, mut host): (Vec<usize>, _) =
        ((0..keys.len()).collect(), m.coordinator(|| Host::new(p, &keys[0].name())).unwrap());
    let first = |j: usize, (), _: &[u8]| {
        let (mut party, salt) = Keygen::new(p, holders, &keys[j], &seeds.get("keygen", j, run))?;
        change(j, &mut party);
        Ok((party, salt))
    };
    let (mut states, mut sent): (Vec<Keygen>, Vec<_>) =
        of(&ids, m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), first))?.into_iter().unzip();
    for round in 0.. {
        let mut replies = m.coordinator(|| host.round(&sent)).map_err(Fail::Coordinator)?;
        lie(round, &mut replies);
        let number = run << 16 | round as u64;
        if states[0].waits_for_end() {
            let end = |j: usize, s: Keygen, b: &[u8]| {
                s.finish(last(j).0, last(j).1, b, &seeds.get("own", j, number))
            };
            return Ok(m.deliver_by_value(&ids, states, To::Each(&replies), end));
        }
        let step = |j: usize, s: &mut Keygen, b: &[u8]| s.step(&keys[j], b, &seeds.get("keys", j, number));
        sent = of(&ids, m.round(&ids, &mut states, To::Each(&replies), step))?;
    }
    unreachable!()
}

/// A run of pair keys and key generation. A key that fails its test is made again, and all runs count toward the key.
pub fn made(m: &mut Meter, p: &Profile, seeds: Seeds) -> (Vec<Share>, Vec<Keys>) {
    made_with(m, p, seeds, &|_, _| {})
}

/// The same, where first changes each holder of the first run.
pub fn made_with(m: &mut Meter, p: &Profile, seeds: Seeds, first: Change) -> (Vec<Share>, Vec<Keys>) {
    let (keys, holders) = recorded(m, p, seeds);
    for run in 0..8 {
        let change: Change = if run == 0 { first } else { &|_, _| {} };
        match generate_with(m, (p, &holders, &keys), (seeds, run), (change, &mut |_, _| {})) {
            Ok(ends) => return (all(ends).expect("a key"), keys),
            Err(Fail::Party(_, Silence::Aborted(Abort::Test)) | Fail::Coordinator(Abort::Test)) => {}
            Err(why) => panic!("{why:?}"),
        }
    }
    panic!("no key")
}
