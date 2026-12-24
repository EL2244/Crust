//! A driver for batches through a coordinator that may lie, and readers of shared values.
#![allow(dead_code)]
pub mod covered;
#[cfg(all(feature = "firm", feature = "lab"))]
pub mod dead;
pub mod dots;
#[cfg(feature = "firm")]
pub mod firm;
pub mod large;
#[cfg(feature = "lab")]
pub mod moves;
pub mod programs;
#[cfg(all(feature = "firm", feature = "lab"))]
pub mod ran;
pub mod rings;
#[cfg(feature = "firm")]
pub mod rings_firm;
#[cfg(all(feature = "sealed", feature = "lab"))]
pub mod sealed;
pub mod short;
pub mod signer;
pub mod ties;

use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::fq::{self, F};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::{self, Keys, Long, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Parties, Plan, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::small::Small;
use seed_engine::{Abort, Set};

/// The caller's part of a program.
pub trait Play: Sync {
    fn plan(&self) -> &Plan;
    /// After a reply and before the next message.
    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort>;
}

pub const KID: Digest = [7; 64];

pub fn terms(n: usize, f: usize) -> Terms {
    Terms { n, f, holders: [3; 64], long: Long::Aes, slots: 1 }
}

pub fn dealt(terms: &Terms, seeds: Seeds) -> Vec<Keys> {
    keys::deal(terms, &[5; 64], &seeds.get("set-up", 0, 0)).unwrap()
}

/// Keys from the set-up among the holders, under the digest of their keys.
pub fn generated(m: &mut Meter, t: &Terms, seeds: Seeds) -> Vec<Keys> {
    let ids: Vec<_> = (0..t.n).collect();
    let lasting: Vec<[u8; 64]> = ids.iter().map(|&j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = lasting.iter().map(setup::kem_key).collect();
    let t = &Terms { holders: setup::holders(&kems).unwrap(), ..*t };
    m.begin(Phase::Keygen);
    let first = |j, (), _: &[u8]| Setup::new(t, j, &kems, &lasting[j], &seeds.get("fresh", j, 0));
    let mut next = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = all(next).expect("a step").into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(t, round, &sent)).expect("replies");
        if round == setup::ROUNDS {
            let ends = m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b));
            return all(ends).expect("keys");
        }
        next = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    unreachable!()
}

/// The first m holders prepare, and the next ones up to t are outsiders. The panels take the last preparers.
pub fn parties(f: usize, m: usize, t: usize) -> Parties {
    let last = |count: usize| ((1 << count) - 1) << (m - count);
    let (preparers, targets): (Set, Set) = ((1 << m) - 1, (1 << t) - 1);
    Parties {
        preparers,
        outsiders: targets & !preparers,
        wide: last(2 * f + 1),
        narrow: last(f + 1),
        folds: true,
    }
}

/// What a lying coordinator sees at a step (0 for Join, rounds + 1 for Verdict), and the replies that it may change.
/// Messages, replies and runs go by the rank of the target. A false reply uses no secret of an honest run.
pub struct Turn<'a> {
    pub step: usize,
    pub sent: &'a [Vec<u8>],
    pub replies: &'a mut [Vec<u8>],
    pub runs: &'a mut [Option<Run>],
}

impl Turn<'_> {
    pub fn run(&self, rank: usize) -> &Run {
        self.runs[rank].as_ref().unwrap()
    }
}

/// A move of a party on its own run.
pub type Hook<'a> = &'a (dyn Fn(usize, &mut Run) + Sync);

/// The moves of cheaters: one before the engine's own steps, one after them, and the coordinator's.
pub struct Moves<'a> {
    pub rules: u64,
    pub enter: Hook<'a>,
    pub alter: Option<Hook<'a>>,
    pub lie: &'a mut dyn FnMut(Turn),
}

/// The end of a batch, by the rank of the target.
pub struct End {
    pub ids: Vec<usize>,
    pub ends: Vec<Result<Digest, Abort>>,
    pub runs: Vec<Option<Run>>,
    pub relay: Relay,
    pub request: Request,
}

/// The salts of all targets, and the request.
pub fn ask(
    m: &mut Meter,
    keys: &[Keys],
    plan: &Plan,
    seeds: Seeds,
    batch: u64,
) -> Result<(Vec<Salt>, Request), Abort> {
    let (ids, p) = (plan.targets(), plan.parties());
    m.begin(Phase::Offline);
    let draw = |i: usize, (), _: &[u8]| {
        let salt = Salt::draw(&keys[i], &KID, &seeds.get("salt", i, batch));
        #[cfg(feature = "sealed")]
        let salt = match seed_engine::sealed::load(
            &keys[i].encode(),
            &mut seed_engine::sealed::Process::new(&[5; 64]),
        ) {
            Ok(mut own) => Salt::sealed(&mut own, &KID, &[0; 64], &seeds.get("salt", i, batch))?,
            Err(_) => salt,
        };
        let bytes = salt.bytes().to_vec();
        Ok::<_, Abort>((salt, bytes))
    };
    let drawn = all(m.round_by_value(&ids, vec![(); ids.len()], To::All(&[]), draw));
    let (salts, sent): (Vec<_>, Vec<_>) = drawn.map_err(|_| Abort::Order)?.into_iter().unzip();
    let listed: Option<Vec<Digest>> = sent.into_iter().map(|s| s.try_into().ok()).collect();
    let (preparers, outsiders, body) = (p.preparers, p.outsiders, b"test".to_vec());
    let salts_sent = listed.ok_or(Abort::Malformed)?;
    Ok((salts, Request { kid: KID, setup: keys[0].name, preparers, outsiders, body, salts: salts_sent }))
}

fn cause(why: Silence<Abort>) -> Abort {
    if let Silence::Aborted(e) = why { e } else { Abort::Order }
}

/// A target starts on the body that it expects and on no other, as the layer above the engine sees to.
fn start(
    keys: &Keys,
    salt: Salt,
    (m, body): (&[u8], &[u8]),
    plan: &Plan,
    rules: u64,
) -> Result<(Run, Vec<u8>), Abort> {
    let request = Request::decode(m)?;
    if request.body != body {
        return Err(Abort::Order);
    }
    #[cfg(feature = "lab")]
    if rules != 0 {
        return Run::start_without(keys, salt, &request, b"", plan.clone(), rules);
    }
    assert_eq!(rules, 0, "rules are left out under the feature lab");
    Run::start(keys, salt, &request, b"", plan.clone())
}

/// A batch on a request. It ends for all once a target stops before the last reply.
pub fn go(
    m: &mut Meter,
    keys: &[Keys],
    play: &dyn Play,
    salts: Vec<Salt>,
    request: Request,
    moves: Moves,
) -> End {
    let (plan, rules, enter, alter) = (play.plan(), moves.rules, moves.enter, moves.alter);
    let ids = plan.targets();
    let mut relay = Relay::new(plan.clone(), &request.name(b""));
    let bytes = request.encode();
    let first = |i: usize, s, b: &[u8]| start(&keys[i], s, (b, &request.body), plan, rules);
    let mut next = m.round_by_value(&ids, salts, To::All(&bytes), first);
    for step in 0.. {
        let (mut runs, mut sent, mut ends) = (Vec::new(), Vec::new(), Vec::new());
        for one in next {
            let (run, message, end) = match one {
                Ok((run, message)) => (Some(run), message, Err(Abort::Order)),
                Err(why) => (None, Vec::new(), Err(cause(why))),
            };
            runs.push(run);
            sent.push(message);
            ends.push(end);
        }
        let replies = m.coordinator(|| relay.round(&sent));
        let (Ok(mut replies), true) = (replies, runs.iter().all(Option::is_some)) else {
            return End { ids, ends, runs, relay, request };
        };
        (moves.lie)(Turn { step, sent: &sent, replies: &mut replies, runs: &mut runs });
        let runs: Vec<Run> = runs.into_iter().flatten().collect();
        if step == plan.rounds() + 1 {
            let last = |_, mut run: Run, b: &[u8]| Ok::<_, Abort>((run.finish(b), run));
            let done = m.deliver_by_value(&ids, runs, To::Each(&replies), last);
            let split = |d: Result<_, _>| d.map_or((Err(Abort::Order), None), |(end, run)| (end, Some(run)));
            let (ends, runs) = done.into_iter().map(split).unzip();
            return End { ids, ends, runs, relay, request };
        }
        next = m.round_by_value(&ids, runs, To::Each(&replies), |i, mut run, b| {
            run.take(&keys[i], b)?;
            play.before(i, &mut run)?;
            enter(i, &mut run);
            if let Some(alter) = alter {
                #[cfg(feature = "lab")]
                run.prepare_only()?;
                alter(i, &mut run);
            }
            let message = run.send(&keys[i])?;
            Ok((run, message))
        });
    }
    unreachable!()
}

/// A batch with fresh salts.
pub fn batch(m: &mut Meter, keys: &[Keys], play: &dyn Play, seeds: Seeds, number: u64, moves: Moves) -> End {
    let (salts, request) = ask(m, keys, play.plan(), seeds, number).expect("salts");
    go(m, keys, play, salts, request, moves)
}

/// A batch among honest parties, however it ends.
pub fn plain(m: &mut Meter, keys: &[Keys], play: &dyn Play, seeds: Seeds, number: u64) -> Result<End, Abort> {
    let (salts, request) = ask(m, keys, play.plan(), seeds, number)?;
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut |_| {} };
    Ok(go(m, keys, play, salts, request, moves))
}

/// An honest batch.
pub fn honest(
    m: &mut Meter,
    keys: &[Keys],
    play: &dyn Play,
    seeds: Seeds,
    number: u64,
) -> Result<End, Abort> {
    let end = plain(m, keys, play, seeds, number)?;
    match end.ends.iter().find_map(|e| e.err()) {
        Some(why) => Err(why),
        None => Ok(end),
    }
}

impl End {
    /// How many of these ranks passed.
    pub fn passed(&self, ranks: &[usize]) -> usize {
        ranks.iter().filter(|&&r| self.ends[r].is_ok()).count()
    }

    pub fn run(&self, j: usize) -> &Run {
        self.runs[self.ids.iter().position(|&i| i == j).unwrap()].as_ref().unwrap()
    }

    fn small(&self, n: usize) -> Small {
        Small::of(n)
    }

    /// The values of bits from the points of a set of f + 1 holders. It panics if a value is no bit.
    pub fn bits(&self, n: usize, w: Wire, from: Set) -> Vec<u64> {
        let (e, words) = (self.small(n), self.run(self.ids[0]).bits(w).len() / self.small(n).m);
        let mut planes = vec![0u64; e.m * words];
        for j in members(from) {
            let (points, mut column) = (self.run(j).bits(w), e.lagrange(from, j));
            for c in 0..e.m {
                for d in (0..e.m).filter(|d| column >> d & 1 == 1) {
                    (0..words).for_each(|i| planes[d * words + i] ^= points[c * words + i]);
                }
                column = e.double(column);
            }
        }
        ct::open_slice(&planes);
        assert!(planes[words..].iter().all(|&x| x == 0), "a value is no bit");
        planes[..words].to_vec()
    }

    pub fn residues(&self, w: Wire, from: Set) -> Vec<u32> {
        let mut out = vec![0; self.run(self.ids[0]).residues(w).len()];
        for j in members(from) {
            let (points, l) = (self.run(j).residues(w), fq::lagrange(from, j));
            (0..out.len()).for_each(|i| out[i] = ring::add(out[i], ring::mul(l, points[i])));
        }
        ct::open_slice(&out);
        out
    }

    pub fn k(&self, n: usize, w: Wire, from: Set) -> Vec<K> {
        let mut out = vec![K::ZERO; self.run(self.ids[0]).k(w).len()];
        for j in members(from) {
            let (points, l) = (self.run(j).k(w), K::embed(self.small(n), self.small(n).lagrange(from, j)));
            (0..out.len()).for_each(|i| out[i] = out[i].plus(&l.times(&points[i])));
        }
        ct::open_slice(&out);
        out
    }

    pub fn f(&self, w: Wire, from: Set) -> Vec<F> {
        let mut out = vec![F::ZERO; self.run(self.ids[0]).f(w).len()];
        for j in members(from) {
            let (points, l) = (self.run(j).f(w), fq::lagrange(from, j));
            (0..out.len()).for_each(|i| out[i] = out[i].plus(&points[i].scale(l)));
        }
        ct::open_slice(&out);
        out
    }
}

/// Bit i of some words.
pub fn bit(words: &[u64], i: usize) -> u32 {
    (words[i / 64] >> (i % 64)) as u32 & 1
}

/// Bit b of each value, as words.
pub fn plane(values: &[u32], b: usize) -> Vec<u64> {
    let mut out = vec![0u64; values.len().div_ceil(64)];
    (0..values.len()).for_each(|i| out[i / 64] |= ((values[i] >> b) as u64 & 1) << (i % 64));
    out
}

/// The numbers whose bits, lowest first, are the lanes of some planes.
pub fn numbers(planes: &[Vec<u64>], count: usize) -> Vec<u32> {
    (0..count).map(|i| planes.iter().enumerate().map(|(b, p)| bit(p, i) << b).fold(0, |s, x| s | x)).collect()
}
