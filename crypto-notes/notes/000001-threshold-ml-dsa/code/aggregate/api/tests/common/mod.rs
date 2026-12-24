//! Signers, lists and whole runs of each form, for the tests, the rows and the examples.
#![allow(dead_code, reason = "each user takes a part")]
pub mod objects;

use aggregate::*;
pub use aggregate_vectors::Text;
use core::num::{NonZeroU64, NonZeroUsize};
use harness::stock::Signer;
use std::time::Instant;

pub const ANY: Need = Need::AtLeast(NonZeroU64::MIN);

/// A pure message under the context of the cases.
pub fn text(body: &[u8]) -> Text {
    Text { form: "pure".into(), ctx: b"cases".to_vec(), body: body.to_vec() }
}
pub fn message(t: &Text) -> Message {
    Message::new(&t.ctx, &t.body).unwrap()
}

pub fn threads() -> NonZeroUsize {
    let given = std::env::var("METER_THREADS").ok().and_then(|x| x.parse().ok());
    given.unwrap_or_else(|| std::thread::available_parallelism().unwrap())
}
/// f(0), f(1), ... on all threads.
pub fn spread<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (t, f) = (threads().get(), &f);
    std::thread::scope(|s| {
        let part = |k: usize| move || (k * n / t..(k + 1) * n / t).map(f).collect::<Vec<T>>();
        let start = |k| std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, part(k)).unwrap();
        let parts: Vec<_> = (0..t).map(start).collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    })
}
pub struct Threads;
impl Runner for Threads {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        spread(jobs, f);
    }
}
/// The value of a call, and its time in seconds.
pub fn timed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let start = Instant::now();
    (f(), start.elapsed().as_secs_f64())
}

pub fn signers(seed: u64, n: usize) -> Vec<Signer> {
    spread(n, |i| aggregate_vectors::signer(seed, i))
}
pub fn list(signers: &[Signer]) -> Vec<(PublicKey, NonZeroU64)> {
    let key = |s: &Signer| PublicKey::new(s.public_key()[..].try_into().unwrap());
    signers.iter().map(|s| (key(s), NonZeroU64::MIN)).collect()
}
pub fn drawn() -> Salt {
    Salt::Drawn(core::array::from_fn(|i| i as u8))
}
/// t indices spread over n.
pub fn indices(t: usize, n: usize) -> Vec<usize> {
    (0..t).map(|j| j * n / t).collect()
}
/// The indices cut into groups that one inner proof takes: within a shard, and at most 'most' long.
pub fn groups(indices: &[usize], shard: usize, most: usize) -> Vec<Vec<usize>> {
    let shards = indices.chunk_by(|a, b| a / shard == b / shard);
    shards
        .flat_map(|own| own.chunks(own.len().div_ceil(own.len().div_ceil(most))).map(<[usize]>::to_vec))
        .collect()
}

/// What a whole run gives: bytes, and times in seconds.
#[derive(Default)]
pub struct Run {
    pub header: Vec<u8>,
    pub id: Vec<u8>,
    pub inner: Vec<Vec<u8>>,
    /// The aggregates under the small and the fast set.
    pub aggregates: [Vec<u8>; 2],
    pub register: f64,
    /// The set-up of the prover and of the aggregator.
    pub set_up: (f64, f64),
    /// The longest time of one inner proof, and of its check.
    pub prove_inner: f64,
    pub check_inner: f64,
    /// Wraps and joins of the tree, one after another.
    pub middle: f64,
    /// The longest join, and the bytes of the longest middle proof.
    pub join: (f64, usize),
    pub aggregate: [f64; 2],
}

/// Registers, signs and proves the inner proofs of a form with registered keys, and gives the header.
macro_rules! inner_part {
    ($form:ident, $run:ident, $signers:ident, $groups:ident, $body:ident) => {{
        let listed = list($signers);
        let (keys, time) = timed(|| $form::register(&listed, drawn(), &Threads).unwrap());
        drop(listed);
        let h = keys.header().clone();
        ($run.register, $run.header, $run.id) = (time, h.to_bytes(), h.id().to_bytes().to_vec());
        let (mut prover, time) = timed(|| $form::Prover::new(&keys, threads()).unwrap());
        $run.set_up.0 = time;
        for group in $groups {
            let checked = spread(group.len(), |j| {
                let (i, body) = (group[j], $body(group[j]));
                let sig = $signers[i].sign(&body.ctx, &body.body);
                $form::check_signature(&keys, &message(&body), i as u32, &sig).unwrap()
            });
            let (proof, time) = timed(|| prover.prove_inner(&checked).unwrap());
            $run.prove_inner = $run.prove_inner.max(time);
            $run.inner.push(proof)
        }
        h
    }};
}
macro_rules! two_layer_run {
    ($name:ident, $form:ident) => {
        /// A whole run: each group gives an inner proof, and index i signs body(i).
        pub fn $name(
            signers: &[Signer],
            groups: &[Vec<usize>],
            body: &(dyn Fn(usize) -> Text + Sync),
        ) -> Run {
            let mut run = Run::default();
            let h = inner_part!($form, run, signers, groups, body);
            let (aggregator, time) = timed(|| $form::Aggregator::new(&h, threads()).unwrap());
            run.set_up.1 = time;
            let pairs = pair_list(&groups.concat(), body);
            let check = |b: &Vec<u8>| timed(|| aggregator.check_inner(&pairs, b).unwrap());
            let checked: Vec<_> = run.inner.iter().map(check).collect();
            run.check_inner = checked.iter().map(|x| x.1).fold(0.0, f64::max);
            let named: Vec<_> = checked.iter().map(|x| (&x.0, 0)).collect();
            for (k, set) in [$form::ParameterSet::Small, $form::ParameterSet::Fast].into_iter().enumerate() {
                (run.aggregates[k], run.aggregate[k]) = timed(|| aggregator.aggregate(&named, set).unwrap())
            }
            run
        }
    };
}
two_layer_run!(run_two_layer, two_layer);
two_layer_run!(run_ring, ring);

pub fn pair_list(indices: &[usize], body: &dyn Fn(usize) -> Text) -> PairList {
    PairList::new(indices.iter().map(|&i| (i as u32, message(&body(i))))).unwrap()
}

/// A whole run near category 3, on one inner proof.
pub fn run_level3(signers: &[Signer], group: &[usize], text: &Text) -> Run {
    let (mut run, groups, body) = (Run::default(), &[group.to_vec()], |_| text.clone());
    let h = inner_part!(level3, run, signers, groups, body);
    let (aggregator, time) = timed(|| level3::Aggregator::new(&h, threads()).unwrap());
    run.set_up.1 = time;
    let (inner, time) = timed(|| aggregator.check_inner(&message(text), &run.inner[0]).unwrap());
    run.check_inner = time;
    for (k, set) in [level3::ParameterSet::Small, level3::ParameterSet::Fast].into_iter().enumerate() {
        (run.aggregates[k], run.aggregate[k]) = timed(|| aggregator.aggregate(&inner, set).unwrap())
    }
    run
}

/// A whole run of the tree: each inner proof is wrapped, and neighbours are joined until 'left' remain.
pub fn run_tree(signers: &[Signer], groups: &[Vec<usize>], text: &Text, left: usize) -> Run {
    let (mut run, body, m) = (Run::default(), |_| text.clone(), message(text));
    let h = inner_part!(tree, run, signers, groups, body);
    let (aggregator, time) = timed(|| tree::Aggregator::new(&h, threads()).unwrap());
    run.set_up.1 = time;
    let start = Instant::now();
    let middle = |b: Vec<u8>| aggregator.check_middle(&m, &b).unwrap();
    let wrap = |b: &Vec<u8>| middle(aggregator.wrap(&aggregator.check_inner(&m, b).unwrap()).unwrap());
    let mut level: Vec<_> = run.inner.iter().map(wrap).collect();
    for height in 0.. {
        if level.len() <= left {
            break;
        }
        // A tuple counts at most 6,048 signers, so the joins of the second level cross the two tuples.
        let order = if height == 1 { tree::Order::Crossed } else { tree::Order::Straight };
        let join = |pair: &[tree::MiddleProof]| match pair {
            [x, y] => {
                let (bytes, time) = timed(|| aggregator.join(x, y, order).unwrap());
                run.join = (run.join.0.max(time), run.join.1.max(bytes.len()));
                middle(bytes)
            }
            _ => pair[0].clone(),
        };
        level = level.chunks(2).map(join).collect()
    }
    run.middle = start.elapsed().as_secs_f64();
    for (k, set) in [tree::ParameterSet::Small, tree::ParameterSet::Fast].into_iter().enumerate() {
        let all: Vec<_> = level.iter().collect();
        (run.aggregates[k], run.aggregate[k]) = timed(|| aggregator.aggregate(&all, set).unwrap())
    }
    run
}

/// The entries of a run for unregistered keys: signer i signs body(i).
pub fn entries(signers: &[Signer], body: impl Fn(usize) -> Text) -> Vec<(any_keys::Key, any_keys::Message)> {
    let entry = |(i, s): (usize, &Signer)| {
        (
            any_keys::Key::new(&s.public_key()).unwrap(),
            any_keys::Message::new(&body(i).ctx, &body(i).body).unwrap(),
        )
    };
    signers.iter().enumerate().map(entry).collect()
}
/// A whole run for unregistered keys, on inner proofs of 2^nu slots.
pub fn run_any(signers: &[Signer], nu: usize, proofs: usize, body: impl Fn(usize) -> Text + Sync) -> Run {
    use any_keys::{Aggregator, ParameterSet, Prover, Signed};
    let (mut run, held) = (Run::default(), entries(signers, &body));
    let keys: Vec<[u8; 1952]> = signers.iter().map(|s| s.public_key().try_into().unwrap()).collect();
    let sigs: Vec<[u8; 3309]> =
        spread(keys.len(), |i| signers[i].sign(&body(i).ctx, &body(i).body).try_into().unwrap());
    let (prover, first) = timed(|| Prover::new(nu, threads()).unwrap());
    let (aggregator, second) = timed(|| Aggregator::new(threads()).unwrap());
    run.set_up = (first, second);
    let (all, mut checked): (Vec<usize>, _) = ((0..keys.len()).collect(), Vec::new());
    for group in all.chunks(keys.len().div_ceil(proofs)) {
        let signed: Vec<_> =
            group.iter().map(|&i| Signed { pk: &keys[i], message: &held[i].1, sig: &sigs[i] }).collect();
        let (proof, time) = timed(|| prover.prove_inner(&signed).unwrap());
        let own: Vec<_> = group.iter().map(|&i| (&held[i].0, &held[i].1)).collect();
        let (inner, check) = timed(|| aggregator.check_inner(&own, &proof).unwrap());
        (run.prove_inner, run.check_inner) = (run.prove_inner.max(time), run.check_inner.max(check));
        run.inner.push(proof);
        checked.push(inner)
    }
    for (k, set) in [ParameterSet::Small, ParameterSet::Fast].into_iter().enumerate() {
        let all: Vec<_> = checked.iter().collect();
        (run.aggregates[k], run.aggregate[k]) = timed(|| aggregator.aggregate(&all, set).unwrap())
    }
    run
}
