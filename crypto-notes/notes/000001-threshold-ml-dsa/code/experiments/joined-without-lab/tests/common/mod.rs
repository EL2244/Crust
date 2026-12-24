//! Pools on the lattice engine and signing, by the calls of the build with no feature for tests.
#[path = "../../../../glaze/joined/tests/common/keys.rs"]
pub mod keys;

use glaze_groups::class::Class;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Pass};
use glaze_joined::bound::coordinator::Trunk;
use glaze_joined::coordinator::{Block, commit_request};
use glaze_joined::keys::{Group, Key};
use glaze_joined::pool::{Family, Pool, Public, Ready, Request};
use glaze_joined::sign::{Abort, Approval, Signer};
use glaze_joined::wire::HEAD;
use glaze_joined::{bound, form};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::error::Abort as Ended;
use moulin_mpc::session::Step;
use std::cell::Cell;
use std::sync::Arc;

const MESSAGE: &[u8] = b"m";

thread_local! {
    /// A running digest of the messages that the parties of a run have sent.
    static SENT: Cell<[u8; 32]> = const { Cell::new([0; 32]) };
}

fn note(messages: &[Vec<u8>]) {
    messages.iter().for_each(|m| SENT.set(harness::vectors::digest(&[&SENT.get()[..], m].concat())));
}

/// Stops if a feature for tests is on. Only a build with the features of the tests of glaze-joined writes the files.
pub fn alone() {
    let on = joined_without_lab::features();
    if std::env::var_os("WRITE_VECTORS").is_some() {
        let needed = ["glaze-joined/lab", "moulin-mpc/insecure-engine", "moulin-mpc/testing"];
        assert!(needed.iter().all(|x| on.contains(x)), "write the files with {needed:?} on");
    } else {
        assert!(on.is_empty(), "run this crate alone, since another one turns on {on:?}");
    }
}

/// One step at all parties, side by side.
pub fn each<P: Send, T: Send>(parties: &mut [P], step: impl Fn(usize, &mut P) -> T + Sync) -> Vec<T> {
    std::thread::scope(|scope| {
        let step = &step;
        let start = |(i, p)| {
            let thread = std::thread::Builder::new().stack_size(1 << 24);
            thread.spawn_scoped(scope, move || step(i, p)).expect("a thread")
        };
        let running = Vec::from_iter(parties.iter_mut().enumerate().map(start));
        running.into_iter().map(|t| t.join().expect("a party ends")).collect()
    })
}

fn all<T, E>(replies: Vec<Result<T, E>>) -> Result<Vec<T>, E> {
    replies.into_iter().collect()
}

fn honest(replies: Vec<Result<Vec<u8>, Abort>>) -> Vec<Vec<u8>> {
    let replies = all(replies).expect("an honest step");
    note(&replies);
    replies
}

/// The bytes of one call.
fn fresh<const N: usize>(count: u64, block: usize, step: usize, place: usize) -> [u8; N] {
    harness::seed::fixed("joined-without-lab", count << 24 | (block << 16 | step << 8 | place) as u64)
}

/// The same bytes with one bit changed.
pub fn flip(x: &[u8], at: usize) -> Vec<u8> {
    let mut out = x.to_vec();
    out[at] ^= 1;
    out
}

/// The passes of all jobs of all parties, or None if one fails.
pub fn passes(class: &Class, deal: &Deal) -> Option<Vec<Pass>> {
    let check = |i: usize, _: &mut ()| {
        let table = deal.table(i).ok()?;
        rests::jobs(class, i, 1).into_iter().map(|job| table.check(job).ok()).collect::<Option<Vec<_>>>()
    };
    Some(each(&mut vec![(); class.n()], check).into_iter().collect::<Option<Vec<_>>>()?.concat())
}

/// At the first call of a run, the last byte of the request for Answer to the first signer is changed. That signer
/// refuses, and the others answer. A later call gives the responses.
fn answers<S: Send>(
    signers: &mut [S],
    mut asks: Vec<Vec<u8>>,
    spoiled: &mut bool,
    answer: impl Fn(&mut S, &[u8]) -> Result<Vec<u8>, Abort> + Sync,
) -> Option<Vec<Vec<u8>>> {
    let spoil = !std::mem::replace(spoiled, true);
    if spoil {
        asks[0] = flip(&asks[0], asks[0].len() - 1);
    }
    let mut replies = each(signers, |p, s| answer(s, &asks[p]));
    if spoil {
        assert_eq!(replies.remove(0), Err(Abort::Proof));
    }
    (!spoil).then_some(honest(replies))
}

#[allow(clippy::vec_box)]
fn pool(crs: &Crs, keys: &[Key], ask: &Request, count: u64) -> Result<(Vec<Box<Ready>>, Public), Ended> {
    watched(crs, keys, ask, (count, &|p| fresh(count, 0, 0, p)), &mut |_, sent, _| note(sent))
}

/// The count of a start, and the bytes of each place.
type Start<'a> = (u64, &'a (dyn Fn(usize) -> [u8; 64] + Sync));
/// A call that reads the messages of a round and may change the replies. Round 0 holds the nonces.
type Watch<'a> = &'a mut dyn FnMut(usize, &[Vec<u8>], &mut [Vec<u8>]);

#[allow(clippy::vec_box)]
fn watched(
    crs: &Crs,
    keys: &[Key],
    ask: &Request,
    (count, bytes): Start,
    watch: Watch,
) -> Result<(Vec<Box<Ready>>, Public), Ended> {
    let (mut hub, task) = Pool::<Lattice>::coordinator(ask)?;
    let start = |p, k: &mut &Key| Pool::<Lattice>::party(crs, k, ask, &task, count, &bytes(p));
    let (mut parties, mut sent): (Vec<_>, Vec<_>) =
        all(each(&mut Vec::from_iter(keys), start))?.into_iter().unzip();
    for round in 0.. {
        (0..keys.len()).try_for_each(|p| hub.take(p, &sent[p]))?;
        let turn = hub.close(crs)?;
        let mut replies = Vec::from_iter((0..keys.len()).map(|p| turn.replies.to(p)));
        watch(round, &sent, &mut replies);
        let steps = all(each(&mut parties, |p, party| party.round(crs, &replies[p])))?.into_iter();
        if let Some(public) = turn.done {
            let ready = |x| if let Step::Done(ready) = x { Some(ready) } else { None };
            return Ok((steps.filter_map(ready).collect(), public));
        }
        sent = steps.filter_map(|x| if let Step::Send(m) = x { Some(m) } else { None }).collect();
    }
    unreachable!()
}

/// The name of the pool of one block in the vectors, and the secrets of its toss, which are sent in round 11.
pub fn tossed(group: &Group, keys: &[Key]) -> ([u8; 64], Vec<u8>) {
    let (ask, mut crs, mut secrets) = (Request::new(group, &keys[0].set, 1), Crs::new(), Vec::new());
    ask.expand(&mut crs).expect("a layout");
    let bytes = |p| harness::seed::Seeds::Fixed("glaze-joined/vectors").get("pool", p, 3);
    let mut keep = |round, sent: &[Vec<u8>], _: &mut [Vec<u8>]| {
        secrets.extend(sent.iter().filter(|_| round == 11).flatten())
    };
    let sid = watched(&crs, keys, &ask, (3, &bytes), &mut keep).expect("a pool").1.sid;
    (sid, secrets)
}

/// How a pool of one block ends if one byte of the reply to the second party changes in this round.
pub fn spoiled(group: &Group, keys: &[Key], round: usize, at: usize) -> Option<Ended> {
    let (ask, mut crs) = (Request::new(group, &keys[0].set, 1), Crs::new());
    ask.expand(&mut crs).expect("a layout");
    let mut change = |now, _: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        if now == round {
            replies[1][at] ^= 1;
        }
    };
    watched(&crs, keys, &ask, (0, &|p| fresh(9, 0, 0, p)), &mut change).err()
}

/// A signature in the plain or the tossed form, which the stock verifiers accept. Each block also meets a Commit on
/// bytes of zeros and an approval for another key. It gives the digest of all messages and the signature.
pub fn signs(group: Group, mut keys: Vec<Key>, family: Family, blocks: usize) -> [u8; 32] {
    let (group, set, mut spoiled) = (Arc::new(group), keys[0].set.clone(), false);
    let (ask, mut crs) = (Request::of(&group, &set, blocks, family), Crs::new());
    ask.expand(&mut crs).expect("a layout");
    // An honest session of the engine can end early by chance.
    for count in 0..4 {
        let Ok((ready, public)) = pool(&crs, &keys, &ask, count) else { continue };
        let mut signers = Vec::from_iter(keys.into_iter().map(|k| Signer::new(group.clone(), k)));
        signers.iter_mut().zip(ready).for_each(|(s, r)| s.take(r).expect("the pool fits"));
        for b in 0..blocks {
            let m = commit_request(&public, b);
            assert_eq!(signers[1].commit(&m, &[0; 32]), Err(Abort::Bytes));
            let cells = honest(each(&mut signers, |p, s| s.commit(&m, &fresh(count, b, 1, p))));
            let mut block = Block::new(&group, &public, b, &cells).expect("sums");
            let (m, approval) = (block.reveal_request(), |key| Approval { key, set: &set, message: MESSAGE });
            assert_eq!(signers[1].reveal(&m, &approval(&[0; 64])), Err(Abort::Key));
            let seeds = honest(each(&mut signers, |_, s| s.reveal(&m, &approval(&group.digest))));
            assert!(block.take_seeds(MESSAGE, &seeds));
            let m = block.score_request((0..group.row.core.per_block).map(|k| block.steer(k)).collect());
            let scores = honest(each(&mut signers, |p, s| s.score(&m, &fresh(count, b, 2, p))));
            assert!(block.take_scores(&scores));
            let Some(k) = block.call() else {
                signers.iter_mut().for_each(|s| s.retire(b).expect("a block"));
                continue;
            };
            let m = block.prove_request(k);
            let asks = if group.row.form.tossed() {
                let strings = honest(each(&mut signers, |p, s| s.fix(&m, &fresh(count, b, 3, p))));
                let m = block.call_request(&strings).expect("a request");
                let m =
                    block.open_request(&honest(each(&mut signers, |_, s| s.call(&m)))).expect("a request");
                block.opened_requests(&honest(each(&mut signers, |_, s| s.open(&m))))
            } else {
                block.answer_requests(&honest(each(&mut signers, |p, s| s.prove(&m, &fresh(count, b, 3, p)))))
            };
            let responses = answers(&mut signers, asks.expect("requests"), &mut spoiled, Signer::answer);
            if let Some(signature) = responses.and_then(|x| block.combine(k, &x)) {
                harness::stock::assert_verifies(&group.public.pk, &[], MESSAGE, &signature);
                note(&[signature]);
                return SENT.take();
            }
        }
        keys = signers.into_iter().map(Signer::into_key).collect();
    }
    panic!("no signature");
}

type Gated = (Vec<bound::pool::Ready>, bound::coordinator::Public);

fn gated_pool(crs: &Crs, keys: &[Key], ask: &Request, count: u64) -> Result<Gated, Ended> {
    use bound::pool::{Party, Step};
    let (mut trunk, task) = Trunk::<Lattice>::new(ask)?;
    let open =
        |p, k: &mut &Key| Party::<Lattice>::open(k, ask, &task, &[5; 32], count, &fresh(count, 0, 0, p));
    let (mut parties, strings): (Vec<_>, Vec<_>) =
        all(each(&mut Vec::from_iter(keys), open))?.into_iter().unzip();
    note(&strings);
    let (mut asks, mut done, mut first) = (vec![trunk.strings(&strings)?; keys.len()], None, true);
    loop {
        let gates = all(each(&mut parties, |p, party| party.take(&asks[p])))?;
        note(&gates);
        let sums = trunk.gates(&gates)?;
        let step = |p: usize, party: &mut Party<Lattice>| match first {
            true => party.start(crs, &keys[p], &sums[p]).map(Step::Send),
            false => party.pass(crs, &sums[p]),
        };
        let steps = all(each(&mut parties, step))?;
        if let Some(public) = done {
            let ready = |x| if let Step::Done(ready) = x { Some(ready) } else { None };
            return Ok((steps.into_iter().filter_map(ready).collect(), public));
        }
        for (p, step) in steps.iter().enumerate() {
            let Step::Send(m) = step else { return Err(Ended::OutOfTurn) };
            note(std::slice::from_ref(m));
            trunk.take(p, m)?;
        }
        let turn = trunk.close(crs)?;
        (asks, first) = ((0..keys.len()).map(|p| turn.to(p)).collect(), false);
        done = turn.done;
    }
}

/// The same in the bound or the late form. Each block also meets false gates at Score.
pub fn signs_behind_gates(group: Group, mut keys: Vec<Key>, blocks: usize) -> [u8; 32] {
    use bound::coordinator::Block;
    use bound::sign::Signer;
    assert!([form::BOUND, form::LATE].contains(&group.row.form.kind));
    let (group, set, mut spoiled) = (Arc::new(group), keys[0].set.clone(), false);
    let (ask, mut crs) = (Request::new(&group, &set, blocks), Crs::new());
    ask.expand(&mut crs).expect("a layout");
    for count in 0..4 {
        let Ok((ready, public)) = gated_pool(&crs, &keys, &ask, count) else { continue };
        let mut signers = Vec::from_iter(keys.into_iter().map(|k| Signer::new(group.clone(), k)));
        signers.iter_mut().zip(ready).for_each(|(s, r)| s.take(r).expect("the pool fits"));
        for b in 0..blocks {
            let m = commit_request(&public.plain, b);
            let cells = honest(each(&mut signers, |p, s| s.commit(&m, &fresh(count, b, 1, p))));
            let mut block = Block::new(&group, &public, b, &cells).expect("sums");
            let m = block.reveal_request();
            let approval = Approval { key: &group.digest, set: &set, message: MESSAGE };
            assert!(block.take_seeds(MESSAGE, &honest(each(&mut signers, |_, s| s.reveal(&m, &approval)))));
            let m = block.score_requests((0..group.row.core.per_block).map(|k| block.steer(k)).collect());
            assert_eq!(signers[1].score(&flip(&m[1], HEAD)), Err(Abort::Gates));
            assert!(block.take_scores(&honest(each(&mut signers, |p, s| s.score(&m[p])))));
            let Some(k) = block.call() else {
                signers.iter_mut().for_each(|s| s.retire(b).expect("a block"));
                continue;
            };
            let m = block.prove_requests(k);
            let asks = block.answer_requests(&honest(each(&mut signers, |p, s| s.prove(&m[p]))));
            let responses = answers(&mut signers, asks.expect("requests"), &mut spoiled, Signer::answer);
            if let Some(signature) = responses.and_then(|x| block.combine(k, &x)) {
                harness::stock::assert_verifies(&group.public.pk, &[], MESSAGE, &signature);
                note(&[signature]);
                return SENT.take();
            }
        }
        keys = signers.into_iter().map(Signer::into_key).collect();
    }
    panic!("no signature");
}
