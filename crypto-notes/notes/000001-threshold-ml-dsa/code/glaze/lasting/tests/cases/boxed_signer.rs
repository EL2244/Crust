//! A pool and a call among five signers, with signer 0 under the watch.
use super::boxes::Sizes;
use super::common::host::{Ask, Host, Refused};
use super::common::play::{self, Play};
use super::own::check::Tested;
use super::own::coordinator::{Block, Pool, commit_request};
use super::own::sign::Signer;
use glaze_joined::form::Form as Kind;
use std::hint::black_box;

/// One call at all hosts in turn, with host 0 under the watch.
fn each(p: &mut Play, call: impl Fn(usize, &mut Host) -> Result<Vec<u8>, Refused>) -> Vec<Vec<u8>> {
    let mut out = vec![sizes().clean(|| call(0, &mut p.hosts[0]))];
    out.extend((1..5).map(|i| call(i, &mut p.hosts[i])));
    out.into_iter().map(|x| x.expect("an honest step")).collect()
}

fn ask(p: &mut Play, ask: Ask, requests: &[Vec<u8>]) -> Vec<Vec<u8>> {
    each(p, |i, h| h.block(ask, &requests[i % requests.len()], &[7; 32]))
}

/// The sizes on a pool of two blocks.
fn sizes() -> Sizes {
    let (boxes, block) = Signer::sizes();
    Sizes([boxes, vec![2 * block]].concat(), vec![size_of::<Tested>()])
}

/// A pool and a call on its first block, up to the step after which signer 0 ends.
fn run(kind: Kind, last: usize) {
    let mut p = Play::new(kind, 5, 1, 2, 1);
    let (mut left, request, (hub, task)) = (last, p.request.clone(), Pool::new(&p.request));
    let mut ends = |p: &mut Play| {
        left -= 1;
        if left == 0 {
            sizes().clean(|| p.hosts[0].signer.end());
        }
        left == 0
    };
    (p.messages, p.hub) = (each(&mut p, |_, h| h.start(&request, &task, &[9; 64])), hub);
    if ends(&mut p) {
        return;
    }
    for _ in 0..request.rounds() {
        let replies = p.close();
        p.messages = each(&mut p, |i, h| h.round(&replies[i]));
    }
    let parts = p.parts();
    let cells = ask(&mut p, Ask::Commit, &[commit_request(&parts.1, 0)]);
    if ends(&mut p) {
        return;
    }
    let mut block = Block::new(&parts.0, &parts.1, 0, &cells).expect("cells");
    p.approve(b"m");
    assert!(block.take_seeds(b"m", &ask(&mut p, Ask::Reveal, &[block.reveal_request()])));
    let request = block.score_request(vec![block.steer(0)]);
    assert!(block.take_scores(&ask(&mut p, Ask::Score, &[request])));
    let k = block.call(&p.hub).expect("an attempt in the window");
    let replies = ask(&mut p, Ask::Prove, &[block.prove_request(k, 0)]);
    if ends(&mut p) {
        return;
    }
    let request = block.weigh_request(&p.hub, &replies).expect("a request");
    let mut replies = ask(&mut p, Ask::Weigh, &[request]);
    if ends(&mut p) {
        return;
    }
    if p.tossed() {
        replies = ask(&mut p, Ask::Open, &[block.open_request(&replies).expect("a request")]);
    }
    let requests = block.answer_requests(&p.hub, &replies).expect("requests");
    ask(&mut p, Ask::Answer, &requests);
    assert!(ends(&mut p));
}

#[test]
fn a_signer_leaves_no_block_of_state() {
    (1..=5).for_each(|last| [Kind::PLAIN, Kind::TOSSED].into_iter().for_each(|kind| run(kind, last)));
}

/// Forms a value on the painted stack, and frees it from a box.
fn boxed<T>(make: impl FnOnce() -> T) {
    Sizes(Vec::new(), Vec::new()).clean(|| {
        let mut value = make();
        black_box(&mut value);
        drop(black_box(Box::new(value)));
    });
}

#[test]
fn a_new_signer_takes_along_no_run_of_the_stack() {
    let (group, mut keys) = play::keys(Kind::PLAIN, 5, 1, true);
    let key = keys.remove(0);
    boxed(|| Signer::new(group.clone(), key));
}

#[test]
fn a_new_host_takes_along_no_run_of_the_stack() {
    let (group, mut hosts) = play::hosts(Kind::PLAIN, 5, 1, true);
    let Host { disk, signer, .. } = hosts.remove(0);
    let key = signer.into_key();
    boxed(|| Host::load(disk, group.clone(), key).expect("a store loads"));
}
