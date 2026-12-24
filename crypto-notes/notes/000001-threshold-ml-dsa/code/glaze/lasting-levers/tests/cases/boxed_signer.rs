//! A pool and a call among five signers, with signer 0 under the watch.
use super::boxes::Sizes;
use super::common::host::{Ask, Host, Refused};
use super::common::play::{self, Play};
use super::own::check::Tested;
use super::own::coordinator::{Block, Pool, commit_request};
use super::own::program::{Program, Record};
use super::own::session::Session;
use super::own::sign::Signer;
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

/// The sizes on a pool of three blocks.
fn sizes() -> Sizes {
    let ((boxes, block), ready) = (Signer::sizes(), size_of::<Option<(Record, [u8; 64])>>());
    let bare = vec![size_of::<Tested>(), 3 * size_of::<Option<Program>>(), 5 * Session::place()];
    Sizes([boxes, vec![3 * block, 3 * ready]].concat(), bare)
}

/// A pool and a call on its first block, up to the step after which signer 0 ends.
fn run(last: usize) {
    let mut p = Play::new(5, 1, 3, 1);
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
    while !p.hub.over() {
        let replies = p.worded(true);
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
    let replies = ask(&mut p, Ask::Weigh, &[request]);
    if ends(&mut p) {
        return;
    }
    let requests = block.answer_requests(&replies).expect("requests");
    ask(&mut p, Ask::Answer, &requests);
    assert!(ends(&mut p));
}

#[test]
fn a_signer_leaves_no_block_of_state() {
    (1..=5).for_each(run);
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
    let (group, mut keys) = play::keys(5, 1, true);
    let key = keys.remove(0);
    boxed(|| Signer::new(group.clone(), key));
}

#[test]
fn a_new_host_takes_along_no_run_of_the_stack() {
    let (group, mut hosts) = play::hosts(5, 1, true);
    let Host { disk, signer, .. } = hosts.remove(0);
    let key = signer.into_key();
    boxed(|| Host::load(disk, group.clone(), key).expect("a store loads"));
}
