//! Wipes that come before a drop. A session wipes the bytes of its draws, its copy of the pair keys and the seed of the
//! key block, and Commit wipes each direction: the tests look for them in the blocks of the heap that the signer still
//! holds. A refused call wipes what its block kept.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use common::run::Desk;
use glaze::draw::Draw;
use glaze_joined::coordinator::{Block, commit_request};
use glaze_joined::form::Form;
use glaze_joined::pool::{Pool, Request};
use glaze_joined::sign::{Abort, Signer};
use glaze_joined::wire::HEAD;
use glaze_joined::{blocks, toss};
use glaze_proof::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::session::Step;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static BUSY: Cell<bool> = const { Cell::new(false) };
    static HELD: RefCell<BTreeMap<usize, usize>> = const { RefCell::new(BTreeMap::new()) };
}

/// An allocator that lists the blocks that watched work takes, until they are freed.
struct List;

/// Changes the list, unless the call comes from the list itself.
fn note(change: impl FnOnce(&mut BTreeMap<usize, usize>) -> Option<usize>) {
    if BUSY.try_with(|busy| busy.replace(true)) == Ok(false) {
        let _ = HELD.try_with(|held| change(&mut held.borrow_mut()));
        BUSY.set(false);
    }
}

unsafe impl GlobalAlloc for List {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if ON.try_with(Cell::get) == Ok(true) {
            note(|held| held.insert(block as usize, layout.size()));
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        note(|held| held.remove(&(block as usize)));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static LIST: List = List;

fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// Whether a listed block holds these bytes. It reads bytes that may be unset, which lies outside the language's rules.
fn held(secret: &[u8]) -> bool {
    let holds = |(&at, &size): (&usize, &usize)| {
        unsafe { std::slice::from_raw_parts(at as *const u8, size) }
            .windows(secret.len())
            .any(|w| w == secret)
    };
    HELD.with_borrow(|blocks| blocks.iter().any(holds))
}

/// Signer 0 sends its message number r at step r. The numbers name the steps at which the signer draws, lists and links.
fn wipes_at(form: Form, [draws, lists, links]: [usize; 3]) {
    let (mut group, mut keys) = common::pool::cut(&[0, 1], 2, 4, 2, 128);
    group.row.form = form;
    keys.iter_mut().for_each(|k| k.form = form);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let run = |look: &mut dyn FnMut()| {
        let (mut coordinator, task) = Pool::<Plain>::coordinator(&request).expect("a task");
        let start = |i: usize| Pool::<Plain>::party(&crs, &keys[i], &request, &task, 0, &[5; 64]);
        let started = [watched(|| start(0)), start(1)].map(|s| s.expect("a start"));
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = started.into_iter().unzip();
        loop {
            look();
            (0..2).for_each(|i| coordinator.take(i, &messages[i]).expect("a message"));
            let turn = coordinator.close(&crs).expect("a turn");
            let replies = [turn.replies.to(0), turn.replies.to(1)];
            let first = watched(|| parties[0].round(&crs, &replies[0]));
            match [first, parties[1].round(&crs, &replies[1])] {
                [Ok(Step::Send(a)), Ok(Step::Send(b))] => messages = vec![a, b],
                _ => return (task, turn.done.expect("a ready pool").sid),
            }
        }
    };
    let (task, sid) = run(&mut || ());
    let (seed, mut parts) = (keys[0].hedge(0, &[&task[..], &[0; 8]].concat(), &[5; 64]), [0; 192]);
    Draw::new("glaze-joined/pool-coins", &[&seed]).fill(&mut parts);
    // The seed of the key block follows the secret of the toss, and in the tossed form the early secret too.
    let label = if form.tossed() { "glaze-tossed/roots" } else { "glaze-joined/list" };
    let mut drawn = vec![0; if form.tossed() { 96 } else { 64 }];
    Draw::new(label, &[&parts[128..], &sid, &[0, 0]]).fill(&mut drawn);
    let secrets = [&parts[128..], &keys[0].pairs[1], &drawn[drawn.len() - 32..]];
    let mut seen = Vec::new();
    run(&mut || seen.push(secrets.map(held)));
    let due = |step: usize| [step < draws, step < lists, draws <= step && step < links];
    assert_eq!(seen, Vec::from_iter((0..links + 6).map(due)));
}

#[test]
fn a_session_wipes_its_draws_keys_and_seed_in_time() {
    wipes_at(Form::PLAIN, [9, 9, 11]);
}

#[test]
fn a_session_of_the_tossed_form_does_the_same() {
    wipes_at(Form::TOSSED, [9, 11, 13]);
}

#[test]
fn commit_keeps_no_direction() {
    let mut d = Desk::new(5, 2, 1, "direction");
    let (seed, request) = (d.signers[0].held(0).expect("a pool").0.seeds[0], commit_request(&d.pool, 0));
    let fixed = blocks::fixed(&toss::context(&d.pool.sid, 0, 0), &seed, 0);
    watched(|| d.signers[0].commit(&request, &[7; 32])).expect("a commitment");
    let kept = Vec::from_iter(fixed.a[..4].iter().flat_map(|x| x.to_le_bytes()));
    let wiped = Vec::from_iter(fixed.direction[..2].iter().flat_map(|x| x.to_le_bytes()));
    assert_eq!([held(&kept), held(&wiped)], [true, false]);
}

#[test]
fn a_refused_call_wipes_seed_cap_and_shares() {
    for form in [Form::PLAIN, Form::TOSSED] {
        let mut d = Desk::formed(form, 5, 2, 1, "refused");
        let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let request = d.reveal(&mut block, b"m");
        d.score(&mut block, &request);
        let gone = |s: &Signer| {
            let view = s.held(0).expect("a pool").0;
            [view.seeds[0] == [0; 32], view.caps[0].is_empty(), view.mu[0] == [Fp::ZERO; 4]]
        };
        let (mut call, s) = (block.prove_request(0), &mut d.signers[0]);
        call[HEAD + 2] ^= 1;
        assert_eq!(gone(s), [false; 3]);
        let end = if form.tossed() { s.fix(&call, &[9; 32]) } else { s.prove(&call, &[9; 32]) };
        assert_eq!((end, gone(s)), (Err(Abort::Coordinator), [true; 3]));
    }
}
