//! A watch on the blocks that a session frees, on the keys that the including file names.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use glaze::draw::Draw;
use glaze_joined::gates::Gates;
use glaze_joined::keys::{Group, Key};
use glaze_joined::pool::{Family, Pool, Ready, Request, View};
use glaze_joined::squares::Squares;
use glaze_joined::tossed::SHORT;
use glaze_proof::Fp;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use moulin_mpc::session::Step;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves. It
/// reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work of a signer with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The count of freed blocks that hold the first 16 bytes of a secret.
fn left(secrets: &[Vec<u8>]) -> usize {
    let holds = |block: &&Vec<u8>| secrets.iter().any(|s| block.windows(16).any(|w| w == &s[..16]));
    FREED.take().iter().filter(holds).count()
}

/// Two values as they lie in memory.
fn raw(x: &[Fp]) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), 16) }.to_vec()
}

/// Five names, twelve vectors, four words and four values fill the block.
#[test]
fn a_ready_pool_has_no_padding() {
    assert_eq!(
        size_of::<Ready>(),
        5 * 64 + 12 * size_of::<Vec<u8>>() + 4 * size_of::<usize>() + size_of::<[Fp; 4]>()
    );
}

/// Sessions of parties 0 and 1, by kinds and on squares.
pub fn leave_none((group, keys): (Group, Vec<Key>)) {
    [Family::Kinds, Family::Squares].into_iter().for_each(|family| leaves_none(&group, &keys, family));
}

fn leaves_none(group: &Group, keys: &[Key], family: Family) {
    let (form, request, mut crs) = (group.row.form, Request::of(group, &[0, 1], 2, family), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    // The reply of round cut comes a byte too long to both signers, which ends their sessions.
    let run = |cut: usize| {
        let (mut coordinator, task) = Pool::<Plain>::coordinator(&request).expect("a task");
        let start =
            |i: usize| Pool::<Plain>::party(&crs, &keys[i], &request, &task, 0, &[5; 64]).expect("a start");
        let (mut parties, mut messages): (Vec<_>, Vec<_>) = watched(|| (0..2).map(start).unzip());
        let (mut round, mut made) = (0, Vec::new());
        while made.is_empty() && round < cut {
            round += 1;
            (0..2).for_each(|i| coordinator.take(i, &messages[i]).expect("a message"));
            let turn = coordinator.close(&crs).expect("a turn");
            for i in 0..2 {
                let mut reply = turn.replies.to(i);
                reply.resize(reply.len() + (round == cut) as usize, 0);
                match watched(|| parties[i].round(&crs, &reply)) {
                    Ok(Step::Send(message)) => messages[i] = message,
                    Ok(Step::Done(ready)) => made.push(ready),
                    _ => assert_eq!(round, cut),
                }
            }
        }
        watched(|| drop(parties));
        (round, made)
    };
    // Padding and empty fields hold old bytes of the stack. A block of zeros is not kept, and a plain box is.
    let sizes = [size_of::<Pool<Plain>>(), size_of::<Gates>(), size_of::<Squares>()];
    let seen = || FREED.take().iter().filter(|block| sizes.contains(&block.len())).count();
    run(0);
    assert_eq!(seen(), 0, "blocks of the session");
    watched(|| drop(std::hint::black_box(sizes.map(|size| vec![1u8; size]))));
    assert_eq!(seen(), 3);
    let whole = run(usize::MAX).1;
    let (View { e, mu, seeds, nu, leaves, halves, .. }, sid) = (whole[0].view(), whole[0].public().sid);
    FREED.take();
    let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
    let (mut channel, mut parts, seed) =
        (vec![0; 32], vec![0; 192], keys[0].hedge(0, &[&task[..], &[0; 8]].concat(), &[5; 64]));
    Draw::new("glaze-joined/engine-pair", &[&keys[0].pairs[1]]).fill(&mut channel);
    Draw::new("glaze-joined/pool-coins", &[&seed]).fill(&mut parts);
    let kappa = keys[0].kappa().iter().flat_map(|k| k.to_le_bytes()).collect();
    let mut secrets =
        vec![keys[0].pairs[0].to_vec(), keys[0].pairs[1].to_vec(), channel, seed.to_vec(), kappa];
    // kappa at the roots, as a block holds it.
    let unit = core::array::from_fn(|j| core::array::from_fn(|i| Fp::new((i == j) as u64)));
    secrets.push(raw(&glaze_joined::keyblock::tie(&keys[0].kappa(), &[Fp::ZERO; 4], &unit)));
    secrets.extend(parts.chunks(64).map(|p| p.to_vec()));
    secrets.extend([raw(&e), raw(&e[4..]), raw(&mu[0]), raw(&nu), seeds[0].to_vec(), seeds[1].to_vec()]);
    secrets.extend(halves.chunks(SHORT).map(|h| h.to_vec()));
    // The secret of the toss shows in its round, so a copy of it counts only in the runs that end before.
    // So does the early secret, two rounds before.
    let (mut early, mut listed) = (vec![0; if form.tossed() { 32 } else { 0 }], vec![0; 64]);
    let label = if form.tossed() { "glaze-tossed/roots" } else { "glaze-joined/list" };
    let mut d = Draw::new(label, &[&parts[128..], &sid, &[0, 0]]);
    d.fill(&mut early);
    d.fill(&mut listed);
    secrets.extend([listed[32..].to_vec(), listed[..32].to_vec()]);
    let before = secrets.clone();
    let first = [before.clone(), vec![early; form.tossed() as usize]].concat();
    secrets.pop();
    let (rounds, made) = run(usize::MAX);
    assert_eq!((made.len(), left(&[&secrets[..], &leaves[..]].concat())), (2, 0), "at the end");
    watched(|| drop(made));
    assert_eq!(left(&[&secrets[..], &leaves[..]].concat()), 0, "when the pool is dropped");
    for cut in 0..=rounds {
        assert!(run(cut).1.is_empty());
        let watch = if cut <= rounds - 9 {
            &first
        } else if cut <= rounds - 7 {
            &before
        } else {
            &secrets
        };
        assert_eq!(left(watch), 0, "after an abort in round {cut}");
    }
    let shares = glaze_joined::listing::Shares { e: e.clone(), mu: mu.clone() };
    watched(|| drop(std::hint::black_box(shares)));
    assert_eq!(left(&secrets), 0, "when shares are dropped");
    // Control: the watch sees each secret.
    watched(|| drop(std::hint::black_box(secrets.clone())));
    assert_eq!(left(&secrets), secrets.len());
}

/// The watch reads large blocks too.
#[test]
fn the_watch_sees_a_secret_in_a_large_block() {
    let secret = vec![vec![7u8; 32]];
    watched(|| drop(std::hint::black_box([&vec![1u8; 3 << 20][..], &secret[0]].concat())));
    assert_eq!(left(&secret), 1);
}
