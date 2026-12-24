//! No block of the heap that a party frees in the bound form holds its seed, a link key, coins, a sum of gates that
//! is still hidden or a reply before its seal, but for the root, the degree test and the share of the link, which
//! count as open at Prove. The block of a pool's session is overwritten whole.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze_joined::relation::{BITS, bits_at, constraints};
use glaze_proof::Fp;
use glaze_proof::poly::{eval, small_points};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use common::bound::{self, BUILD, Desk};
use glaze::draw::Draw;
use glaze_joined::bound::coordinator::{Block, Trunk, sums};
use glaze_joined::bound::pool::{CUT, Party, Step};
use glaze_joined::bound::{GATE, branch, first, link, revealed, seal};
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::{BOUND, Form, LATE};
use glaze_joined::keys::Key;
use glaze_joined::pool::{Pool, Request};
use glaze_joined::wire::{self, Digest, HEAD};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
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

/// The count of freed blocks that hold a secret.
fn left(secrets: &[Vec<u8>]) -> usize {
    let holds = |block: &&Vec<u8>| secrets.iter().any(|s| block.windows(s.len()).any(|w| w == &s[..]));
    FREED.take().iter().filter(holds).count()
}

const FORM: Form = Form { kind: BOUND, level: 192 };

/// The seed of party 0 on these inputs, and its link key with party 1.
fn own(key: &Key, build: &[u8], task: &[u8], bytes: &[u8]) -> [Vec<u8>; 2] {
    let mut seed = vec![0; 64];
    let parts: [&[u8]; 7] = [&key.pairs[0], &key.group, &[0, 0], build, task, &[0; 8], bytes];
    Draw::new("glaze-joined/bound-string", &parts).fill(&mut seed);
    [seed, link(&key.pairs[1], &key.group, 0, 1).to_vec()]
}

fn coins(seed: &[u8], node: &Digest, more: &[u8]) -> Vec<u8> {
    wire::digest("glaze-joined/bound-coins", &[seed, node, more]).to_vec()
}

/// The watch finds none of the secrets, and it finds each of them in a control.
fn clean(secrets: &[Vec<u8>], at: &str) {
    assert_eq!(left(secrets), 0, "{at}");
    watched(|| drop(std::hint::black_box(secrets.to_vec())));
    assert_eq!(left(secrets), secrets.len());
}

#[test]
fn a_pool_leaves_no_secret() {
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    for steps in 0..3 {
        let (mut trunk, task) = Trunk::<Plain>::new(&request).expect("a task");
        let open =
            |i: usize| Party::<Plain>::open(&keys[i], &request, &task, &BUILD, 0, &[5; 64]).expect("a start");
        let ((mut party, string), (mut other, second)) = (watched(|| open(0)), open(1));
        let list = trunk.strings(&[string, second]).expect("a list");
        let mut secrets = own(&keys[0], &BUILD, &task, &[5; 64]).to_vec();
        secrets.push(coins(&secrets[0], &first(&group.digest, &task, &list), &[]));
        let due = other.take(&list).expect("gates");
        if steps > 0 {
            watched(|| party.take(&list)).expect("gates");
            assert!(watched(|| party.start(&crs, &keys[0], &[0; GATE])).is_err());
        }
        if steps > 1 {
            watched(|| party.start(&crs, &keys[0], &due)).expect("a nonce");
        }
        secrets.push(due);
        watched(|| drop(party));
        clean(&secrets, "a pool");
    }
}

/// The padding and the empty fields of a session and of a party hold old bytes of the stack, so their blocks go as
/// zeros. The block of a party shows by the node that it holds.
#[test]
fn the_block_of_a_session_is_overwritten() {
    const SIZE: usize = size_of::<Pool<Plain>>();
    let seen = || FREED.take().iter().filter(|block| block.len() == SIZE).count();
    watched(|| drop(std::hint::black_box(Box::new([1u8; SIZE]))));
    assert_eq!(seen(), 1);
    let (group, keys) = common::pool::cut_in(FORM, &[0, 1], 2, 4, 2, 128);
    let (request, mut crs) = (Request::new(&group, &[0, 1], 1), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    for end in ["a drop", "a failure", "a ready pool"] {
        let (mut trunk, task) = Trunk::<Plain>::new(&request).expect("a task");
        let open =
            |i: usize| Party::<Plain>::open(&keys[i], &request, &task, &BUILD, 0, &[5; 64]).expect("a start");
        let (mut parties, strings): (Vec<_>, Vec<_>) = (0..2).map(open).unzip();
        let mut requests = vec![trunk.strings(&strings).expect("a list"); 2];
        let node = first(&group.digest, &task, &requests[0]);
        for round in 0.. {
            let gates = [0, 1].map(|i| parties[i].take(&requests[i]).expect("gates"));
            let steps = [0, 1].map(|i| match round {
                0 => watched(|| parties[i].start(&crs, &keys[i], &gates[1 - i])).map(Step::Send),
                _ => watched(|| parties[i].pass(&crs, &gates[1 - i])),
            });
            match (end, &steps) {
                ("a drop", _) | ("a failure", [Err(_), _]) | ("a ready pool", [Ok(Step::Done(_)), _]) => {
                    break;
                }
                (_, [Ok(Step::Send(a)), Ok(Step::Send(b))]) => {
                    trunk.take(0, a).and(trunk.take(1, b)).expect("messages");
                }
                _ => panic!("{end}"),
            }
            let turn = trunk.close(&crs).expect("a turn");
            requests = vec![turn.to(0), turn.to(1)];
            if end == "a failure" {
                requests.iter_mut().for_each(|r| r[CUT + 128] ^= 1);
            }
        }
        watched(|| drop(parties));
        assert!(FREED.with_borrow(|all| all.iter().all(|b| b.windows(64).all(|w| w != node))), "{end}");
        assert_eq!(seen(), 0, "{end}");
    }
}

/// An empty place for what the form adds would hold old bytes of the stack.
#[test]
fn a_signer_adds_one_word() {
    let (bound, plain) =
        (size_of::<glaze_joined::bound::sign::Signer>(), size_of::<glaze_joined::sign::Signer>());
    assert_eq!(bound, plain + size_of::<usize>());
}

/// The count of neighbours among the sent bits whose sum a freed row of weights shows beside a freed list of challenges.
fn shown_bits(l: &glaze_joined::form::Layout) -> usize {
    let read = |b: &Vec<u8>| {
        Vec::from_iter(b.chunks(8).map(|c| unsafe { c.as_ptr().cast::<Fp>().read_unaligned() }))
    };
    let (w, first, points) = (l.block.width, bits_at(l), small_points(0, l.block.width));
    let shows = |g: &[Fp], v: &[Fp], i: usize| {
        let (a, b) = (v[(first + i) % w] + g[i], v[(first + i + 1) % w] + g[i + 1]);
        !(first + i + 1).is_multiple_of(w) && a != Fp::ZERO && (a == b + b || a == -(b + b))
    };
    FREED.with_borrow(|all| {
        let sized = |n: usize| all.iter().filter(move |b| b.len() == 8 * n).map(read);
        let rows = Vec::from_iter(sized(w).map(|c| Vec::from_iter(points.iter().map(|&x| eval(&c, x)))));
        let count = |g: Vec<Fp>| rows.iter().flat_map(|v| (0..BITS - 1).filter(|&i| shows(&g, v, i))).count();
        sized(constraints(l)).map(count).sum()
    })
}

#[test]
fn a_block_leaves_no_secret() {
    for steps in 1..5 {
        let mut d = Desk::new(FORM, 1, "wipe");
        let (group, pool, bytes) = (d.group.clone(), d.pool.clone(), harness::seed::fixed::<32>("wipe", 0));
        let mut secrets = own(d.signers[0].key(), &[0; 32], &[], &bytes).to_vec();
        secrets.push(coins(&secrets[0], &pool.trunk, &[&[0; 4][..], &[7; 32]].concat()));
        let (mut block, mut node) = (None, pool.trunk);
        let mut requests = vec![commit_request(&pool.plain, 0); 5];
        for step in 1..=steps {
            let call = |s: &mut glaze_joined::bound::sign::Signer, r: &[u8]| match step {
                1 => s.commit(r, &[7; 32]),
                2 => bound::reveal(s, r, b"m"),
                3 => s.score(r),
                _ => s.prove(r),
            };
            let mut replies = vec![watched(|| call(&mut d.signers[0], &requests[0])).expect("a reply")];
            replies.extend((1..5).map(|i| call(&mut d.signers[i], &requests[i]).expect("a reply")));
            if step == 2 {
                let digests = wire::arrays::<64>(&requests[0][HEAD..]);
                let (mu, bound) =
                    (glaze::fips::mu(&group.public, b"m"), wire::bound(&digests[..5], &digests[5]));
                node = revealed(&node, 0, &mu, &bound);
            } else if step > 2 {
                node = branch(&node, step, &[&requests[0][..HEAD], &requests[0][HEAD + GATE..]].concat());
                secrets.push(coins(&secrets[0], &node, &[]));
            }
            if step == steps && step > 1 {
                // The last seal is still shut: its key, ten bytes of what it hides, and at Prove the path.
                let (key, mut hidden) =
                    (sums(5, &replies).expect("gates")[0], replies[0][4 * GATE..].to_vec());
                seal(&group.digest, &pool.plain.set, &node, 0, &key, &mut hidden);
                let at = if step == 4 { 6000 } else { 0 };
                secrets.extend([key.to_vec(), hidden[at..at + 10].to_vec()]);
                if step == 4 {
                    // The last node of the proof begins at any bit, and rows of weights show the sent bits.
                    let end = &hidden[hidden.len() - 33..];
                    let moved =
                        |s| end.windows(2).map(move |w| (u16::from_le_bytes([w[0], w[1]]) >> s) as u8);
                    secrets.extend(
                        (0..8).map(|s| Vec::from_iter(moved(s).take(24))).chain([hidden[22..54].to_vec()]),
                    );
                    assert_eq!(shown_bits(&group.follows.numbers.layout), 0);
                }
            }
            if step == 1 {
                block = Block::new(&group, &pool, 0, &replies);
            }
            let b = block.as_mut().expect("sums");
            requests = match step {
                1 => vec![b.reveal_request(); 5],
                2 if b.take_seeds(b"m", &replies) => b.score_requests((0..2).map(|k| b.steer(k)).collect()),
                3 if b.take_scores(&replies) => b.prove_requests(0),
                _ => Vec::new(),
            };
            if step < steps {
                let lasting = left(&secrets);
                assert_eq!(lasting, 0, "in step {step}");
            }
        }
        let signer = d.signers.remove(0);
        watched(|| drop(signer));
        clean(&secrets, "a block");
    }
}

/// In the late form no freed block holds a veil, the salt of a radius or the path to its root.
#[test]
fn a_late_block_leaves_no_veil_or_salt() {
    let mut d = Desk::new(Form { kind: LATE, level: 192 }, 1, "wipe");
    let (group, pool) = (d.group.clone(), d.pool.clone());
    let veil = glaze_joined::late::veil(d.signers[0].key(), &pool.plain.sid, 0, 1, 8);
    let mut secrets = vec![veil[3][..4].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>()];
    let request = commit_request(&pool.plain, 0);
    let mut committed = vec![watched(|| d.signers[0].commit(&request, &[7; 32])).expect("cells")];
    committed.extend((1..5).map(|i| d.signers[i].commit(&request, &[7; 32]).expect("cells")));
    let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
    let each = d.reveal(&mut block, b"m").1;
    d.score(&mut block, &each);
    for k in 0..2 {
        let shown = d.signers[0].plain().moved(0, k, 0).expect("a proof").1;
        secrets.extend([shown[22 + 48..22 + 48 + 64].to_vec(), shown[22 + 48 + 64..][..32].to_vec()]);
    }
    let call = block.prove_requests(1);
    watched(|| d.signers[0].prove(&call[0])).expect("a proof");
    let signer = d.signers.remove(0);
    watched(|| drop(signer));
    clean(&secrets, "a late block");
}

/// The watch reads large blocks too.
#[test]
fn the_watch_sees_a_secret_in_a_large_block() {
    let secret = vec![vec![7u8; 32]];
    watched(|| drop(std::hint::black_box([&vec![1u8; 3 << 20][..], &secret[0]].concat())));
    assert_eq!(left(&secret), 1);
}
