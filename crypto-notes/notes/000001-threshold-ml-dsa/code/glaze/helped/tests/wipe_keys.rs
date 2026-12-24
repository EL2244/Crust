//! No block of the heap that a run, a store or a key frees holds a seed, a shared key of ML-KEM, a root, the stream of a
//! draw, a piece, a noise, a share or a rest. `stack.rs` reads the stack.
#![allow(unsafe_code)]
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;

use glaze_helped::key::Outside;
use glaze_helped::keygen::{self, KeyGen, Next, Relay};
use glaze_helped::pieces::{self, Held, Laws};
use glaze_helped::rows::{Kind, Plan, find};
use mldsa::keccak::Xof;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves. It reads
/// bytes that may be unset, which lies outside the language's rules.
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

/// Runs work with the watch on.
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

/// The first 32 bytes of values as they lie in memory.
fn raw<T>(x: &[T]) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), 32) }.to_vec()
}

type Disks = Vec<zeroize::Zeroizing<Vec<u8>>>;

/// A run on one thread. The reply of round cut is emptied, so that all parties stop there.
fn run(description: &[u8], n: usize, cut: usize) -> Option<(Disks, Vec<u8>)> {
    let start = |i: usize| {
        KeyGen::start(&[i as u8 + 1; 64], &keygen::digest(description), i, description, &[0x5a; 64]).unwrap()
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..n).map(start).unzip();
    let (mut relay, mut disks) = (Relay::new(description).unwrap(), Vec::new());
    for round in 1..5 {
        let replies = relay.round(&core::mem::take(&mut sent)).unwrap();
        for (k, reply) in core::mem::take(&mut runs).into_iter().zip(&replies) {
            match k.reply(if round == cut { &[] } else { reply }).ok()? {
                Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                Next::Certify(_, stored, out) => (disks.push(stored), sent.push(out)).0,
            }
        }
    }
    Some((disks, relay.round(&sent).unwrap().swap_remove(0)))
}

fn no_secret_is_left(plan: &Plan) {
    let (row, n) = (plan.row(), plan.row().base.n);
    let enrolled: Vec<_> = (0..n).map(|i| keygen::enrol(&[i as u8 + 1; 64])).collect();
    let description = keygen::describe(plan, &enrolled).unwrap();
    let (disks, certificate) = run(&description, n, 0).expect("a key");
    let ((set, named), store) =
        (keys::sets(plan, 0), keys::load(&description, &disks[0], &certificate).unwrap());
    let (g, key, (groups, seeds)) = (store.group().clone(), store.key(&set, &named).unwrap(), store.held());
    let held = Held { sid: &g.sid, salt: &g.salt, groups, seeds };
    let (laws, mut piece) = (Laws::new(row), [[0; 256]; 11]);
    assert!(laws.piece(plan, held, plan.pieces().unwrap()[0].0, &mut piece));
    let (drawn, turn) =
        (laws.draw(plan, held, 0, &plan.rests(0).unwrap()).unwrap(), key.turns()[0].as_ref().unwrap());
    let did = keygen::digest(&description);
    let run_of =
        |i: u8| Xof::labelled(b"pingo/key-run").with(&[i + 1; 64]).with(&did).with(&[i, 0]).with(&[0x5a; 64]);
    let name = run_of(0).digest64();
    // The lasting seed, the seed of the run, seeds, roots, keys of signing, and values that follow from pieces.
    let mut secrets = vec![vec![1; 32], raw(&name), raw(seeds), raw(&seeds[seeds.len() - 32..])];
    secrets.extend([1, 3].map(|group| raw(&pieces::root(&g.sid, group, groups, seeds)[..])));
    secrets.extend([raw(&key.links()[0]), raw(&key.links()[n - 1]), raw(&key.seeds().seeds[0])]);
    secrets.extend([raw(&piece[0]), raw(&piece[10]), raw(&drawn.carried), raw(&drawn.carried[2800..])]);
    secrets.extend([raw(&drawn.shares[0].0[0]), raw(&drawn.shares[0].1[10]), raw(&turn.share[0])]);
    secrets.extend([raw(&turn.shape.rest[0]), raw(&turn.shape.kappa), raw(&turn.shape.inverse)]);
    // The keys of ML-KEM from party 0 to party 1 and back.
    for (i, j) in [(0, 1), (1, 0)] {
        let coins =
            Xof::labelled(b"pingo/key-draw").with(&run_of(i).digest64()).with(&[2, j, 0, 0, 0]).digest32();
        secrets.push(raw(&pingo::ext::encaps(&enrolled[j as usize][2592..], &coins).unwrap().1[..]));
    }
    // The carried sum modulo q.
    let step = if row.stock { 1 } else { pingo::key::inverse(1024) };
    let lift = |&x: &i64| mldsa::ring::mul(mldsa::ring::reduce_signed(x), step);
    secrets.push(raw(&drawn.carried[..8].iter().map(lift).collect::<Vec<_>>()));
    // The first and the last block of the stream of a piece, the first of that of a noise, and the noise.
    let stream = |label: &[u8], set: u64, group: u64| {
        let (root, mut out) = (pieces::root(&g.sid, group, groups, seeds), vec![[0; 136]; 320]);
        let mut s = Xof::labelled(label).with(&g.salt).with(&set.to_le_bytes()).with(&root[..]).finish();
        out.iter_mut().for_each(|b| s.squeeze(b));
        out
    };
    let (holders, e) = (plan.pieces().unwrap()[0].0, row.estimates[0]);
    let blocks = stream(b"pingo/key-piece", plan.all() ^ holders, holders);
    secrets.extend([raw(&blocks[0]), raw(&blocks[319])]);
    // The last group of this size that holds party 0 is the one whose noise a buffer holds at the end.
    for group in [1 | 1 << (n - 1)].into_iter().filter(|_| e.size == 2) {
        let (blocks, mut noise) = (stream(b"pingo/key-noise", group, group), [[0; 256]; 11]);
        let (one, two) = noise.split_at_mut(5);
        assert!(gauss::Shape::new((e.noise[0], 1), (e.noise[1], 1), 5, 6).sample(&blocks, one, two));
        secrets.extend([raw(&blocks[0]), raw(&noise[0]), raw(&noise[10])]);
    }
    // The last piece that party 0 holds, for the same reason.
    let holders = plan.pieces().unwrap().into_iter().rfind(|p| p.0 & 1 == 1).unwrap().0;
    assert!(laws.piece(plan, held, holders, &mut piece));
    secrets.push(raw(&piece[5]));
    for cut in (0..5).filter(|_| n < 10) {
        assert_eq!(watched(|| run(&description, n, cut).is_some()), cut == 0);
        assert_eq!(left(&secrets), 0, "a run that stops at {cut}");
    }
    watched(|| {
        let store = keys::load(&description, &disks[0], &certificate).unwrap();
        drop(store.key(&set, &named).unwrap());
        assert!(store.key(&set[1..], &named).is_err());
        let approval = Outside { did: g.did, kid: g.kid, party: 0, ctx: Vec::new(), message: Vec::new() };
        assert_eq!(store.approve(&6u64.to_le_bytes(), &approval).is_ok(), n > set.len());
        assert!(keys::load(&description, &disks[0], &certificate[1..]).is_err());
        assert!(keys::load(&description, &disks[0][..disks[0].len() - 32], &certificate).is_err());
    });
    assert_eq!(left(&secrets), 0, "store and key");
    // Control: the watch sees each secret.
    watched(|| drop(std::hint::black_box(secrets.clone())));
    assert_eq!(left(&secrets), secrets.len());
}

/// Round 1 forms the own keys again, and a fault there would leave other keys beside the listed ones. The copy of the
/// description's keys is the one block that holds the identity key.
#[test]
fn keys_that_are_formed_again_are_wiped() {
    let enrolled: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    let d = keygen::describe(&keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap()), &enrolled).unwrap();
    assert!(watched(|| KeyGen::start(&[0; 64], &keygen::digest(&d), 0, &d, &[1; 64]).is_ok()));
    assert_eq!(left(&[enrolled[0][40..72].to_vec()]), 1);
}

#[test]
fn on_a_ramp() {
    no_secret_is_left(&keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap()));
}

#[test]
fn on_stock_pieces() {
    no_secret_is_left(&keys::plan(&find(Kind::Triangle, true, 5, 3).unwrap()));
}

#[test]
fn on_one_piece_each() {
    no_secret_is_left(&keys::plan(&find(Kind::Ramp, false, 9, 9).unwrap()));
}

#[test]
fn on_teams_with_an_approver_outside() {
    no_secret_is_left(&keys::plan(&find(Kind::Teams, false, 19, 9).unwrap()));
}

/// A dropped key frees no kappa, inverse or phi of a turn.
#[test]
fn a_dropped_key_frees_no_shape() {
    let plan = keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let ((set, named), stores) = (keys::sets(&plan, 0), keys::deal(&plan, &[2; 64]).unwrap().0);
    for store in &stores {
        let key = store.key(&set, &named).unwrap();
        let shapes = key.turns().iter().flatten().map(|t| &t.shape);
        let secrets: Vec<_> =
            shapes.flat_map(|s| [raw(&s.kappa[1..]), raw(&s.inverse[1..]), raw(&s.phi[1..])]).collect();
        assert_eq!((key.turns().len(), secrets.len()), (5, 9));
        watched(|| drop(std::hint::black_box(key)));
        assert_eq!(left(&secrets), 0, "party {}", store.party());
        watched(|| drop(std::hint::black_box(secrets.clone())));
        assert_eq!(left(&secrets), 9, "the control");
    }
}

/// What an unset byte holds depends on the build. A place of the list of turns is one word, which an empty one sets to
/// zero. A turn holds two pointers and two lengths, so that a move takes no part of a shape along.
#[test]
fn an_empty_turn_has_no_unset_byte() {
    let plan = keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let ((set, named), stores) = (keys::sets(&plan, 0), keys::deal(&plan, &[2; 64]).unwrap().0);
    let key = stores[0].key(&set, &named).unwrap();
    assert_eq!(size_of_val(key.turns()), 5 * size_of::<usize>());
    assert!(size_of::<glaze_helped::key::Turn>() <= 4 * size_of::<usize>());
}
