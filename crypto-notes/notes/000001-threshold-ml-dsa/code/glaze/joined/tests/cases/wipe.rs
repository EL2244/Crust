//! Watches on freed blocks and on padding, on the keys and rows that the including file names.
#![allow(unsafe_code)]
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::mem::offset_of;
use std::sync::Arc;

use super::common::keys::{Listed, REDUCED};
use super::run;
use glaze::dealer::Member;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::key::{Rest, Tested};
use glaze::latent::{self, Toss};
use glaze_joined::form::Form;
use glaze_joined::keys::{self, Entry, Group, GroupParts, Key, List};
use glaze_joined::relation::at;
use glaze_joined::{blocks, coordinator, install, keyblock, pool, rotation, rows, toss, tossed};
use glaze_proof::Fp;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static WIPED: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, and of a block of zeros its size. A block that grows moves.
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
            } else {
                let _ = WIPED.try_with(|wiped| wiped.borrow_mut().push(bytes.len()));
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

/// The first 32 bytes of values as they lie in memory.
fn raw<T>(x: &[T]) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), 32) }.to_vec()
}

/// Whether a stream of bits holds these bytes, from any bit on.
fn sends(reply: &[u8], x: &[u8]) -> bool {
    let moved =
        |s: u32| Vec::from_iter(reply.windows(2).map(|w| (u16::from_le_bytes([w[0], w[1]]) >> s) as u8));
    (0..8).any(|s| moved(s).windows(x.len()).any(|w| w == x))
}

/// A group, and the keys of a set of its first parties.
pub type Keys = (Arc<Group>, Vec<Key>);

/// No block that signer 0 frees holds a listed secret, after each step, a refusal or the end.
pub fn leaves_none(dealt: impl Fn() -> Keys) {
    let form = dealt().0.row.form;
    let (p, last) = (form.block().expect("a layout"), if form.tossed() { 7 } else { 5 });
    // The run stops after this many steps, the last of them refused if spoil is set, and the signer is dropped.
    for (steps, spoil) in (1..=last).flat_map(|s| [(s, false), (s, true)]) {
        let (group, keys) = dealt();
        let (n, row) = (keys.len(), group.row.core);
        let (ready, public) =
            pool::dealt(&group, &keys, 1, &[1; 32], &run::into_window(&group)).expect("a pool");
        let (view, key, context) = (ready[0].view(), &keys[0], toss::context(&public.sid, 0, 0));
        let mut secrets = vec![raw(&key.pairs[0]), raw(&key.pairs[1]), raw(&key.share[0]), raw(&key.kappa())];
        secrets.extend([raw(&key.tested.kappa), raw(&key.tested.inverse), raw(&key.tested.phi)]);
        secrets.push(raw(&key.tested.rest.x[0]));
        secrets.extend([raw(&view.e), raw(&view.mu[0]), raw(&view.nu), raw(&view.seeds[0])]);
        // Nodes of the cap, and the first node on the path of attempt 0, count until a reply sends them.
        let mut nodes = Vec::from_iter(view.caps[0].chunks(48).take(8).map(raw));
        nodes.push(raw(&view.leaves[0][p.digest..]));
        // The first attempt's values, drawn again from the bytes of Commit.
        let head = coordinator::commit_request(&public, 0);
        let hedged = key.hedge(2, &[&context[..], &head].concat(), &[7; 32]);
        let mut d = Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]);
        let (pad, fixed, shifts) =
            (d.key(), blocks::fixed(&context, &view.seeds[0], 0), toss::shifts(&view.toss, 0, 0));
        let shifts = Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
        let drawn = latent::draw(&mut d, &fixed, &shifts, &rotation::expand(&view.toss, 0, 0));
        let nonce = glaze::nonce::build(&mut d, &group.samplers, &group.public, &key.tested, &drawn.g[..256]);
        let narrow: Vec<i32> = fixed.a.iter().map(|&x| x as i32).collect();
        secrets.extend([raw(&hedged), raw(&fixed.direction), raw(&fixed.a), raw(&narrow), raw(&drawn.g)]);
        secrets.extend([raw(&nonce.y[0]), raw(&nonce.y[row.format.l()])]);
        let mut d = Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]);
        let _ = (d.key(), latent::draw(&mut d, &fixed, &shifts, &rotation::expand(&view.toss, 0, 0)));
        let under = group.samplers.draw(&mut d);
        let centres = glaze::nonce::centres(&key.tested, &drawn.g[..256], &under);
        secrets.extend([raw(&under[0]), raw(&centres[0]), raw(&group.public.image(&nonce.y)[0])]);
        // Working forms: kappa at the roots, the turned direction, and the nonce modulo q.
        let unit = core::array::from_fn(|j| core::array::from_fn(|i| Fp::new((i == j) as u64)));
        let turn = rotation::matrix(&view.toss, 0, 0);
        let dot = |t: usize| (0..257).map(|i| turn[257 * t + i] as i64 * fixed.a[i]).sum::<i64>();
        secrets.push(raw(&keyblock::tie(&key.kappa(), &[Fp::ZERO; 4], &unit)));
        secrets.extend([raw(&[dot(0), dot(1), dot(2), dot(3)]), raw(&glaze::fips::reduce(&nonce.y[0]))]);
        secrets.push((((drawn.rho + (1 << 53)) >> 54) as i64).to_le_bytes().to_vec());
        if steps == 1 {
            secrets.push(raw(&pad));
        }
        // The call secret shows at Call, and a copy of it counts only in the runs that end before.
        if form.tossed() && (steps < 5 || (steps == 5 && spoil)) {
            secrets.push(raw(&tossed::call_secret(&context, &view.seeds[0])[..]));
        }
        // The blind of the block follows the values at all places in its stream.
        let mut coins = glaze_joined::argument::coins(&context, &view.seeds[0]);
        coins.squeeze(&mut [0; 27]);
        let mask = 486 + p.layer() + p.rows * p.points;
        let tree = mask + p.combinations * (p.degree() + 1 + (p.mask_columns() - 1) * p.points);
        let test = tree + p.layers * p.layer() * p.positions;
        let drawn = glaze_proof::hash::sample_fps(&mut coins, test + 4);
        secrets.push(raw(&drawn[486..490]));
        // Masks of entries, four in each part that a layout moves as a whole.
        let parts = [at::PHI + 4, at::A + 4, at::MU, at::Y + 4, at::Y + 20];
        secrets.extend(parts.map(|place| raw(&drawn[place - at::PAD..])));
        // In the tossed form also draws of a mask, of a tree row and of a mask of the test.
        secrets.extend([mask + 1, tree, test].iter().filter(|_| form.tossed()).map(|&at| raw(&drawn[at..])));
        let mut desk =
            run::Desk { signers: run::signers(&group, keys, ready), group: group.clone(), pool: public };
        let (mut first, pool) = (desk.signers.remove(0), desk.pool.clone());
        let (mut block, mut string) = (None, Vec::new());
        let mut requests = vec![head; n];
        for step in 1..=steps {
            let call = |s: &mut glaze_joined::sign::Signer, r: &[u8]| match step {
                1 => s.commit(r, &[7; 32]),
                2 => run::reveal(s, r, b"m"),
                3 => s.score(r, &[8; 32]),
                4 if form.tossed() => s.fix(r, &[9; 32]),
                4 => s.prove(r, &[9; 32]),
                5 if form.tossed() => s.call(r),
                6 => s.open(r),
                _ => s.answer(r),
            };
            if step == steps && spoil {
                // A longer request at the first three steps, and a changed byte at the others, at Prove before the scores.
                let (size, back) = (requests[0].len(), 2 + (44 * n).div_ceil(8));
                if step < 4 {
                    requests[0].push(0);
                } else {
                    requests[0][if step == 5 && form.tossed() { 12 } else { size - back }] ^= 1;
                }
                assert!(watched(|| call(&mut first, &requests[0])).is_err());
                break;
            }
            let mut replies = vec![watched(|| call(&mut first, &requests[0])).expect("a reply")];
            // The first part shows at Open.
            if steps < 6 || (steps == 6 && spoil) {
                secrets.extend(first.first_part(0).map(|x| raw(&x)));
            }
            // The box of a stage has padding and unset parts, so it goes as zeros. Up to Open it holds the string of Fix.
            nodes.retain(|x| !sends(&replies[0], x));
            assert_eq!(left(&[&secrets[..], &string[..], &nodes[..]].concat()), 0, "in step {step}");
            match step {
                4 if form.tossed() => string.push(replies[0][22..].to_vec()),
                6 => string.clear(),
                _ => {}
            }
            replies
                .extend((0..n - 1).map(|i| call(&mut desk.signers[i], &requests[i + 1]).expect("a reply")));
            if step == 1 {
                block = coordinator::Block::new(&group, &pool, 0, &replies);
            }
            let b = block.as_mut().expect("sums");
            requests = match step {
                1 => vec![b.reveal_request(); n],
                2 => {
                    assert!(b.take_seeds(b"m", &replies));
                    vec![b.score_request((0..row.per_block).map(|k| b.steer(k)).collect()); n]
                }
                3 => {
                    assert!(b.take_scores(&replies));
                    vec![b.prove_request(0); n]
                }
                4 if form.tossed() => vec![b.call_request(&replies).expect("a request"); n],
                5 if form.tossed() => vec![b.open_request(&replies).expect("a request"); n],
                6 => b.opened_requests(&replies).expect("requests"),
                4 => b.answer_requests(&replies).expect("requests"),
                _ => Vec::new(),
            };
        }
        watched(|| drop(first));
        assert!(!nodes.is_empty());
        secrets.extend(nodes);
        assert_eq!(left(&secrets), 0, "after {steps} steps, {spoil}");
        // Control: the watch sees each secret.
        watched(|| drop(std::hint::black_box(secrets.clone())));
        assert_eq!(left(&secrets), secrets.len());
    }
}

/// The bytes of an entry that lie in no field.
fn padding(e: &Entry) -> Vec<u8> {
    let word = size_of::<usize>();
    let mut fields = vec![(offset_of!(Entry, row), 1), (offset_of!(Entry, form), size_of::<Form>())];
    fields.extend(
        [offset_of!(Entry, id), offset_of!(Entry, kappa), offset_of!(Entry, digest)].map(|at| (at, word)),
    );
    fields.extend(
        [offset_of!(Entry, set), offset_of!(Entry, share), offset_of!(Entry, rest)].map(|at| (at, 3 * word)),
    );
    fields.extend([(offset_of!(Entry, pairs), 3 * word), (offset_of!(Entry, scale), 8)]);
    let bytes = unsafe { std::slice::from_raw_parts((e as *const Entry).cast::<u8>(), size_of::<Entry>()) };
    let free = |at: &usize| !fields.iter().any(|&(from, size)| (from..from + size).contains(at));
    (0..bytes.len()).filter(free).map(|at| bytes[at]).collect()
}

/// In an optimized build, entries that are formed on a stack of other bytes hold zeros in their padding, which no drop wipes.
/// The rows have N = T and N > T, and the deals take so many seeds.
pub fn entries_are_clean([whole, listed]: [u8; 2], seeds: u8) {
    #[inline(never)]
    fn fill() {
        std::hint::black_box(&mut [0xaau8; 1 << 19]);
    }
    let clean = |entries: &[Entry], call: &str| {
        for e in entries {
            let left = padding(e);
            assert!(!left.is_empty() && left.iter().all(|&b| b == 0), "{call}, party {}: {left:?}", e.id);
        }
    };
    let (list, mut dealt) = (List::new(&[whole], &[]).expect("a list"), 0);
    for seed in 0..seeds {
        fill();
        let Ok((_, all)) = keys::deal(&list, &[seed; 32]) else { continue };
        clean(&all[0], "deal");
        dealt += 1;
    }
    assert!(dealt >= 3, "{dealt} deals");
    // A dealer for N > T calls entries itself.
    let key = Listed::passing(&[listed], 5, 2);
    let (public, centre) = (key.public(), key.centre());
    fill();
    clean(
        &keys::entries(&key.list, listed, &public, centre.as_deref(), &key.members[0]).expect("entries"),
        "entries",
    );
}

/// No block that a dealer frees holds the key, kappa, or a pair key, share or rest of a member. The second play is
/// refused at the test on keys, and the third at the check of the last rest.
pub fn dealers_leave_none(number: u8) {
    for play in 0..3 {
        let mut key = Listed::passing(&[number], 5, 2);
        let kappa = key.keys(number)[0].kappa();
        let (members, last) = (&mut key.members[0], rows::row(number).expect("a row").core.n - 1);
        match play {
            1 => members[0].pairs[last] = members[1].pairs[last],
            2 => members.last_mut().expect("a member").rest.iter_mut().flatten().for_each(|x| *x *= 3),
            _ => {}
        }
        let each =
            |m: &Member| [m.pairs[0].to_vec(), m.pairs[last].to_vec(), raw(&m.share[0]), raw(&m.rest[1])];
        let sum = |i: usize| members.iter().map(|m| m.share[0][i]).sum::<i64>() / members[0].scale;
        let mut secrets = Vec::from_iter(members.iter().flat_map(each));
        secrets.extend([raw(&[sum(0), sum(1), sum(2), sum(3)]), raw(&kappa), raw(&kappa.map(i64::from))]);
        let public = key.public();
        let entries = || keys::entries(&key.list, number, &public, None, &key.members[0]);
        assert_eq!(watched(|| entries().is_err()), play > 0);
        assert_eq!(left(&secrets), 0, "play {play}");
    }
}

/// In an optimized build, the box of a tested rest holds zeros in its padding, which no drop wipes.
pub fn tested_rests_are_clean(form: Form, number: u8) {
    #[inline(never)]
    fn fill() {
        std::hint::black_box(&mut [0xaau8; 1 << 19]);
    }
    let key = Listed::passing_in(form, &[number], 5, 2);
    let row = key.list.row(number).expect("a row");
    for m in &key.members[0] {
        let rest = Rest { x: m.rest.clone(), scale: m.scale };
        fill();
        let tested = keys::tested(&row, rest).expect("the rest passes");
        let bytes =
            unsafe { std::slice::from_raw_parts((&raw const *tested).cast::<u8>(), size_of::<Tested>()) };
        // All fields but the number of the row fill whole words, and seven bytes follow it.
        let after = offset_of!(Tested, row) + 1;
        assert_eq!(bytes[after..], [0; 7], "party {}", m.id);
    }
}

/// The coordinator copies no reply that is too long for its frame.
pub fn long_replies_stay((group, keys): Keys) {
    let (n, seed) = (keys.len(), harness::seed::fixed("long", 0));
    let (ready, pool) = pool::dealt(&group, &keys, 1, &seed, &run::into_window(&group)).expect("a pool");
    let mut desk = run::Desk { signers: run::signers(&group, keys, ready), group: group.clone(), pool };
    let committed = desk.commit(0);
    let block = coordinator::Block::new(&group, &desk.pool, 0, &committed).expect("sums");
    let copies = |length: usize| {
        let mut replies = vec![vec![1; 100]; n];
        replies[2] = vec![9; length];
        let fits = watched(|| block.opened_requests(&replies).is_some());
        (fits, left(&[vec![9; 32]]) > 0)
    };
    assert_eq!([copies((1 << 16) - 1), copies(1 << 16)], [(true, true), (false, false)]);
}

/// In an optimized build, a group on the heap holds no marks that lay on the stack before it was formed.
pub fn groups_are_clean(rows: [u8; 2]) {
    #[inline(never)]
    fn fill(mark: u8) {
        std::hint::black_box(&mut [mark; 1 << 21]);
    }
    #[inline(never)]
    fn freed(key: &Listed, number: u8, mark: u8) {
        let installed =
            install::install(&key.public(), &key.list, number, REDUCED, key.assumed(number, REDUCED));
        // A value that is formed by its fields keeps the marks in its padding.
        let Public { format, rho, a, t1, t0, pk, tr } = key.public();
        let mut public = Public { format, rho, a, t1, t0, pk, tr };
        let (mut centre, installed) = (key.centre(), installed.expect("tables"));
        std::hint::black_box((&mut public, &mut centre));
        fill(mark);
        let group = keys::group(public, centre, installed).expect("a group");
        let group = std::hint::black_box(Box::new(group));
        watched(|| drop(group));
    }
    let work = move || {
        for number in rows {
            let key = Listed::passing(&[number], 5, 2).under_reduced();
            let blocks = [0xa5, 0x5a, 0x3c].map(|mark| {
                fill(mark);
                freed(&key, number, mark);
                FREED.take().into_iter().find(|b| b.len() == size_of::<GroupParts>()).expect("a freed group")
            });
            let places = blocks[0].iter().zip(&blocks[1]).zip(&blocks[2]);
            assert_eq!(places.filter(|x| *x == ((&0xa5, &0x5a), &0x3c)).count(), 0, "row {number}");
        }
    };
    std::thread::Builder::new().stack_size(16 << 20).spawn(work).unwrap().join().unwrap();
}

/// A pool wipes the list of its blocks, whose unset bytes can hold old bytes of the stack.
pub fn blocks_go_wiped((group, keys): Keys) {
    // Seven blocks of 360 bytes.
    const LIST: usize = 7 * 360;
    let (n, seed) = (keys.len(), harness::seed::fixed("blocks", 0));
    let (ready, pool) = pool::dealt(&group, &keys, 7, &seed, &run::into_window(&group)).expect("a pool");
    let mut desk = run::Desk { signers: run::signers(&group, keys, ready), group, pool };
    desk.commit(0);
    desk.signers.iter_mut().for_each(|s| s.retire(4).expect("a block"));
    watched(|| drop(desk.signers));
    let left = FREED.take().iter().filter(|b| b.len() == LIST).count();
    assert_eq!((WIPED.take().iter().filter(|&&size| size == LIST).count(), left), (n, 0));
}

/// The watch reads large blocks too.
#[test]
fn the_watch_sees_a_secret_in_a_large_block() {
    let secret = vec![vec![7u8; 32]];
    watched(|| drop(std::hint::black_box([&vec![1u8; 3 << 20][..], &secret[0]].concat())));
    assert_eq!(left(&secret), 1);
}
