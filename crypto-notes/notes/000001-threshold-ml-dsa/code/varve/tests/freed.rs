//! An identity or a voter leaves none of its keys in a block that it moves out of, or in the blocks that it frees.
//! The check of a field frees no block with the values of its keys, and padding frees no copy of the field.
#![allow(unsafe_code)]
mod common;
use common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use varve::ext::{self, CAPSULE};
use varve::setup::{WIDTH, place, set_of};
use varve::table::{KEY, gives, pair};
use varve::{HashedHead, Identity, field, hash, padded};

static SOUGHT: [AtomicU64; 6] = [const { AtomicU64::new(0) }; 6];
static FOUND: AtomicU64 = AtomicU64::new(0);
/// The tests share what is sought, so they run one at a time.
static ALONE: Mutex<()> = Mutex::new(());

struct Seeking;

// New blocks are zero, so that no block shows what an earlier owner left.
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
        for (k, word) in SOUGHT.iter().enumerate() {
            let word = word.load(SeqCst);
            if word != 0 && block.windows(8).any(|w| w == word.to_le_bytes()) {
                FOUND.fetch_or(1 << k, SeqCst);
            }
        }
        unsafe { System.dealloc(at, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Seeking = Seeking;

/// One bit for each secret that a block freed in this call held.
fn left_by(call: impl FnOnce()) -> u64 {
    FOUND.store(0, SeqCst);
    call();
    FOUND.load(SeqCst)
}

/// What a move out of a block and a drop leave.
fn moved_and_dropped<T>(make: impl FnOnce() -> T) -> [u64; 3] {
    let (mut held, mut moved) = (None, None);
    let made = left_by(|| held = Some(Box::new(make())));
    let out = left_by(|| moved = black_box(held).map(|value| *value));
    [made, out, left_by(|| drop(black_box(moved)))]
}

#[test]
fn a_move_or_a_drop_leaves_no_key() {
    let _alone = ALONE.lock();
    // Party 4 is late, so that its voter holds the keys of capsules too.
    let world = small(4);
    let table = run(&world, &[4], &mut Calm).swap_remove(0).unwrap().table;
    let (seed, secret): ([u8; 32], [u8; 64]) =
        (world.seeds.get("sign", 3, 0), world.seeds.get("secret", 3, 0));
    let set = mldsa::Set::MlDsa65;
    let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
    assert!(mldsa::keygen(set, &seed, &mut pk, &mut sk));
    let dk = ext::kem_expanded(&hash::kem_seed(&secret));
    let shared = ext::decapsulate(&dk, &table.capsules[..CAPSULE]).unwrap();
    let (own, kem_seed) = (hash::own(&secret), hash::kem_seed(&secret));
    let secrets: [&[u8]; 6] = [&secret, &own, &kem_seed, &seed, &sk[32..64], &shared[..]];
    for (k, bytes) in secrets.into_iter().enumerate() {
        SOUGHT[k].store(u64::from_le_bytes(bytes[8..16].try_into().unwrap()), SeqCst);
        // The control: a block that holds the secret is found.
        assert_eq!(left_by(|| drop(black_box(bytes.to_vec()))), 1 << k);
    }
    assert_eq!(moved_and_dropped(|| Identity::new(&seed, &secret).unwrap().0), [0; 3]);
    assert_eq!(moved_and_dropped(|| world.voter(4, &table).unwrap()), [0; 3]);
}

/// Seeks four of these values at place k, and shows that a block which holds them is found.
fn seek(k: usize, values: &[u16]) {
    let word = values[8..12].iter().rev().fold(0, |word, &value| word << 16 | value as u64);
    SOUGHT[k].store(word, SeqCst);
    assert_eq!(left_by(|| drop(black_box(values.to_vec()))), 1 << k);
}

#[test]
fn the_check_of_a_field_frees_no_value_of_its_keys() {
    let _alone = ALONE.lock();
    // Party 4 is late, so that its field holds the keys of two helpers. Row 2 is keyed.
    let world = small(4);
    let table = run(&world, &[4], &mut Calm).swap_remove(0).unwrap().table;
    let (setup, head, hashed) = (&world.setup, &table.head, HashedHead::new(table.head.clone()));
    for u in [1, 2] {
        let (row, view, m) = (&table.rows[u - 1], u as u64, setup.plan.pad_len(u));
        let leaf = field::unpack(&row.to_bytes(), head.leaf_len(setup, u)).unwrap();
        let keys = field_of(&world, &table, 4, u).unwrap();
        SOUGHT.iter().for_each(|word| word.store(0, SeqCst));
        for (k, h) in set_of(&keys, 0, setup.n).unwrap().into_iter().enumerate() {
            let key = keys[16 + KEY * k..][..KEY].try_into().unwrap();
            let from = head.own_len(setup, u) + (m + WIDTH) * place(&head.helpers, h).unwrap();
            let (offset, entry) = leaf[from..from + m + WIDTH].split_at(m);
            seek(2 * k, &gives(head, u, 4, h, m, key, offset, entry).unwrap());
            seek(2 * k + 1, &pair(&head.run, u, 4, h, m, key)[m..]);
        }
        let dealt = field_of(&world, &table, 1, u).unwrap();
        seek(4, &row.check(setup, head, view, 4, &keys).unwrap());
        seek(5, &row.check(setup, head, view, 1, &dealt).unwrap());
        let mut point = None;
        assert_eq!(left_by(|| point = row.check(setup, head, view, 1, &dealt)), 0, "{u}, a dealer");
        // A false last key is refused after the first has given its point.
        let mut spoiled = keys.clone();
        *spoiled.last_mut().unwrap() ^= 1;
        for (keys, passes) in [(keys, true), (spoiled, false)] {
            let mut points = [None, None];
            assert_eq!(left_by(|| points[0] = row.check(setup, head, view, 4, &keys)), 0, "{u} {passes}");
            assert_eq!(left_by(|| points[1] = row.check_hashed(setup, &hashed, view, 4, &keys)), 0);
            assert!(points.iter().all(|point| point.is_some() == passes));
        }
    }
}

#[test]
fn a_point_has_no_mask_behind_it() {
    let _alone = ALONE.lock();
    let world = small(4);
    let table = run(&world, &[], &mut Calm).swap_remove(0).unwrap().table;
    let (setup, head) = (&world.setup, &table.head);
    // Party 4 lies outside the base, so that its point has an offset. Row 2 is keyed.
    for (u, j) in [(1, 1), (1, 4), (2, 1), (2, 4)] {
        let (key, m) = (field_of(&world, &table, j, u).unwrap(), setup.plan.pad_len(u));
        let both = pair(&head.run, u, j, 0, m, key[..].try_into().unwrap());
        SOUGHT.iter().for_each(|word| word.store(0, SeqCst));
        seek(0, &[&[0; 8], &both[m..]].concat());
        seek(1, &both[m + WIDTH - 12..]);
        let point = table.rows[u - 1].check(setup, head, u as u64, j, &key).unwrap();
        assert_eq!(left_by(|| drop(black_box(point))), 0, "{u} {j}");
    }
}

#[test]
fn padding_frees_no_copy_of_the_field() {
    let _alone = ALONE.lock();
    let world = small(4);
    let table = run(&world, &[4], &mut Calm).swap_remove(0).unwrap().table;
    for j in [1, 4] {
        let field = field_of(&world, &table, j, 1).unwrap();
        SOUGHT.iter().for_each(|word| word.store(0, SeqCst));
        SOUGHT[0].store(u64::from_le_bytes(field[16..24].try_into().unwrap()), SeqCst);
        let mut long = Vec::new();
        assert_eq!(left_by(|| long = padded(&world.setup, &field)), 0, "{j}");
        // The control: the block of the result holds the field.
        assert_eq!(left_by(|| drop(black_box(long))), 1);
    }
}
