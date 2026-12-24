//! What the benchmarks count. The counts behind the row store-pool equal the bytes that a ready pool frees and that a
//! Commit keeps, in each form, apart from what they leave out. A run on a stock books each step in its phase.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;
#[path = "support/metered.rs"]
mod metered;
#[path = "support/stored.rs"]
mod stored;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use common::run::{self, Counts, Fail, Stock, Tried};
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, TOSSED};
use glaze_joined::keys::List;
use glaze_joined::sign::Signer;
use glaze_joined::{bound, pool, rows};
use glaze_proof::Fp;
use harness::meter::Phase::{Offline, Online};
use harness::meter::{Meter, To};
use harness::seed::Seeds;
use std::sync::Arc;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

/// An allocator that counts the bytes that a thread takes and frees.
struct Count;

unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = HELD.try_with(|held| held.set(held.get() + layout.size() as isize));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let _ = HELD.try_with(|held| held.set(held.get() - layout.size() as isize));
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static COUNT: Count = Count;

/// The bytes by which some work changes the heap.
fn moved<T>(work: impl FnOnce() -> T) -> usize {
    let before = HELD.get();
    drop(work());
    (HELD.get() - before).unsigned_abs()
}

#[test]
fn the_rows_count_what_a_signer_holds() {
    let (members, per, blocks, head, word) = (5, 3, 5, size_of::<Vec<u8>>(), size_of::<usize>());
    let forms = [PLAIN, BOUND, LATE].map(|kind| [(kind, 192), (kind, 228)]);
    for (kind, level) in [forms.as_flattened(), &[(TOSSED, 192)]].concat() {
        let form = Form { kind, level };
        // Five signers under a threshold of two, but on the grid, where the scale is that of the deal.
        let (group, keys) = common::run::small_in(form, if kind == LATE { 5 } else { 2 }, per, 0);
        // Twelve vectors, of which two hold one for each member and two one for each block, three counts and a pointer.
        let mut apart = head * (12 + 2 * members + 2 * blocks) + 4 * word;
        // The halves have the room of an entry in Roots.
        apart += if form.tossed() { 64 } else { 0 };
        let (freed, kept) = if form.bare() {
            let dealt = || pool::dealt(&group, &keys, blocks, &[1; 32], &|_| ()).expect("a pool");
            let (one, (ready, public)) = (dealt().0.remove(0), dealt());
            let (mut signers, request) =
                (common::run::signers(&group, keys, ready), commit_request(&public, 1));
            (moved(|| one), moved(|| signers[0].commit(&request, &[7; 32]).expect("cells")))
        } else {
            // Four more vectors, a number and two pointers.
            apart += 4 * head + 3 * word;
            let dealt = || bound::pool::dealt(&group, &keys, blocks, &[1; 32], &|_| ()).expect("a pool");
            let (one, (ready, public)) = (Box::new(dealt().0.remove(0)), dealt());
            let mut signers = common::bound::signers(&group, keys, ready);
            let request = commit_request(&public.plain, 1);
            (moved(|| one), moved(|| signers[0].commit(&request, &[7; 32]).expect("cells")))
        };
        assert_eq!(freed, stored::pool_bytes(form, &group.row.core, blocks) + apart, "{form:?}");
        // Four vectors for each attempt, and off the late form the room for radii.
        let apart = per * (4 * head + if kind == LATE { 0 } else { 128 });
        assert_eq!(kept, stored::committed_bytes(&group) + apart, "{form:?}");
    }
}

#[test]
fn a_commit_after_the_stock_is_online() {
    let (mut meter, mut stock, retired) = (Meter::new(1), Stock::new(2), RefCell::new(Vec::new()));
    let round = |meter: &mut Meter, spent: Option<usize>| {
        retired.borrow_mut().extend(spent);
        meter.round(&[0], &mut [()], To::All(&[]), |_, _, _| Ok::<_, ()>(Vec::new()));
    };
    // Blocks 2, 3 and 5 of seven give signatures, and the call on block 1 is lost.
    let mut sign = |ahead| {
        let commit = |meter: &mut Meter, b, spent| {
            round(meter, spent);
            Ok(b)
        };
        let attempt = |meter: &mut Meter, b, block, spent| {
            assert_eq!(b, block);
            round(meter, spent);
            Ok(match b {
                2 | 3 | 5 => Tried::Signed(vec![b as u8]),
                1 => Tried::Lost,
                _ => Tried::Uncalled,
            })
        };
        let signed = stock.sign(&mut meter, (7, ahead), commit, attempt);
        assert!(matches!(signed, Ok(_) | Err(Fail::Exhausted)));
        (signed.ok(), [meter.of(Offline).rounds, meter.of(Online).rounds], stock.committed())
    };
    assert_eq!(sign(true), (Some(vec![2]), [2, 4], 3));
    assert_eq!(sign(true), (Some(vec![3]), [4, 5], 5));
    assert_eq!(sign(false), (Some(vec![5]), [4, 8], 6));
    assert_eq!(sign(true), (None, [5, 9], 7));
    assert_eq!(retired.take(), [0, 4]);
}

#[test]
fn the_phase_of_a_block_takes_under_400_bytes() {
    let (group, mut keys) = run::small(2, 2, 0);
    let ready = pool::dealt(&group, &keys, 5, &[1; 32], &|_| ()).expect("a pool").0.remove(0);
    let mut signer = Signer::new(group, keys.remove(0));
    assert!((1..5 * 400).contains(&moved(|| signer.take(ready).expect("the pool fits"))));
}

#[test]
fn the_public_part_and_the_file_have_their_lengths() {
    let (group, list) = (run::small(5, 2, 0).0, List::new(&[201], &[127, 254]).expect("a list"));
    let mut group = Arc::into_inner(group).expect("one owner");
    // The key and t0 as ML-DSA-87 packs them, and a list of one row and two sets with its form and both lengths.
    let plain = 2592 + 8 * 256 * 13 / 8 + (2 + 1 + 1 + 4 + 2 * 4);
    assert_eq!(stored::public_bytes(&group, &list), plain);
    group.centre = Some(Box::new(vec![[0; 256]; 15]));
    assert_eq!(stored::public_bytes(&group, &list), plain + 15 * 256 * 8);
    assert_eq!(stored::FILED, common::keys::REDUCED.len() + 1 + 64 + 64);
}

#[test]
fn the_stock_is_the_least_under_a_twentieth_of_a_round() {
    // The attempts prepared for a signature, in tenths, as computed for each row.
    let joined = [45, 142, 294, 59, 89, 109, 26, 156, 1436, 6454, 540, 136, 76, 30, 47];
    let numbers = (201..208).chain(211..215).chain([221, 222, 223, 225]).chain(140..150);
    let attempts = joined.into_iter().chain([32, 193, 161, 144, 59, 57, 112, 93, 31, 408]);
    for (number, tenths) in numbers.zip(attempts) {
        let blocks = tenths as f64 / 10.0 / rows::row(number).expect("a row").core.per_block as f64;
        let waits = |stock: usize| blocks * (1.0 - 1.0 / blocks).powi(stock as i32);
        assert_eq!((1..).find(|&s| waits(s) < 0.05), Some(run::least_stock(number)), "{number}");
    }
}

#[test]
fn a_pool_bears_its_ended_sessions_and_one_expansion() {
    let (group, keys) = run::small(2, 2, 0);
    let (request, mut meter, mut crs) = (pool::Request::new(&group, &keys[0].set, 1), Meter::new(5), None);
    let mut make = |sessions: usize| {
        let mut run = 0;
        let session = |meter: &mut Meter, _: &_| {
            meter.round(&[0], &mut [(); 5], To::All(&[0; 3]), |_, _, _| Ok::<_, ()>(vec![0; 7]));
            run += 1;
            (run == sessions).then_some(())
        };
        metered::pool(&mut meter, &request, &mut crs, session).1
    };
    let (first, second) = (make(2), make(1));
    let counts = |p: &metered::Made| (p.sessions, p.tally.rounds, p.tally.sent[0], p.tally.received[0]);
    assert_eq!([counts(&first), counts(&second)], [(2, 2, 14, 6), (1, 1, 7, 3)]);
    // Each signer and the coordinator expand the string for the first pool, and its path holds the slowest signer.
    let (x, expand) = (&first.tally, first.expand.expect("an expansion"));
    let slowest = x.cpu.iter().copied().fold(0.0, f64::max);
    assert!(x.cpu.iter().all(|&cpu| cpu > expand / 8.0) && (x.coordinator_cpu - expand).abs() < expand / 8.0);
    assert!((x.wall - slowest).abs() < expand / 8.0);
    let x = &second.tally;
    assert!(second.expand.is_none() && x.cpu[1] == 0.0 && x.coordinator_cpu == 0.0 && x.wall < expand / 8.0);
}

#[test]
fn a_run_on_a_stock_signs_and_retires_as_the_plain_run_does() {
    let (per, seeds) = (2, Seeds::Run(1));
    for kind in [PLAIN, TOSSED, BOUND, LATE] {
        let form = Form { kind, level: 192 };
        // The attempts of block 0 miss the window. A run gives the signature, the rounds by phase and the bytes that a
        // signer then frees.
        let play = |stock: Option<usize>| {
            let (group, keys) = run::small_in(form, 5, per, 0);
            let change = |e: &mut [Fp]| {
                run::into_window(&group)(e);
                e[..per].iter_mut().for_each(|x| *x += Fp::from_i64(4 * group.follows.score.window));
            };
            let (mut meter, mut counts) = (Meter::new(5), Counts::default());
            let (signed, freed) = if form.bare() {
                let (ready, public) = pool::dealt(&group, &keys, 3, &[1; 32], &change).expect("a pool");
                let mut s = run::signers(&group, keys, ready);
                let signed = match stock {
                    None => run::sign(&mut meter, &group, &mut s, &public, &mut 0, b"m", seeds, &mut counts),
                    Some(size) => {
                        let (on, ahead) = ((&*group, &public), (&mut Stock::new(size), true));
                        run::sign_ahead(&mut meter, on, &mut s, ahead, (b"m", seeds), &mut counts)
                    }
                };
                (signed, moved(|| s.remove(0)))
            } else {
                use common::bound as run;
                let (ready, public) =
                    bound::pool::dealt(&group, &keys, 3, &[1; 32], &change).expect("a pool");
                let mut s = run::signers(&group, keys, ready);
                let signed = match stock {
                    None => run::sign(&mut meter, &group, &mut s, &public, &mut 0, b"m", seeds, &mut counts),
                    Some(size) => {
                        let (on, ahead) = ((&*group, &public), (&mut Stock::new(size), true));
                        run::sign_ahead(&mut meter, on, &mut s, ahead, (b"m", seeds), &mut counts)
                    }
                };
                (signed, moved(|| s.remove(0)))
            };
            assert_eq!((counts.blocks, counts.calls), (2, 1), "{form:?}");
            (signed.expect("a signature"), [meter.of(Offline).rounds, meter.of(Online).rounds], freed)
        };
        let (sig, [commits, online], freed) = play(None);
        assert_eq!(commits, 2);
        // Block 0 is retired at the Commit on block 1 under a stock of one, and at its Reveal under a stock of two.
        assert_eq!(play(Some(1)), (sig.clone(), [1, online + 1], freed), "{form:?}");
        assert_eq!(play(Some(2)), (sig, [2, online], freed), "{form:?}");
    }
}
