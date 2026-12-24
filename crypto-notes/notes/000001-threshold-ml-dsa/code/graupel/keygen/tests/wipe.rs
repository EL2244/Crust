//! A step leaves no copy of an uploader's mask in dead stack and makes no call on each thread of the pool, and a party's
//! state from round 23 on leaves no run of 16 old bytes of the stack in heap that the calling thread frees.
#![cfg(target_os = "linux")]
mod common;
#[path = "../../core/tests/common/search.rs"]
mod search;

use crate::common::{committee, identity};
use graupel_fhe::opening::LIMBS;
use graupel_keygen::claims::listed;
use graupel_keygen::draws::places::S;
use graupel_keygen::engine::Plain;
use graupel_keygen::rounds::{COIN, MASK, POINT, STORE, of_all};
use graupel_keygen::upload::{rows_in_order, t_part};
use graupel_keygen::{Committee, Coordinator, Party, Step, reference_string};
use harness::seed::Seeds;
use moulin_core::field::Fp;
use search::{Search, in_dead_stack, in_freed_heap, leave, sought};
use std::hint::black_box;
use std::os::unix::fs::FileExt;
use std::sync::mpsc::channel;
use std::time::Duration;

#[global_allocator]
static SEARCH: Search = Search;

#[test]
fn the_part_of_t_leaves_no_mask() {
    let mask = Vec::from_iter((0..S.len() as i64).map(|i| 8_380_417 * (i << 10) + 1_000_003 + 7 * i));
    let bytes = Vec::from_iter((0..4u32).flat_map(|i| (1_000_003 + 7 * i).to_le_bytes()));
    assert!(!in_dead_stack(sought(&[&bytes]), || drop(t_part(&[1; 32], &mask))));
    assert!(in_dead_stack(sought(&[&bytes]), || leave(&bytes)), "the control is found");
    // The product with A, which is the part of t for a mask with no second part.
    let first = Vec::from_iter(mask.iter().enumerate().map(|(i, &x)| if i < 1_280 { x } else { 0 }));
    let product = Vec::from_iter(t_part(&[1; 32], &first)[1_280..1_284].iter().flat_map(|x| x.to_le_bytes()));
    assert!(!in_dead_stack(sought(&[&product]), || drop(t_part(&[1; 32], &mask))));
}

#[test]
fn start_and_round_overwrite_their_own_stack() {
    let (seeds, bytes) = (Seeds::Fixed("vectors"), *b"a value that a call left behind.");
    let (told, own) = (committee(seeds, 2, 2), identity(seeds, 0));
    let (crs, task) = (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap().1);
    let mut party = Party::<Plain>::start(&crs, &own, &told, &[], &task, &[1; 64]).unwrap().0;
    // Both calls refuse at once, so that no deep call covers the value. The engine's rounds clear the stack themselves,
    // so the run is ended first.
    assert!(party.round(&crs, &[]).is_err());
    let other = Committee { threshold: 1, ..told };
    let left_after = |call: &mut (dyn FnMut() + Send)| {
        in_dead_stack(sought(&[&bytes]), || {
            leave(&bytes);
            call();
        })
    };
    assert!(left_after(&mut || ()), "the control is found");
    assert!(!left_after(&mut || assert!(party.round(&crs, &[]).is_err())));
    assert!(!left_after(&mut || assert!(
        Party::<Plain>::start(&crs, &own, &other, &[], &task, &[1; 64]).is_err()
    )));
}

#[test]
fn a_round_ends_while_a_job_holds_a_thread_of_the_pool() {
    let seeds = Seeds::Fixed("vectors");
    let told = committee(seeds, 2, 2);
    let (crs, task) = (reference_string(&told), Coordinator::<Plain>::start(&told).unwrap().1);
    let mut party = Party::<Plain>::start(&crs, &identity(seeds, 0), &told, &[], &task, &[1; 64]).unwrap().0;
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).stack_size(16 << 20).build().unwrap();
    let ((tell, told), (answer, answered)) = (channel(), channel());
    // One job holds a thread until the round has ended, or for a minute. The round refuses its reply at once, so the
    // test reads the code around a step alone.
    let started = tell.clone();
    pool.spawn(move || {
        started.send(false).unwrap();
        tell.send(answered.recv_timeout(Duration::from_secs(60)).is_ok()).unwrap();
    });
    told.recv().unwrap();
    assert!(pool.install(|| party.round(&crs, &[])).is_err());
    _ = answer.send(());
    assert!(told.recv().unwrap(), "the round waited for the job");
}

const PAINT: u8 = 0xa5;

/// Runs a call on a painted stack.
fn painted<T>(call: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn paint() {
        black_box(&mut [PAINT; 1 << 19]);
    }
    #[inline(never)]
    fn below<T>(call: impl FnOnce() -> T) -> T {
        call()
    }
    paint();
    below(call)
}

/// The rounds from 22 on at whose reply a freed block holds 16 bytes of paint. The host moves the party after each
/// call, and Stored at the end, so that the blocks that held them are searched too.
fn rounds_with_paint() -> Vec<usize> {
    let seeds = Seeds::Fixed("vectors");
    let told = committee(seeds, 2, 2);
    let crs = reference_string(&told);
    let (mut coordinator, task) = Coordinator::<Plain>::start(&told).unwrap();
    let start =
        |i| Party::<Plain>::start(&crs, &identity(seeds, i), &told, &[], &task, &seeds.get("fresh", i, 0));
    let started = (0..2).map(|i| painted(|| start(i)).unwrap());
    let (mut parties, mut messages): (Vec<_>, Vec<_>) =
        started.map(|(party, message)| (Some(Box::new(party.with_trial(None))), message)).unzip();
    let mut found = Vec::new();
    for round in 0.. {
        for place in coordinator.owing() {
            coordinator.take(place, &messages[place]).unwrap();
        }
        let replies = coordinator.close(&crs).unwrap();
        if replies.last {
            return found;
        }
        for place in 0..2 {
            let (reply, mut kept) = (replies.to(place), None);
            let mut call = || {
                let mut party = parties[place].take().unwrap();
                messages[place] = match painted(|| party.round(&crs, &reply)).unwrap() {
                    Step::Send(message) => message,
                    Step::Listen => Vec::new(),
                    Step::Store(stored) => {
                        kept.insert(black_box(stored).admit(&[]).unwrap()).tags.sent().to_vec()
                    }
                };
                parties[place] = Some(black_box(Box::new(*black_box(party))));
            };
            if round < 22 {
                call();
            } else if in_freed_heap(sought(&[&[PAINT; 16]]), call) > 0 {
                found.push(round);
            }
        }
    }
    unreachable!()
}

#[test]
fn a_late_state_leaves_no_run_of_old_bytes_of_the_stack() {
    let empty = || {
        let mut place = None::<[u8; 256]>;
        black_box(&mut place);
        drop(black_box(Box::new(place)));
    };
    assert_eq!(in_freed_heap(sought(&[&[PAINT; 16]]), || painted(empty)), 1, "the control is found");
    // Earlier steps of a call write over some of the paint, so the size bounds what lies in line.
    assert!(size_of::<Party<Plain>>() <= 96);
    let thread = std::thread::Builder::new().stack_size(16 << 20);
    assert_eq!(thread.spawn(rounds_with_paint).unwrap().join().unwrap(), [0; 0]);
}

/// Whether these bytes of the process's memory hold four bytes of paint in a row.
fn holds_paint(from: u64, count: usize) -> bool {
    let mut bytes = vec![0; count];
    std::fs::File::open("/proc/self/mem").unwrap().read_exact_at(&mut bytes, from).unwrap();
    bytes.windows(4).any(|run| run == [PAINT; 4])
}

#[test]
fn lists_with_padding_are_formed_on_clean_stack() {
    fn clean<T>(list: Vec<T>) -> bool {
        !holds_paint(list.as_ptr() as u64, size_of_val(&list[..]))
    }
    let padded = || {
        let mut entry = None::<[u8; 256]>;
        black_box(&mut entry);
        vec![entry]
    };
    assert!(!clean(painted(padded)), "the control is found");
    assert!((MASK..=STORE).all(|round| clean(painted(|| of_all(round)))));
    assert!(clean(painted(rows_in_order)));
}

#[test]
fn the_listed_values_overwrite_their_stack() {
    let (coin, points) = ([Fp::ONE; COIN], vec![1; LIMBS * POINT]);
    // The range lies below the frames of the call and of the search.
    let left = || holds_paint(std::ptr::from_ref(&coin) as u64 - (14 << 10), 3 << 10);
    painted(|| ());
    assert!(left(), "the control is found");
    painted(|| drop(listed(&[1; 64], &coin, &points)));
    assert!(!left());
}

#[test]
#[cfg(feature = "parallel")]
fn a_job_overwrites_its_stack_past_the_calls_of_the_dealer() {
    use graupel_keygen::draws::places::{GAMMA, SECRETS};
    let (xi, gamma) = (vec![1; SECRETS], vec![1; GAMMA]);
    let pool = rayon::ThreadPoolBuilder::new().num_threads(1).stack_size(16 << 20).build().unwrap();
    pool.install(|| {
        let here = 0u8;
        // The range lies below the 64 kB that the dealer overwrites, and within the 128 kB of a job.
        let left = || holds_paint(std::ptr::from_ref(black_box(&here)) as u64 - (124 << 10), 28 << 10);
        painted(|| ());
        assert!(left(), "the control is found");
        painted(|| drop(graupel_keygen::upload::rows(&xi, &gamma, &[5; graupel::table::SEED], &[])));
        assert!(!left());
    });
}
