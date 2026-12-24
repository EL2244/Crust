//! A dealing leaves nothing that follows its secrets on its own stack, on those of the engine's pool or in freed heap.
#![cfg(all(target_os = "linux", feature = "parallel"))]
#[path = "../../../common/ct/tests/support/left.rs"]
#[allow(dead_code)]
mod left;
#[path = "common/pool.rs"]
mod pool;
#[path = "common/search.rs"]
mod search;

use graupel::dealer::{Secrets, deal, deal_with, error};
use graupel::table::uniform_half;
use graupel_fhe::adjoint::Adjoint;
use graupel_fhe::dealer::Dealer;
use graupel_fhe::table::{Row, RowKind, main_rows};
use std::sync::mpsc::channel;
use std::time::Duration;

#[global_allocator]
static WATCH: pool::Watch = pool::Watch;

fn deal_on(seed: &[u8; 64], engine: &mut dyn FnMut(&Secrets, &mut Vec<u8>)) {
    drop(deal_with(2, 3, seed, engine));
}

/// One row of each kind, on uniform halves that do not follow the seed.
fn rows(secrets: &Secrets, seed: &[u8; 64]) -> Vec<Vec<u32>> {
    let dealer = Dealer::new(&secrets.main, &secrets.opening, &secrets.signing, &secrets.gamma);
    let stored = |row: Row| {
        let drawn = error(seed, &row);
        let small = if row.kind == RowKind::Seed { &secrets.seed_values[0] } else { &*drawn };
        dealer.stored(&row, &uniform_half(&[3; 32], &row), small)
    };
    main_rows().into_iter().filter(|row| row.number == 0).map(stored).collect()
}

#[test]
fn a_job_that_waits_for_a_dealing_does_not_stall_it() {
    let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    let ((started, running), (end, ended), (done, dealt)) = (channel(), channel::<()>(), channel());
    pool.spawn(move || {
        started.send(()).unwrap();
        _ = ended.recv();
    });
    running.recv().unwrap();
    let in_time = std::thread::scope(|scope| {
        scope.spawn(|| {
            pool.install(|| deal_on(&[7; 64], &mut |secrets, _| drop(rows(secrets, &[7; 64]))));
            done.send(()).unwrap();
        });
        let in_time = dealt.recv_timeout(Duration::from_secs(300)).is_ok();
        drop(end);
        in_time
    });
    assert!(in_time);
}

#[test]
fn main_rows_leave_nothing_that_follows_the_secrets() {
    pool::apart("on_one_thread");
}

#[test]
#[ignore = "the test above runs it in a process of its own"]
fn on_one_thread() {
    pool::nothing_follows_the_secrets(deal_on, rows);
    // Eleven public factors are zero. The list of keys, whose unset bytes come from a stack, is wiped, and so are the
    // four secrets of a dealer.
    let s = Secrets::draw(&[1; 64]);
    assert_eq!(pool::wiped_blocks(Dealer::new(&s.main, &s.opening, &s.signing, &s.gamma)), 11 + 1 + 4);
    assert_eq!(pool::wiped_blocks(Adjoint::new()), 11 + 1);
}

#[test]
fn a_whole_dealing_frees_no_copy_and_clears_all_stacks() {
    let (seed, rows) = ([9; 64], main_rows());
    let (s, first, last) =
        (Secrets::draw(&seed), error(&seed, &rows[0]), error(&seed, &rows[rows.len() - 1]));
    let lists = [&s.main, &s.opening, &s.signing, &s.gamma, &s.lock_keys, &s.seed_values[0], &*first, &*last];
    let (mut found, mut own, mut dealt) = (0, None, None);
    let whole = || own = Some(left::left(|| dealt = Some(deal(2, 3, &seed))));
    let left = pool::left_after(|| found = pool::freed_copies(lists.map(|list| &list[..]), whole));
    assert_eq!(found, 0);
    // The frames of a wipe itself lie below what it overwrites.
    assert!(left < 64, "{left} bytes are left");
    // The public part of the result stays in the frame of the caller.
    assert!(own.as_ref().is_some_and(|own| own.short == 0 && own.bytes < 1_024), "{own:?}");
    let copy = || _ = rayon::broadcast(|_| drop(std::hint::black_box(s.main.clone())));
    assert_eq!(pool::freed_copies(lists.map(|list| &list[..]), copy), 1, "the control is found");
}
