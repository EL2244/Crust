//! No call that takes a secret leaves a word that follows it on the caller's stack or on a thread of the pool. The test
//! reads both stacks through the file of the process's memory, on each kernel.
#![cfg(target_os = "linux")]
mod common;
#[path = "common/kernels.rs"]
mod kernels;

use common::Rng;
use graupel_fhe::dealer::{self, Dealer};
use graupel_fhe::nonce::NonceReader;
use graupel_fhe::opening::{self, LIMBS, LOCK_KEY_LEN, ROW, Ring, Words};
use graupel_fhe::table::{Row, lock_rows, main_rows};
use graupel_fhe::{DEGREE, POLYS};
use std::hint::black_box;
use std::os::unix::fs::FileExt;

/// The bytes of each stack that are painted and read.
const DEPTH: usize = 1 << 20;
const PAINT: u8 = 0xa5;

#[inline(never)]
fn paint() {
    black_box(&mut [PAINT; DEPTH + 8192]);
}

/// Paints the stack of this thread, and gives the address from which it is read.
#[inline(never)]
fn painted() -> usize {
    let here = 0u8;
    paint();
    black_box(&raw const here) as usize / 8 * 8
}

/// Runs a call below some room, which the read of the stack then takes for its own frames.
#[inline(never)]
fn below_room(call: &dyn Fn()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(call)();
    black_box(&room);
}

/// The caller's stack and that of the pool's one thread after a call.
fn stacks(call: &dyn Fn()) -> [Vec<u8>; 2] {
    let (memory, mut read) =
        (std::fs::File::open("/proc/self/mem").unwrap(), [vec![0; DEPTH], vec![0; DEPTH]]);
    #[cfg(feature = "parallel")]
    let pool = rayon::broadcast(|_| painted())[0];
    let own = painted();
    below_room(call);
    memory.read_exact_at(&mut read[0], (own - DEPTH) as u64).unwrap();
    // The thread falls asleep first, so that its own frames are the same in each run.
    #[cfg(feature = "parallel")]
    std::thread::sleep(std::time::Duration::from_millis(20));
    #[cfg(feature = "parallel")]
    memory.read_exact_at(&mut read[1], (pool - DEPTH) as u64).unwrap();
    read
}

/// The set of secrets in each run. The order has no period, which the allocator's own states could share.
const ORDER: [usize; 6] = [0, 0, 1, 0, 1, 1];

/// The count of words of 4 bytes that repeat with the secrets and change with them. Addresses change from run to run,
/// so they count as zero. A thread that waits for work writes its frames in some runs alone, so a word that is zero or
/// paint in a run does not count.
fn follow(runs: [&Vec<u8>; 6]) -> usize {
    let plain =
        |w: &[u8; 8]| Some(u64::from_le_bytes(*w)).filter(|x| !(1 << 46..1 << 48).contains(x)).unwrap_or(0);
    let halves = |w: &[u8; 8]| [plain(w) as u32, (plain(w) >> 32) as u32];
    let runs = runs.map(|run| Vec::from_iter(run.as_chunks().0.iter().flat_map(halves)));
    let written = |x: u32| x != 0 && x != u32::from_le_bytes([PAINT; 4]);
    let follows = |&k: &usize| {
        let each = [runs[0][k], runs[5][k]];
        each[0] != each[1] && each.into_iter().all(written) && (0..6).all(|r| runs[r][k] == each[ORDER[r]])
    };
    (0..runs[0].len()).filter(follows).count()
}

struct Secrets {
    main: Vec<i64>,
    square: Vec<i64>,
    opening: Vec<i64>,
    signing: Vec<i64>,
    gamma: Vec<i64>,
    lock_key: Vec<i64>,
    error: Vec<i64>,
    dealer: Dealer,
    /// A share in slots, and values at the places of a lock key.
    share: Words,
    read: Words,
}

fn secrets(seed: u64, ring: &Ring) -> Secrets {
    let mut r = Rng(seed);
    let (main, square, opening) = (r.small(DEGREE, 1), r.small(DEGREE, 1 << 36), r.small(opening::DEGREE, 1));
    let (signing, gamma, lock_key) =
        (r.small(POLYS * ROW, 4), r.small(ROW / 2, 1 << 30), r.small(LOCK_KEY_LEN, 1));
    let share = ring.from_integers(&r.small(opening::DEGREE, 1 << 60));
    Secrets {
        dealer: Dealer::linear(&main, &square, &opening, &signing, &gamma),
        read: ring.lock_coefficients(&share),
        error: r.error(DEGREE),
        main,
        square,
        opening,
        signing,
        gamma,
        lock_key,
        share,
    }
}

type Call<'a> = (String, Box<dyn Fn(&Secrets) + Sync + 'a>);

fn call<'a, T>(name: &str, work: impl Fn(&Secrets) -> T + Sync + 'a) -> Call<'a> {
    (name.into(), Box::new(move |s| drop(black_box(work(s)))))
}

/// The names of the calls after which a word follows the secrets, with the counts on both stacks.
fn left(calls: &[Call], sets: &[Secrets; 2]) -> Vec<(String, [usize; 2])> {
    let read = || {
        let each = calls.iter().map(|(name, work)| {
            let once = || {
                let runs = ORDER.map(|k| stacks(&|| work(&sets[k])));
                let reach =
                    [0, 1].map(|t| DEPTH - runs[0][t].iter().position(|&x| x != PAINT).unwrap_or(DEPTH));
                (reach, [0, 1].map(|t| follow(runs.each_ref().map(|run| &run[t]))))
            };
            // On a busy machine a state of the waiting thread can match the order by chance, but not each time.
            let (reach, mut count) = once();
            for _ in 0..2 {
                if count != [0, 0] {
                    let again = once().1;
                    count = [0, 1].map(|t| count[t].min(again[t]));
                }
            }
            println!("{name}: written down to {reach:?}, words that follow {count:?}");
            (name.clone(), count)
        });
        each.filter(|(_, count)| *count != [0, 0]).collect()
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}

/// Leaves a copy some way down the stack, for a control.
#[inline(never)]
fn leave(words: &[u32]) {
    let mut room = [0u32; 4096];
    room[..words.len()].copy_from_slice(words);
    black_box(&mut room);
}

#[test]
fn calls_on_secrets_leave_nothing_on_a_stack() {
    if !kernels::chosen("calls_on_secrets_leave_nothing_on_a_stack") {
        return;
    }
    // One thread, so that runs repeat.
    #[cfg(feature = "parallel")]
    rayon::ThreadPoolBuilder::new().num_threads(1).stack_size(8 << 20).build_global().unwrap();
    let (ring, reader, mut r) = (&Ring::new(), &NonceReader::new(), Rng(1));
    let sets = [secrets(2, ring), secrets(3, ring)];
    let with_half = |row: Row| (Rng(4).uniform(&row), row);
    let main = Vec::from_iter(main_rows().into_iter().filter(|row| row.number == 0).map(with_half));
    let lock = Vec::from_iter(lock_rows().into_iter().take(4).map(with_half));
    let words = |count: usize, r: &mut Rng| Vec::from_iter((0..count).map(|_| r.below(1 << 27) as u32));
    let (public, nonces) = (&words(LIMBS * opening::DEGREE, &mut r), &words(4 * LIMBS * DEGREE, &mut r));
    let matrix = &ring.multipliers(&[vec![vec![-384; ROW]; 4]], &[1; 4]);
    let changed = |change: fn(&Ring, &mut [u32], &[u32])| {
        move |s: &Secrets| {
            let mut a = Words::new(public.clone());
            change(ring, &mut a, &s.share);
        }
    };
    let mut calls = vec![
        call("new", |s| Dealer::new(&s.main, &s.opening, &s.signing, &s.gamma)),
        call("linear", |s| Dealer::linear(&s.main, &s.square, &s.opening, &s.signing, &s.gamma)),
        // The three sizes come back by value, so the test clears the frame that takes them.
        call("main_key_sizes", |s| ct::wiping::<256, _>(|| black_box(dealer::main_key_sizes(&s.main)).len())),
        call("main_key_fits", |s| dealer::main_key_fits(&s.main)),
        call("opening_key_fits", |s| dealer::opening_key_fits(&s.opening)),
        call("spread", |s| dealer::spread(&s.lock_key)),
        call("residues", |s| dealer::residues(&s.square, opening::PRIMES[0])),
        call("from_integers", |s| ring.from_integers(&s.square[..opening::DEGREE])),
        call("from_residues", |s| ring.from_residues(&s.share)),
        call("residues of slots", |s| ring.residues(&s.share, opening::DEGREE)),
        call("plain", |s| ring.plain(&s.share)),
        call("from_plain", |s| ring.from_plain(&s.share)),
        call("mul", |s| ring.mul(public, &s.share)),
        call("add", changed(|ring, a, b| ring.add(a, b))),
        call("subtract", changed(|ring, a, b| ring.subtract(a, b))),
        call("scale", |s| ring.scale(&mut s.share.clone(), &[3; LIMBS])),
        call("combine", |s| ring.combine(std::slice::from_ref(&s.share), &[[5; LIMBS]])),
        call("fractions", |s| ring.fractions(&s.share, 1_280)),
        call("residue_fractions", |s| ring.residue_fractions(&s.read)),
        call("lock_coefficients", |s| ring.lock_coefficients(&s.share)),
        call("multiply_columns", |s| ring.multiply_columns(matrix, std::slice::from_ref(&s.read))),
        call("nonce shares", |s| reader.shares(nonces, &s.share, true)),
    ];
    for (half, row) in &main {
        calls.push(call(row.kind.label(), move |s| s.dealer.stored(row, half, &s.error)));
    }
    for (half, row) in &lock {
        let error = |s: &'_ Secrets| s.error[..opening::DEGREE].to_vec();
        calls
            .push(call("lock_row", move |s| dealer::lock_row(row, &s.opening, &s.lock_key, half, &error(s))));
        calls.push(call("lock_row_linear", move |s| {
            dealer::lock_row_linear(row, &s.opening, &s.lock_key, &s.square[..opening::DEGREE], half)
        }));
    }
    assert_eq!(left(&calls, &sets), []);

    // The controls: one word that a call leaves on its own stack, and on that of the pool.
    assert_eq!(left(&[call("own", |s| leave(&s.share[..1]))], &sets), [("own".into(), [1, 0])]);
    #[cfg(feature = "parallel")]
    assert_eq!(
        left(&[call("pool", |s| rayon::broadcast(|_| leave(&s.share[..1])))], &sets),
        [("pool".into(), [0, 1])]
    );
}
