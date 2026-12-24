//! What the examples named counts share. Each prints one line for each batch of 32 attempts: the number of the key, the
//! number of the batch, the 64 range bits, and for each attempt one letter and two digits. The letters are v (void),
//! n (no challenge), r (refused), a (accepted, with no signature) and s (signed). The digits place the opened value: in
//! an eighth of [0, P), and in an eighth of a cell of 2^37 values. A batch that ended by chance gives the word ended.
//! calc/security/statistics-crates.py reads the lines.
use moulin_core::dist::CELL_LOG;
use moulin_core::field::{Fp, P};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub const ATTEMPTS: usize = 32;

/// The range bits among the coordinator's messages to one party: the one run of values mod P that are bits, most of
/// them 1. With k values to a polynomial, attempt i takes slot i mod k of the two candidates of group i / k.
pub fn range_bits(messages: &[Vec<u8>], k: usize) -> String {
    let count = 2 * k * ATTEMPTS.div_ceil(k);
    let bit = |message: &[u8], at: usize| message[at / 8] >> (at % 8) & 1;
    let value =
        |message: &[u8], at: usize| (1..44).all(|j| bit(message, at + j) == 0).then(|| bit(message, at));
    let run = |message: &[u8], at: usize| -> Option<Vec<u8>> {
        let bits: Vec<u8> = (0..count).map(|j| value(message, at + 44 * j)).collect::<Option<_>>()?;
        (bits.iter().filter(|&&b| b == 1).count() > ATTEMPTS).then_some(bits)
    };
    let starts = |message: &Vec<u8>| (0..(8 * message.len() + 4).saturating_sub(44 * count)).step_by(4);
    let found = Vec::from_iter(messages.iter().flat_map(|m| starts(m).filter_map(|at| run(m, at))));
    assert_eq!(found.len(), 1, "one run of values holds the range bits");
    let place = |j: usize| k * (2 * (j / 2 / k) + j % 2) + j / 2 % k;
    (0..2 * ATTEMPTS).map(|j| char::from(b'0' + found[0][place(j)])).collect()
}

/// The line of a batch, from its range bits and, for each attempt that is not void, what it opened: the value, whether
/// the test accepted and whether a signature came.
pub fn line(bits: &str, live: &[u8], seen: &[Option<(Fp, bool, bool)>]) -> String {
    let (mut letters, mut digits) = (['v'; ATTEMPTS], [['-'; ATTEMPTS]; 2]);
    for (&a, seen) in live.iter().zip(seen) {
        letters[a as usize] = match *seen {
            None => 'n',
            Some((_, false, _)) => 'r',
            Some((_, true, false)) => 'a',
            Some((_, true, true)) => 's',
        };
        if let Some((v, ..)) = seen {
            digits[0][a as usize] = char::from(b'0' + (8 * v.value() / P) as u8);
            digits[1][a as usize] = char::from(b'0' + (v.value() >> (CELL_LOG - 3) & 7) as u8);
        }
    }
    let void = |a: usize| &bits[2 * a..2 * a + 2] == "00";
    assert!((0..ATTEMPTS).all(|a| void(a) == (letters[a] == 'v')), "an attempt is void if both bits are 0");
    let [range, cell] = digits.map(String::from_iter);
    format!("{bits} {} {range} {cell}", String::from_iter(letters))
}

/// Runs the keys from first on, count of them, on all cores or on METER_THREADS of them, and prints their lines in the order of the keys.
pub fn spread(first: u64, count: u64, key: impl Fn(u64) -> Vec<String> + Sync) {
    let (next, done) = (AtomicU64::new(first), Mutex::new(Vec::new()));
    let work = || {
        for k in std::iter::repeat_with(|| next.fetch_add(1, Relaxed)).take_while(|&k| k < first + count) {
            let lines = key(k);
            done.lock().unwrap().push((k, lines));
        }
    };
    let cores = std::env::var("METER_THREADS")
        .map_or(std::thread::available_parallelism().unwrap().get(), |n| n.parse().unwrap());
    std::thread::scope(|scope| {
        for _ in 0..cores {
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).unwrap();
        }
    });
    let mut done = done.into_inner().unwrap();
    done.sort();
    for (k, lines) in done {
        lines.iter().enumerate().for_each(|(b, line)| println!("{k} {b} {line}"));
    }
}

/// The numbers among the arguments, after the first word.
pub fn numbers<const K: usize>() -> [u64; K] {
    let all = Vec::from_iter(std::env::args().skip(2).map(|word| word.parse().expect("a number")));
    all.try_into().expect("T, N, the first key, the count of keys and the count of batches for each")
}
