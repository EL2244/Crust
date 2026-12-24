//! Times the native work of the prime design. Results that do not vary go to standard output, and
//! times and memory to standard error.
//!
//!     prime-native epoch prime|recursive streamed|plain [ZERO_BITS]
//!     prime-native validator
//!     prime-native randomness

use prime_native::arena::peak_memory;
use prime_native::epoch::{self, Design, BLOCKS, PAYMENTS};
use prime_native::sort::EpochSort;
use prime_native::test_words::TestWords;
use prime_native::traffic::Traffic;
use prime_native::validator::{Times, Validator, EPOCH, HOLD};
use prime_native::window::Scatter;
use std::time::Instant;

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn usage() -> ! {
    eprintln!("epoch prime|recursive streamed|plain [ZERO_BITS] | validator | randomness");
    std::process::exit(2)
}

fn epoch_tree(args: &[String]) {
    let design = match args[0].as_str() {
        "prime" => Design::Prime,
        "recursive" => Design::Recursive,
        _ => usage(),
    };
    let zero_bits = args.get(2).map_or(Some(0), |s| s.parse().ok().filter(|b| *b < 64)).unwrap_or_else(|| usage());
    let n = PAYMENTS * design.words();
    let runs: Vec<epoch::Run> = match args[1].as_str() {
        "streamed" => {
            let mut sorter = EpochSort::new(n);
            (0..6).map(|_| epoch::streamed(design, &mut sorter, zero_bits)).collect()
        }
        "plain" => (0..4).map(|_| epoch::plain(design, zero_bits)).collect(),
        _ => usage(),
    };
    let name = format!("{} tree, {}, {n} words, {zero_bits} top bits zero", args[0], args[1]);
    println!("{name}: {:016x}, paths accepted", runs[0].check);
    let later = median(runs[1..].iter().map(|r| r.seconds).collect());
    let gib = peak_memory() as f64 / (1u64 << 30) as f64;
    eprintln!("{name}: first epoch {:.2} s, later epochs {later:.2} s, peak {gib:.2} GiB", runs[0].seconds);
}

/// Runs two epochs at ten payments a second, and reports the second, scaled to the mean load.
fn validate() {
    let mut key = TestWords::new(1 << 50, 0);
    let scatter = Scatter(std::array::from_fn(|_| key.limb()));
    let mut validator = Validator::new(0, u64::MAX / 2, scatter, 9 * PAYMENTS);
    let mut traffic = Traffic::new(PAYMENTS / BLOCKS);
    let (mut payments, mut stamps, mut window) = (0, 0, (0, 0));
    let mut anchor = validator.anchor();
    while validator.height() < 2 * EPOCH {
        if validator.height() == EPOCH {
            validator.times = Times::default();
            (payments, stamps) = (0, 0);
        }
        if validator.height() % EPOCH >= HOLD {
            anchor = validator.anchor();
        }
        let block = if validator.height() < HOLD { Vec::new() } else { traffic.block(anchor) };
        payments += block.iter().map(|s| s.covered.len()).sum::<usize>();
        stamps += block.len();
        window = validator.window_bytes();
        validator.accept(&block).unwrap();
    }
    let (words, index) = (window.0 as f64 / 1e9, window.1 as f64 / 1e9);
    println!("validator, second epoch: {payments} payments, {stamps} stamps, entry {:016x}", validator.anchor()[0]);
    println!("validator, window: {words:.2} GB of words, {index:.2} GB of index");
    let Times { bodies, names, window, anchors, trees } = validator.times;
    let scale = PAYMENTS as f64 / payments as f64;
    let [bodies, names, window, anchors, trees] = [bodies, names, window, anchors, trees].map(|t| t * scale);
    eprintln!(
        "validator, for {PAYMENTS} payments: bodies {bodies:.2} s, names {names:.2} s, window {window:.2} s, \
         anchors {anchors:.2} s, together {:.2} s; tree {trees:.2} s; peak {:.2} GB",
        bodies + names + window + anchors,
        peak_memory() as f64 / 1e9
    );
}

/// Times the drawing and hedging of one attempt's bytes.
fn randomness() {
    use prime_native::hedge::*;
    let sizes = Sizes::mergeable();
    let (Sizes { zone, mask_row, salts, salt_key, table }, draws) = (&sizes, sizes.draws());
    println!("draws: zone {zone}, mask row {mask_row}, salts {salts}, salt key {salt_key}, in all {draws} bytes");
    println!("table outside the zone: {table} bytes");
    let time = |work: &mut dyn FnMut()| {
        let once = |_| {
            let clock = Instant::now();
            work();
            clock.elapsed().as_secs_f64()
        };
        median((0..5).map(once).collect())
    };
    let mut tape = vec![1; draws];
    let mut sample = vec![1; draws / 8 / 16];
    let table = vec![1; *table];
    let system = time(&mut || from_system(&mut tape));
    let rdrand = 16.0 * time(&mut || from_rdrand(&mut sample));
    let rdseed = 16.0 * time(&mut || from_rdseed(&mut sample));
    let hedged = time(&mut || hedge(&[7; 32], &table, &[9; 32], &mut tape));
    eprintln!(
        "draws: getrandom {system:.3} s, RDRAND {rdrand:.2} s, RDSEED {rdseed:.2} s (both scaled from a sixteenth); \
         hedge, with the whole table as input, {hedged:.3} s; getrandom and hedge {:.2} s",
        system + hedged
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("epoch") if args.len() >= 3 => epoch_tree(&args[1..]),
        Some("validator") => validate(),
        Some("randomness") => randomness(),
        _ => usage(),
    }
}
