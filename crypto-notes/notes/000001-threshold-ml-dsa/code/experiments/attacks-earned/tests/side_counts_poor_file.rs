//! A file that passes the test of an honest coordinator and wastes attempts and responses, on earned responses. All
//! parties and the coordinator run the crate unchanged, and only the maker of the file is hostile. The control is the
//! true file. The rows are those of the specification with a short key check. Each play has a key of its own, on the
//! matrix of the stored file or on a new matrix with a file from Glaze's maker. Attempts are those of the sessions that a
//! signature used. A share is wasted if the true file does without it, and it stands with its standard error.
//! The long plays run by cargo test --release -p attacks-earned --test side_counts_poor_file -- --ignored NAME, each in
//! ten to fifteen minutes on four cores.
#[path = "common/earned.rs"]
mod common;
#[path = "common/side_counts_file.rs"]
mod maker;

use attacks_earned::{compare, source};
use common::Keys;
use common::world::{LEAD, World};
use harness::Meter;
use harness::seed::Seeds;
use maker::{STORED, spread};
use rime_earned::{Coordinator, File, Row};

const LINES: &str = include_str!("../results/side-counts-poor-file.txt");
/// The worlds that share the signatures. Each signs under both files in turn, and half of them start with the poor one.
const WORLDS: u64 = 4;

/// Signatures under each of two files in a new world. For each it gives the attempts of the sessions that it used, and
/// the responses of one signer.
fn sign(keys: &Keys, files: [&[u8]; 2], seeds: Seeds, count: u64) -> [Vec<[u64; 2]>; 2] {
    let (g, mut w) = (keys.group(), World::new(keys, files[0], seeds, 0));
    let (n, k) = (g.row().parties(), g.row().attempts() as u64);
    files.map(|b| {
        *w.coordinator = Coordinator::new(keys.group(), File::install(&g, b).unwrap()).unwrap();
        let set = w.last_set();
        w.meet(set);
        for host in w.hosts.iter_mut().flatten() {
            host.install(&LEAD, g.gid(), b).unwrap();
        }
        let one = |x: u64| {
            let before = (w.used, w.asks);
            w.sign(&mut Meter::new(n), set, b"", &x.to_le_bytes()).unwrap();
            [(w.used - before.0) * k, w.asks - before.1]
        };
        let spent = (0..count).map(one).collect();
        // Spare sessions name this file, so they end here.
        while let Some(spare) = w.stock.pop_front() {
            w.expire(set, &spare.1);
        }
        spent
    })
}

fn play(row: u8, key: u64, signatures: u64) {
    let keys =
        Keys::make(&mut Meter::new(Row::find(row).unwrap().parties()), row, Seeds::Run(key), 1).unwrap();
    let (g, truth) = (keys.group(), if row > 96 { STORED.to_vec() } else { keys.file(4) });
    let rate = |b: &[u8], seeds: &[[u8; 32]]| {
        let file = File::install(&g, b).unwrap();
        Vec::from_iter(seeds.iter().map(|x| file.rate(&g, x).unwrap()))
    };
    let sums = |b: &[u8], seed: &[u8; 32]| rate(b, &[*seed]).pop().map(|r| (r.hints, r.squares, r.largest));
    let poor = maker::poor(&truth, g.public_key(), |b, seed| sums(b, seed).unwrap());
    let files = [&truth[..], &poor[..]];
    let seeds = |n: u64| Vec::from_iter((50 * n..50 * n + 50).map(|x| source("rate", 0, x)));
    let rates = files.map(|b| Vec::from_iter(spread(20, |n| rate(b, &seeds(n))).into_iter().flatten()));
    let passes = rates.each_ref().map(|r| r.iter().filter(|x| x.passes()).count());
    let name = match row {
        97.. => format!("earned row {}, key {key}, {signatures} signatures", row - 96),
        _ => format!("earned row {} on a new matrix, key {key}, {signatures} signatures", row - 64),
    };
    let mut lines = vec![format!("Rate passes on {} seeds of 1000, against {}", passes[1], passes[0])];
    if signatures == 0 {
        let hints = |at: usize| (rates[at].iter().map(|x| x.hints).sum::<u64>() / 10) >> 25;
        let squares = |at: usize| (rates[at].iter().map(|x| x.squares).sum::<u64>() / 10) >> 46;
        let (a, b, c, d) = (hints(1), squares(1), hints(0), squares(0));
        lines.push(format!("hints fill {a}% of their bound and squares {b}%, against {c}% and {d}%"));
        return compare(&name, &lines, LINES);
    }
    let turned = |n: usize| [files[n % 2], files[1 - n % 2]];
    let spent =
        spread(WORLDS, |n| sign(&keys, turned(n as usize), Seeds::Run(100 * key + n), signatures / WORLDS));
    let under = |at: usize| spent.iter().enumerate().flat_map(move |(n, x)| &x[(n + at) % 2]);
    let sum = |at: usize, what: usize| under(at).map(|x| x[what]).sum::<u64>();
    let wasted = |what: usize| {
        let (n, means) = (signatures as f64, [0, 1].map(|at| sum(at, what) as f64 / signatures as f64));
        let spread = |at: usize| under(at).map(|x| (x[what] as f64 / means[at] - 1.0).powi(2)).sum::<f64>();
        let (share, error) = (means[0] / means[1], (spread(0) + spread(1)).sqrt() / n);
        let (bad, good) = (sum(1, what), sum(0, what));
        format!("{bad} against {good}, {:.0} ± {:.0}% wasted", 100.0 - 100.0 * share, 100.0 * share * error)
    };
    lines.extend([format!("attempts {}", wasted(0)), format!("responses {}", wasted(1))]);
    compare(&name, &lines, LINES);
}

/// The file and its test alone.
#[test]
fn a_poor_file_passes() {
    play(97, 4, 0);
}
macro_rules! long {
    ($($name:ident: $row:expr, $key:expr, $signatures:expr;)*) => {$(
        #[test]
        #[ignore = "time"]
        fn $name() {
            play($row, $key, $signatures);
        }
    )*};
}
long! {
    row_1_key_1: 97, 1, 300;
    row_1_key_2: 97, 2, 300;
    row_1_key_3: 97, 3, 300;
    row_1_new_matrix_key_1: 65, 1, 260;
    row_1_new_matrix_key_2: 65, 2, 260;
    row_5_key_1: 101, 1, 300;
    row_5_key_2: 101, 2, 300;
    row_10_key_1: 106, 1, 300;
    row_10_key_2: 106, 2, 300;
}
