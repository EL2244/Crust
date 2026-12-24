//! Counts of Rate over all 4,096 trials: each file of the 15 keys on the 28 rows, four turns of v0 after each miss, and
//! the poorer and changed files of Table 6 on rows 12 and 26, under key 1.
use crate::{KEYS, Row, centred_rows, kept, matrix, read, spread};
use glaze::centred::{self, File, TRIALS};
use glaze::steer::Table;

const HEAD: usize = 618_304;

fn count(key: u8, bytes: &[u8], row: &Row) -> i64 {
    let (public, file) = (matrix(row.format, key), File::read(bytes).expect("a file"));
    let mut table = Table::centred(&public, row.dev2, glaze::params::derive(row).cell, file);
    let bd = centred::digest(&public.rho, bytes);
    (0..TRIALS).filter(|&r| centred::trial(&mut table, row, &bd, r as u16).0).count() as i64
}

/// The file with X v0 in place of v0.
fn turned(bytes: &[u8]) -> Vec<u8> {
    let last = File::read(bytes).expect("a file").v0()[255];
    [&bytes[..HEAD], &(-last).to_le_bytes()[..3], &bytes[HEAD..bytes.len() - 3]].concat()
}

pub fn run(folder: &str) {
    let mut files: Vec<(String, u8, Vec<u8>, bool)> = Vec::new();
    for key in KEYS.into_iter().filter(|&k| kept("keys", k as i64)) {
        for name in [key.to_string(), format!("{key}-crate")] {
            files.push((name.clone(), key, read(folder, &name), true));
        }
    }
    if kept("keys", 1) {
        for name in ["1-shortest", "1-three-stages", "1-two-stages", "1-size-reduced"] {
            files.push((name.into(), 1, read(folder, name), false));
        }
        // The low bit of Y[300][10], and of Dual[300][10].
        for (name, at) in [("1-bit-of-y", 225_088 + 768 * 300 + 30), ("1-bit-of-dual", 128 * 300 + 5)] {
            files.push((name.into(), 1, read(folder, "1"), false));
            files.last_mut().expect("a file").2[at] ^= 1;
        }
        files.push(("1-no-v0".into(), 1, [&read(folder, "1")[..HEAD], &[0; 768]].concat(), false));
        files.push(("2-under-key-1".into(), 1, read(folder, "2"), false));
    }
    let rows = |all: bool| centred_rows().filter(move |r| all || r.number == 12 || r.number == 26);
    let jobs: Vec<_> = files.iter().flat_map(|f| rows(f.3).map(move |row| (f, row))).collect();
    // The crate often finds the same vector, and such a file runs once.
    let n = rows(true).count();
    let run = |at: usize| (jobs[at].0.1, &jobs[at].0.2, jobs[at].1.number);
    let same = |at: usize| at >= n && run(at - n) == run(at);
    let places: Vec<usize> = (0..jobs.len()).collect();
    let mut counts =
        spread(&places, |&at| if same(at) { 0 } else { count(jobs[at].0.1, &jobs[at].0.2, &jobs[at].1) });
    places.iter().filter(|&&at| same(at)).for_each(|&at| counts[at] = counts[at - n]);
    println!(
        "# file, row, count of 4,096, bar; after a miss of a true file, the counts after one to four turns of v0"
    );
    let mut turns = Vec::new();
    for (at, _) in jobs.iter().enumerate().filter(|(at, (f, row))| f.3 && counts[*at] < row.bar) {
        let mut bytes = jobs[at].0.2.clone();
        for _ in 0..4 {
            bytes = turned(&bytes);
            turns.push((at, bytes.clone()));
        }
    }
    let again = spread(&turns, |(at, bytes)| count(jobs[*at].0.1, bytes, &jobs[*at].1));
    for (at, (f, row)) in jobs.iter().enumerate() {
        let after = turns.iter().zip(&again).filter(|x| x.0.0 == at).map(|x| format!(" {}", x.1));
        println!("{} {} {} {}{}", f.0, row.number, counts[at], row.bar, after.collect::<String>());
    }
}
