//! What the plays against unaided Moulin and its variants share: linear systems modulo q, the judge of a key, and the
//! line that a play prints.
#![forbid(unsafe_code)]

use harness::stock;
use resets::NEVER;
use resets::algebra::forge;

/// The modulus of ML-DSA.
pub const Q: u64 = 8_380_417;

/// x modulo q.
pub fn modulo(x: i128) -> u64 {
    x.rem_euclid(Q.into()) as u64
}

fn inverse(x: u64) -> u64 {
    (0..23).rev().fold(1, |r, bit| if (Q - 2) >> bit & 1 == 1 { r * r % Q * x % Q } else { r * r % Q })
}

/// Rows of coefficients modulo q, each with its right side last. It gives the solution that the first independent rows
/// fix, if the rank is full, and the count of other rows that contradict it.
pub fn solve(mut rows: Vec<Vec<u64>>) -> Option<(Vec<u64>, usize)> {
    let unknowns = rows[0].len() - 1;
    for column in 0..unknowns {
        let pivot = (column..rows.len()).find(|&i| rows[i][column] != 0)?;
        rows.swap(column, pivot);
        let factor = inverse(rows[column][column]);
        let scaled = Vec::from_iter(rows[column][column..].iter().map(|&x| x * factor % Q));
        for row in &mut rows {
            let factor = Q - row[column];
            row[column..].iter_mut().zip(&scaled).for_each(|(x, &y)| *x = (*x + factor * y) % Q);
        }
        rows[column][column..].copy_from_slice(&scaled);
    }
    let wrong = rows[unknowns..].iter().filter(|row| row[unknowns] != 0).count();
    Some((rows[..unknowns].iter().map(|row| row[unknowns]).collect(), wrong))
}

/// Whether these 1,280 values modulo q and the public key sign a message that nobody approved, for all stock verifiers.
pub fn signs(pk: &[u8], s1: &[u64]) -> bool {
    let s1 = std::array::from_fn(|b| std::array::from_fn(|i| s1[256 * b + i] as u32));
    forge(pk, &s1).is_some_and(|f| stock::verifies(pk, b"", NEVER, &f.sig))
}

/// The word for this verdict.
pub fn key(found: bool) -> &'static str {
    if found { "the key" } else { "no key" }
}

/// Prints the outcome of a play. It must be the one on the crates as built, unless PLAY_REPORT is set.
#[track_caller]
pub fn report(play: &str, outcome: &str, built: &str) {
    println!("play: {play}: {outcome}");
    assert!(std::env::var_os("PLAY_REPORT").is_some() || outcome == built, "as built: {built}");
}

/// The results of a job on each number below count, on four threads.
pub fn each<T: Send>(count: usize, job: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let job = &job;
    let mut parts = std::thread::scope(|s| {
        let part = |k: usize| s.spawn(move || Vec::from_iter((k..count).step_by(4).map(job)).into_iter());
        Vec::from_iter(Vec::from_iter((0..4).map(part)).into_iter().map(|t| t.join().unwrap()))
    });
    (0..count).map(|n| parts[n % 4].next().unwrap()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_solver_finds_the_solution_and_counts_contradictions() {
        let row = |a: u64, b: u64, off: u64| vec![a, b, (a * 5 + b * (Q - 7) + off) % Q];
        assert_eq!(solve(vec![row(0, 3, 0), row(2, 9, 0), row(4, 1, 0)]), Some((vec![5, Q - 7], 0)));
        assert_eq!(solve(vec![row(0, 3, 0), row(2, 9, 0), row(4, 1, 1)]), Some((vec![5, Q - 7], 1)));
        assert_eq!(solve(vec![row(1, 2, 0), row(2, 4, 0)]), None);
    }

    #[test]
    fn each_keeps_the_order() {
        assert_eq!(each(9, |n| n * n), [0, 1, 4, 9, 16, 25, 36, 49, 64]);
    }
}
