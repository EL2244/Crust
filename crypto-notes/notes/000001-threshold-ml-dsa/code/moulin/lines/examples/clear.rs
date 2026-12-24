//! Signing with no MPC: one party holds the key, a block of nonces and the noise, and plays the dithers of all parties
//! that round. Stock verifiers take each signature.
//!
//! With the arguments rates BLOCKS THREADS it spends whole blocks, each under a new key, and prints how attempts end. It
//! does so for the nonces on lines and for ideal nonces, whose coordinates are independent rounded Gaussian draws.
use moulin_core::clear::{Key, Outcome, Rng, summed};
use moulin_core::dist::COORDINATES;
use moulin_core::gauss::widths::{WIDE_MASK, square};
use moulin_core::pick::OffsetTable;
use moulin_lines::clear::{attempt, block};
use moulin_lines::paley::Paley;
use moulin_lines::suite::{SUITE_18, SUITE_35, Suite};

/// The attempts of one block that found no challenge, were rejected, did not fit, and signed. It stops after this many
/// signatures.
fn spend(suite: &Suite, paley: &Paley, ideal: bool, f: usize, seed: &[u8; 32], most: usize) -> [usize; 4] {
    let mut rng = Rng::new(u64::from_le_bytes(seed[..8].try_into().unwrap()));
    let key = Key::new(&suite.params, &mut rng);
    let table = OffsetTable::new(key.public.matrix());
    let nonces = if ideal {
        // A far wider Gaussian of deviation 13.2 times the norm of its weights, scaled down in units of 2^-64.
        let scale = ((u128::from(suite.profile.variance) << 80).isqrt() << 24) * 5
            / (square(WIDE_MASK) * 4356).isqrt();
        let wide = summed(WIDE_MASK, 1, suite.profile.coordinates(), &mut rng);
        Vec::from_iter(wide.iter().map(|x| ((x * scale as i128 + (1 << 63)) >> 64) as i64))
    } else {
        block(&suite.profile, paley, seed)
    };
    let mut ends = [0; 4];
    for (i, x) in nonces.chunks(COORDINATES).enumerate() {
        let message = i.to_le_bytes();
        let mu = key.public.mu(&[&[0, 0], &message[..]].concat());
        match attempt(suite, &key, &table, &mu, x, f, true, &mut rng) {
            Outcome::NoPick => ends[0] += 1,
            Outcome::Rejected => ends[1] += 1,
            Outcome::Unfit => ends[2] += 1,
            Outcome::Signed(signature) => {
                harness::stock::assert_verifies(key.public.bytes(), &[], &message, &signature);
                ends[3] += 1;
            }
        }
        if ends[3] == most {
            break;
        }
    }
    ends
}

fn rates(suite: &Suite, paley: &Paley, ideal: bool, f: usize, blocks: usize, threads: usize) {
    let label = format!("rates {} {ideal} {f}", suite.profile.directions);
    let part = |first: usize| {
        let each = (first..blocks).step_by(threads);
        let ends =
            each.map(|b| spend(suite, paley, ideal, f, &harness::seed::fixed(&label, b as u64), usize::MAX));
        ends.fold([0; 4], |sum, ends| [0, 1, 2, 3].map(|i| sum[i] + ends[i]))
    };
    let ends = std::thread::scope(|scope| {
        let parts = Vec::from_iter((0..threads).map(|first| scope.spawn(move || part(first))));
        parts
            .into_iter()
            .map(|p| p.join().unwrap())
            .fold([0; 4], |sum, e| [0, 1, 2, 3].map(|i| sum[i] + e[i]))
    });
    let all = ends.iter().sum::<usize>() as f64;
    let share = ends[3] as f64 / all;
    println!(
        "{} directions, f = {f}, {} nonces: {all} attempts, no challenge {}, rejected {}, unfit {}, signed {share:.4} +- {:.4}",
        suite.profile.directions,
        if ideal { "ideal" } else { "exact" },
        ends[0],
        ends[1],
        ends[2],
        (share * (1.0 - share) / all).sqrt(),
    );
}

fn main() {
    let arguments = Vec::from_iter(std::env::args().skip(1));
    let number =
        |i: usize, default: usize| arguments.get(i).map_or(default, |a| a.parse().expect("a number"));
    for suite in [SUITE_35, SUITE_18] {
        let paley = Paley::new(suite.profile.lines());
        if arguments.first().is_some_and(|a| a == "rates") {
            for (f, ideal) in [1, 3, 8, 33].into_iter().flat_map(|f| [(f, false), (f, true)]) {
                rates(&suite, &paley, ideal, f, number(1, 10), number(2, 1));
            }
        } else {
            let ends = spend(&suite, &paley, false, 8, &harness::seed::fresh(), 3);
            println!(
                "{} directions: {} attempts gave {} signatures that stock verifiers accept",
                suite.profile.directions,
                ends.iter().sum::<usize>(),
                ends[3]
            );
        }
    }
}
