//! A nonce drawn as x' + 64 x'', against the signer of leak-demo with its rejection test. The 16 insiders among 17
//! signers read accepted responses of the honest party.
//!
//! The part of the nonce that masks c s1 has deviation 30,074. With one level, x' has deviation 470 and is even modulo
//! 64. With a second level of the same form, the nonce modulo 64 is one draw of deviation 7.3. The rejection test
//! reads the size of y + c s1 and leaves its residue, which is c s1 plus that draw. The insiders fit s1 to the
//! residues. variants/wide-gaussian.toml takes one level and then two.
use attacks_general::report;
use harness::seed::fixed;
use harness::stock::verifies;
use leak_demo::attack::{forge, solve};
use leak_demo::run::{Group, Shown, Tally};
use leak_demo::signer::Public;
use leak_demo::{K, L, TAU};
use mldsa::ring::{SignedPoly, centred, challenge_times, lifted, sub_assign};

/// The numbers of accepted responses at which the insiders try.
const COUNTS: [usize; 8] = [16, 24, 32, 48, 64, 96, 128, 1024];

const MODULUS: f64 = 64.0;

/// The places and signs of c s: coefficient t takes sign times s at each place.
fn places(c: &SignedPoly, t: usize) -> impl Iterator<Item = (usize, f64)> {
    let at = move |e: usize| if e <= t { (t - e, c[e] as f64) } else { (t + 256 - e, -c[e] as f64) };
    (0..256).filter(|&e| c[e] != 0).map(at)
}

/// Polynomial s of s1. Each step takes c times the estimate from each response, reduces modulo 64 to the value nearest
/// to 0, and moves the estimate by the mean of c* times the rest.
fn polynomial(seen: &[(SignedPoly, [SignedPoly; L])], s: usize) -> SignedPoly {
    let rows: Vec<Vec<Vec<_>>> =
        seen.iter().map(|r| (0..256).map(|t| places(&r.0, t).collect()).collect()).collect();
    let mut estimate = [0.0; 256];
    for _ in 0..20 {
        let mut step = [0.0; 256];
        for (rows, response) in rows.iter().zip(seen) {
            for (row, &x) in rows.iter().zip(&response.1[s]) {
                let rest = x as f64 - row.iter().map(|&(e, f)| f * estimate[e]).sum::<f64>();
                let rest = rest - MODULUS * (rest / MODULUS).round();
                row.iter().for_each(|&(e, f)| step[e] += f * rest);
            }
        }
        (0..256)
            .for_each(|e| estimate[e] = (estimate[e] + step[e] / (TAU * seen.len()) as f64).clamp(-4.0, 4.0));
    }
    estimate.map(|x| x.round() as i32)
}

/// The insiders' guess at s1, and the stock secret key if the guess fits the public key.
fn insiders(public: &Public, shown: &[Shown]) -> ([SignedPoly; L], Option<Vec<u8>>) {
    let seen: Vec<_> = shown.iter().map(|r| (centred(&r.challenge.c), r.x.one)).collect();
    let s1 = std::thread::scope(|scope| {
        let seen = &seen;
        std::array::from_fn(|s| scope.spawn(move || polynomial(seen, s))).map(|h| h.join().unwrap())
    });
    let (mut image, mut s2) = ([[0; 256]; K], public.t);
    public.a.times(&s1.map(|p| lifted(&p)), &mut image);
    (0..K).for_each(|r| sub_assign(&mut s2[r], &image[r]));
    (s1, solve(public, &s2.map(|p| centred(&p))))
}

#[test]
fn accepted_responses_modulo_the_multiplier() {
    for seed in 0..5 {
        let group = Group::new(17, 25, true, fixed("attacks-general/wide", seed));
        let (mut tally, mut shown, mut wrong, mut forged) = (Tally::default(), Vec::new(), 0, false);
        for count in COUNTS {
            while shown.len() < count {
                shown.extend(group.shown(tally.attempts, &mut tally));
            }
            let (s1, sk) = insiders(&group.public, &shown);
            wrong = s1.iter().flatten().zip(group.key.one.iter().flatten()).filter(|(a, b)| a != b).count();
            let message = b"a message that the honest party never saw";
            forged =
                sk.is_some_and(|sk| verifies(&group.public.pk, b"", message, &forge(&sk, message, &[1; 32])));
            if forged {
                break;
            }
        }
        // The judge takes c s1 from the responses and counts the kept nonce values within 16 of a multiple of 64.
        let nonce = |r: &Shown, s: usize| {
            let shift = challenge_times(&r.challenge.c, &group.key.one[s]);
            (0..256).filter(|&j| (r.x.one[s][j] - shift[j] + 16).rem_euclid(64) < 32).count()
        };
        let near = shown[..16].iter().map(|r| (0..L).map(|s| nonce(r, s)).sum::<usize>()).sum::<usize>();
        let figures = format!(
            "{}% of kept nonce values lie within 16 of a multiple of 64; {} accepted responses of {} attempts, {} of 1280 coefficients of s1 wrong, stock verifiers accept a forgery: {forged}",
            (near * 100 + 8 * 1280) / (16 * 1280),
            shown.len(),
            tally.attempts,
            if wrong > 1000 { "over 1000".to_string() } else { wrong.to_string() }
        );
        report(
            &format!("residues modulo 64, 17 of 25 with rejection, key {seed}"),
            forged && wrong == 0,
            false,
            &figures,
        );
    }
}
