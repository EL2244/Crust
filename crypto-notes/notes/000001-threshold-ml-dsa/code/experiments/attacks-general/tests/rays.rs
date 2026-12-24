//! A sampler that puts each pair of coefficients on one of 4,096 rays, against the signer of leak-demo with its
//! rejection test. The T - 1 insiders among T signers read accepted responses of the honest party.
//!
//! An accepted nonce still lies on a ray, so the vector y + c s1 lies off the rays by the part of c s1 across them.
//! Each pair gives one linear equation on s1, with the error of a rounding, once its ray is known. Far pairs show
//! their ray at once, since the rays lie far apart there. Each equation narrows the estimate of s1, which then shows
//! the rays of nearer pairs. variants/rays.toml drops the rule on the angle.
use attacks_general::report;
use harness::seed::fixed;
use harness::stock::verifies;
use leak_demo::attack::{forge, solve};
use leak_demo::noise::pair;
use leak_demo::run::{Group, Shown, Tally, WIDTHS};
use leak_demo::signer::Public;
use leak_demo::{K, L};
use mldsa::keccak::Xof;
use mldsa::ring::{SignedPoly, centred, lifted, sub_assign};

const STEP: f64 = std::f64::consts::TAU / 4096.0;
/// The variance of a coefficient of s1, and that of a rounding.
const PRIOR: f64 = 20.0 / 3.0;
const ROUNDING: f64 = 1.0 / 12.0;
/// The numbers of accepted responses at which the insiders try. The honest nonce narrows as T grows, so that its
/// rays lie closer.
const FEW: &[usize] = &[2, 3, 4, 5, 6, 8, 12, 16, 32, 64];
const MANY: &[usize] = &[64, 128, 256, 512, 1024, 2048, 4096];

/// The places and factors of the coefficients of s in coefficient t of c s.
fn row(c: &SignedPoly, t: usize) -> impl Iterator<Item = (usize, f64)> {
    let at = move |e: usize| if e <= t { (t - e, c[e] as f64) } else { (t + 256 - e, -c[e] as f64) };
    (0..256).filter(|&e| c[e] != 0).map(at)
}

/// A Gaussian estimate of one polynomial of s1.
struct Estimate {
    mean: Vec<f64>,
    spread: Vec<[f64; 256]>,
}

impl Estimate {
    fn new() -> Estimate {
        let spread = (0..256).map(|i| std::array::from_fn(|j| if i == j { PRIOR } else { 0.0 })).collect();
        Estimate { mean: vec![0.0; 256], spread }
    }

    /// Takes the equation of the pair at 2 j and 2 j + 1 if the odds for the nearest ray against the next one are
    /// above e^odds.
    fn take(&mut self, c: &SignedPoly, x: &SignedPoly, j: usize, odds: f64) -> bool {
        let moved = |t: usize| x[t] as f64 - row(c, t).map(|(e, f)| f * self.mean[e]).sum::<f64>();
        let (a, b) = (moved(2 * j), moved(2 * j + 1));
        let (sin, cos) = (((a.atan2(b) / STEP - 0.5).round() + 0.5) * STEP).sin_cos();
        let (off, gap) = (a * cos - b * sin, a.hypot(b) * STEP);
        let across = row(c, 2 * j).map(|(e, f)| (e, f * cos));
        let across: Vec<_> = across.chain(row(c, 2 * j + 1).map(|(e, f)| (e, -f * sin))).collect();
        let mut gain = [0.0; 256];
        for &(e, f) in &across {
            (0..256).for_each(|i| gain[i] += f * self.spread[e][i]);
        }
        let variance = across.iter().map(|&(e, f)| f * gain[e]).sum::<f64>() + ROUNDING;
        if gap * (gap - 2.0 * off.abs()) < 2.0 * odds * variance {
            return false;
        }
        for i in 0..256 {
            let g = gain[i] / variance;
            self.mean[i] += g * off;
            (0..256).for_each(|k| self.spread[i][k] -= g * gain[k]);
        }
        true
    }
}

/// Polynomial s of s1 from the responses: far pairs first, and sure equations first. 600 equations are enough.
fn polynomial(seen: &[(SignedPoly, [SignedPoly; L])], s: usize) -> SignedPoly {
    let radius = |&(i, j): &(usize, usize)| {
        (seen[i].1[s][2 * j] as i64).pow(2) + (seen[i].1[s][2 * j + 1] as i64).pow(2)
    };
    let mut left: Vec<_> = (0..seen.len()).flat_map(|i| (0..128).map(move |j| (i, j))).collect();
    left.sort_by_key(|p| -radius(p));
    left.truncate(1200);
    let (mut estimate, mut taken) = (Estimate::new(), 0);
    for odds in [24.0, 16.0, 12.0, 9.0, 7.0, 5.0] {
        let mut before = usize::MAX;
        while before != taken {
            before = taken;
            left.retain(|&(i, j)| {
                let took = taken < 600 && estimate.take(&seen[i].0, &seen[i].1[s], j, odds);
                taken += took as usize;
                !took
            });
        }
    }
    std::array::from_fn(|e| (estimate.mean[e].round() as i32).clamp(-4, 4))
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
fn accepted_responses_on_rays() {
    let groups = [(3, 5, 2, FEW), (17, 25, 5, FEW), (67, 100, 2, MANY)];
    for (t, n, seed, counts) in
        groups.into_iter().flat_map(|g| (0..g.2).map(move |seed| (g.0, g.1, seed, g.3)))
    {
        let group = Group::new(t, n, true, fixed("attacks-general/rays", 1000 * t as u64 + seed));
        let (mut tally, mut shown, mut wrong, mut forged) = (Tally::default(), Vec::new(), 0, false);
        for &count in counts {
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
        let shown_wrong = if wrong > 1000 { "over 1000".to_string() } else { wrong.to_string() };
        let figures = format!(
            "{} accepted responses of {} attempts, {shown_wrong} of 1280 coefficients of s1 wrong, stock verifiers accept a forgery: {forged}",
            shown.len(),
            tally.attempts
        );
        report(
            &format!("pairs on rays, {t} of {n} with rejection, key {seed}"),
            forged && wrong == 0,
            false,
            &figures,
        );
    }
}

/// Single coefficients keep their deviation on rays, and their chances move at small sizes. At this width the count
/// of sizes up to 5 falls to a quarter.
#[test]
fn single_coefficients_on_rays() {
    let widths = WIDTHS.part(1.0 / 17.0);
    let mut stream = Xof::shake128().with(b"attacks-general/rays").finish();
    let (mut squares, mut counts, draws) = (0.0, [0; 3], 4000.0 * 1280.0);
    for x in (0..4000).flat_map(|_| pair(widths, &mut stream).one).flatten() {
        squares += x as f64 * x as f64;
        for (count, from) in counts.iter_mut().zip([0, 300, 30_000]) {
            *count += (from..from + 6).contains(&x.abs()) as u32;
        }
    }
    let mass =
        |x: i32| (-(x as f64 / widths.one).powi(2) / 2.0).exp() / (widths.one * std::f64::consts::TAU.sqrt());
    let expected = [0, 300, 30_000]
        .map(|from| (draws * (from..from + 6).map(|x| mass(x) * (1 + x.min(1)) as f64).sum::<f64>()).round());
    let deviation = (squares / draws).sqrt() / widths.one;
    let figures = format!(
        "deviation {deviation:.3} of the width; sizes 0 to 5, 300 to 305 and 30000 to 30005 drawn {counts:?} times, for a Gaussian {expected:?}"
    );
    report("a count near 0 shows the rays", (counts[0] as f64) < expected[0] / 2.0, false, &figures);
}
