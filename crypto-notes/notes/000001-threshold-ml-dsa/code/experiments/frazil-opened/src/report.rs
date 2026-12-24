//! A tally beside the model of the proof.
use crate::clear::Model;
use crate::tally::Tally;
use frazil::profile::{Form, Profile};

/// The checks that must hold in each case.
pub const EXACT: [&str; 9] = [
    "long-spans",
    "key",
    "key-gamma",
    "twins",
    "formed",
    "kit-pattern",
    "number-twins",
    "verdict",
    "signature",
];

/// Mean and variance of a law on the values 0, 1 and on, from their masses.
fn moments(masses: impl Iterator<Item = f64> + Clone) -> (f64, f64) {
    let power = |k: i32| masses.clone().enumerate().map(|(i, x)| (i as f64).powi(k) * x).sum::<f64>();
    (power(1) / power(0), power(2) / power(0) - (power(1) / power(0)).powi(2))
}

/// The report in words. A value z counts deviations from the model, and is cut at 99 for variances.
pub fn report(p: &Profile, t: &Tally) -> String {
    let (model, sets, three) = (Model::new(p), p.sets() as f64, p.form == Form::Three);
    let all = |name: &str| format!("{} of {}", t.of(name).ones(), t.of(name).count());
    let rate = |name: &str| {
        let (x, aim) = (t.of(name), model.aim);
        let error = (aim * (1.0 - aim) / x.0[0]).sqrt();
        format!("{}, {:.3} +- {error:.3}, z {:+.1}", all(name), x.mean(), (x.mean() - aim) / error)
    };
    let mean = |name: &str, (mean, variance): (f64, f64)| {
        format!("mean {:.4} for {mean:.4} (z {:+.1})", t.of(name).mean(), t.of(name).z(mean, variance))
    };
    // In three rounds the pieces of u round a half up, with no coin.
    let bias = if three { (sets + 1.0) / (2 << p.ring(0)) as f64 } else { 0.0 };
    let spread = |name: &str, variance: f64| {
        let (x, mean) = (t.of(name), if name == "nonce-u" { bias } else { 0.0 });
        let (got, z) = (x.variance().sqrt(), [x.z(mean, variance), x.z_squares(variance + mean * mean)]);
        let (want, z) = (variance.sqrt(), z.map(|z| z.clamp(-99.0, 99.0)));
        let sizes =
            if want < 1.0 { format!("{got:.2e} for {want:.2e}") } else { format!("{got:.4} for {want:.4}") };
        let sizes = if want > 99.0 { format!("{got:.0} for {want:.0}") } else { sizes };
        format!("{} values, deviation {sizes} (z {:+.1}, of the mean {:+.1})", x.count(), z[1], z[0])
    };
    let (cell, last, width) = (model.circle / p.cells() as f64, p.cells() - 1 - p.ahead(), 1 << 12);
    let tail = |i: usize| (-cell * i as f64).exp();
    let high = moments((0..=last).map(|i| tail(i) - if i < last { tail(i + 1) } else { 0.0 }));
    let low = moments((0..width).map(|i| (-cell * i as f64 / width as f64).exp()));
    let low = ((low.0 + 0.5) / width as f64, low.1 / (width * width) as f64);
    let (over, count) = (&model.over, model.over.len() as f64);
    let middle = over.iter().sum::<f64>() / count;
    let kit = sets / 6.0 * model.nat().powi(2) + t.of("number-model").mean();
    let wide = over.iter().map(|x| (x - middle).powi(2)).sum::<f64>() / count + kit;
    let ends = over.iter().fold((1f64, -1f64), |s, x| (s.0.min(*x), s.1.max(*x)));
    let mut out = vec![
        format!(
            "{} of {}, f = {}, {} rounds, {} seeds; runs {}, batches {} of {}, nonces {}, kits {}",
            p.t,
            p.n,
            p.f,
            2 + three as usize,
            p.sets(),
            t.of("key").count(),
            t.of("batches").count(),
            t.of("batches").mean(),
            t.of("nonce-1").count() / 1280,
            t.of("kit-pass").count()
        ),
        format!(
            "model: circle {:.4} nat, level {:.4}, margin {:.5}, mean pass {:.4}",
            model.circle, model.level, model.margin, model.aim
        ),
        format!("tests passed: {}; the thresholds give {:.4}", rate("test"), t.of("test-chance").mean()),
        format!(
            "signatures that the stock verifiers take: {}, from {:.3} of the tests",
            all("signature"),
            t.of("signature").0[0] / t.of("test").0[0]
        ),
        format!(
            "verdicts equal to the bit of the cell that the number names: {}; control, level read 0.1 nat low: {}",
            all("verdict"),
            all("verdict-low")
        ),
        format!(
            "numbers from the signers' terms, at {}, equal to T(c) plus the mask of the twins: {}",
            if three { "all masked positions" } else { "first positions of lists" },
            all("number-twins")
        ),
        format!(
            "number less mask, plus log-ratio, in nats: {}, largest {:.2e}",
            spread("number", t.of("number-model").mean()),
            t.of("number").largest()
        ),
        format!(
            "  control, log-ratio of the challenge times X: mean size {:.4}",
            t.of("number-turned").mean()
        ),
        format!(
            "log-ratio: deviation {:.4}; known error: largest {:.5}, margin {:.5}",
            t.of("theta").variance().sqrt(),
            t.of("known").largest(),
            model.margin
        ),
        format!(
            "threshold over level less log-ratio: {}, from {:.4} to {:.4} for {:.4} to {:.4} and the known error",
            mean("over", (middle, wide)),
            t.of("over").0[3],
            t.of("over").0[4],
            ends.0,
            ends.1
        ),
    ];
    if three {
        out.push(format!("verdict bits of all masked positions: {}", rate("bit")));
    }
    out.extend([
        format!(
            "kits on their pattern: {}; coins over the mean threshold: {}",
            all("kit-pattern"),
            rate("kit-pass")
        ),
        format!(
            "  o {}; low part {}; high part {}, from {} to {} for 0 to {last}",
            mean("kit-o", (0.5, 1.0 / 12.0)),
            mean("kit-low", low),
            mean("kit-high", high),
            t.of("kit-high").0[3],
            t.of("kit-high").0[4]
        ),
        format!("  o less low part less mask, in steps: {}", spread("kit-mask", sets / 6.0)),
        format!("nonces, wide part: {}", spread("nonce-1", model.variance[0])),
        format!("  narrow part: {}", spread("nonce-2", model.variance[1])),
        format!(
            "  second form of u less its value: mean {:.2} for {bias:.2}, {}",
            t.of("nonce-u").mean(),
            spread("nonce-u", if three { sets + 1.0 } else { 2.0 * sets + 1.0 } / 12.0)
        ),
    ]);
    if !three {
        out.push(format!(
            "  second form of Gamma less its value: {}",
            spread("nonce-gamma", (2.0 * sets + 1.0) / 12.0)
        ));
    }
    out.extend([
        format!("summed noise on y: {}", spread("noise-1", model.noise[0])),
        format!(
            "summed noise on the commitment, with the rounding of digits: {}",
            spread("noise-2", model.noise[1])
        ),
        format!("keys right in all forms: {}; with true Gamma: {}", all("key"), all("key-gamma")),
        format!(
            "messages of twins equal to those of their holders: {}; opened vectors well formed: {}",
            all("twins"),
            all("formed")
        ),
        format!("runs on the long spans of the library: {}", all("long-spans")),
    ]);
    out.join("\n") + "\n"
}
