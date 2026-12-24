//! Freshet beside read holdings and the public signatures of calm views. Each signature shows c s1 under the noise of
//! its nonce, so many of them give a mean near s1. The thief rounds about this mean, and forges for the last view with
//! a nonce, which has no vote. The thief and the words are those of reads_disks.rs. Sessions have 800 to 2,400 views.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/reads_prepare.rs"]
mod prepare;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/reads_slots.rs"]
mod short;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::outcome;
use common::{Committee, FIRST, Session, committee, session};
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring::{add_assign, centre, from_signed, multiply, sub_assign};
use prepare::{calm, from_shares, served, with_makers};
use shared::prepared;
use short::best_set;

/// No heap is read here.
mod memory {
    pub fn within<T>(_: u16, call: impl FnOnce() -> T) -> T {
        call()
    }
}

/// Adds the conjugate of c times x, over the integers modulo X^256 + 1.
fn correlate(sum: &mut [f64; 256], c: &Poly, x: &Poly) {
    for (i, sign) in c.iter().map(|&v| centre(v)).enumerate().filter(|p| p.1 != 0) {
        for j in 0..256 {
            sum[j] += f64::from(sign * centre(x[(i + j) % 256])) * if i + j < 256 { 1.0 } else { -1.0 };
        }
    }
}

/// The x with (g + ridge) x = b for a polynomial g that equals its conjugate, by the transform at the odd roots.
fn solved(g: &[f64; 256], ridge: f64, b: &[f64; 256]) -> Poly {
    let angle = |k: usize, j: usize| std::f64::consts::PI * ((2 * k + 1) * j % 512) as f64 / 256.0;
    let at =
        |p: &[f64; 256], k, part: fn(f64) -> f64| (0..256).map(|j| p[j] * part(angle(k, j))).sum::<f64>();
    let over = |k| [f64::cos, f64::sin].map(|part| at(b, k, part) / (at(g, k, f64::cos) + ridge));
    let x: Vec<_> = (0..256).map(over).collect();
    let back =
        |j| (0..256).map(|k| x[k][0] * angle(k, j).cos() + x[k][1] * angle(k, j).sin()).sum::<f64>() / 256.0;
    std::array::from_fn(|j| from_signed(back(j).round() as i32))
}

/// Runs calm views, and at the listed counts plays the reads of each set. The thief knows a part of the key and of each
/// nonce, and "lots" is the number of lots in each that it does not know.
fn after_signatures(
    c: &Committee,
    mut s: Session,
    (key, nonce, lots): (&[Poly; 5], &dyn Fn(usize) -> [Poly; 5], usize),
    counts: &[usize],
    sets: &[(&str, Vec<usize>)],
) -> Vec<String> {
    let (narrow, wide) = (90.5 * (lots as f64).sqrt(), 8009.0 * (lots as f64).sqrt());
    let (mut g, mut b, mut got) = ([0.0; 256], [[0.0; 256]; 5], Vec::new());
    let last = FIRST + *served(&s.table).last().unwrap() as u64;
    for place in 0..*counts.last().unwrap() {
        let (challenge, mut z) = calm(c, &mut s, place);
        let y = nonce(s.table.nonce(place) as usize);
        correlate(&mut g, &challenge, &challenge);
        for r in 0..5 {
            sub_assign(&mut z[r], &y[r]);
            sub_assign(&mut z[r], &multiply(&challenge, &key[r]));
            correlate(&mut b[r], &challenge, &z[r]);
        }
        if counts.contains(&(place + 1)) {
            let mut mean = b.map(|b| solved(&g, (wide / narrow).powi(2), &b));
            (0..5).for_each(|r| add_assign(&mut mean[r], &key[r]));
            let deviation = (narrow.powi(-2) + 49.0 * (place + 1) as f64 / (wide * wide)).powf(-0.5);
            for (name, set) in sets {
                let gave = from_shares(&s, set, &mean, deviation, last);
                got.push(format!("N = {}, {name}, {} signatures: {gave}", c.setting.n, place + 1));
            }
        }
    }
    got
}

/// All dealers were honest.
fn honest_dealers(c: &Committee, s: Session, counts: &[usize], names: [&str; 2]) -> Vec<String> {
    let set = |more| best_set(&c.setting, &[], c.setting.f + more, &c.all());
    let nothing = [[0; 256]; 5];
    let known = (&nothing, &(|_| nothing) as &dyn Fn(usize) -> [Poly; 5], c.setting.f + 1);
    after_signatures(c, s, known, counts, &[(names[0], set(1)), (names[1], set(2))])
}

#[test]
fn read_holdings_among_13() {
    let c = committee(13, Seeds::Fixed("signatures"));
    let got = honest_dealers(&c, prepared(&c, 800), &[256, 512, 768], ["f + 1 holdings", "f + 2 holdings"]);
    outcome("freshet-signatures-13", &got);
}

#[test]
fn read_holdings_among_25() {
    let c = committee(25, Seeds::Fixed("signatures"));
    let names = ["ideal dealer, f + 1 holdings", "ideal dealer, f + 2 holdings"];
    outcome("freshet-signatures-25", &honest_dealers(&c, session(&c, 1024, 1024), &[320, 640, 960], names));
}

/// A corrupt coordinator passes the f cheaters and one honest dealer alone, so key and nonces each hold one honest lot.
/// These dealers give 800 nonces in a session of 2,400 views, all under the first key.
#[test]
fn one_read_holding_beside_corrupt_dealers() {
    let c = committee(12, Seeds::Fixed("dealers"));
    let set = best_set(&c.setting, &[], c.setting.f + 1, &c.all());
    let corrupt = &set[..c.setting.f];
    let honest = c.all().into_iter().find(|i| !corrupt.contains(i)).unwrap();
    let (shape, passing) = (support::shape(2400, 1024, 2, 1), [corrupt, &[honest]].concat());
    let (wire, decision, plan, s) = with_makers(&c, shape, corrupt, honest, &passing);
    let nonce = |v| wire.nonce(&decision, &plan, &wire.own, v);
    let known = (&wire.key(&decision, &plan, &wire.own), &nonce as &dyn Fn(usize) -> [Poly; 5], 1);
    let sets = [("f dealers and no read", corrupt.to_vec()), ("f dealers and 1 read", set.clone())];
    outcome("freshet-signatures-dealers", &after_signatures(&c, s, known, &[256, 512, 640, 768], &sets));
}
