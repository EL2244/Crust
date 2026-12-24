use super::*;
use crate::{Form, lab};
use core::f64::consts::LN_2;
use harness::vectors::{Vectors, read};

fn path() -> String {
    format!("{}/vectors/score.txt", env!("CARGO_MANIFEST_DIR"))
}
fn shake(label: &str, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    mldsa::Xof::shake256().with(label.as_bytes()).finish().squeeze(&mut out);
    out
}
fn vector(a: i64, one: i64, two: i64) -> Vector {
    let mut x = Vector::zero(65);
    let (first, second) = x.parts();
    for p in 0..2816 {
        let size = if p < 1280 { one } else { two };
        let v = ((a * p * p + p) % size - size / 2) as i32;
        let p = p as usize;
        if p < 1280 { first[p / 256][p % 256] = v } else { second[p / 256 - 5][p % 256] = v }
    }
    x
}

/// The file comes from calc/variants/ogive_integers.py. The name of a line holds the inputs.
#[test]
fn the_program_meets_its_vectors() {
    let mut v = Vectors::open(path(), "");
    let scales: Vec<Scale> = (1..13).map(|r| Scale::new(&Row::find(r).unwrap())).collect();
    for (name, _) in read(path()) {
        let x: Vec<i128> = name.split(' ').skip(1).map(|x| x.parse().unwrap()).collect();
        let s = &scales[x[0] as usize - 1];
        let value = match name.split(' ').next().unwrap() {
            "constants" => format!("{} {} {} {}", s.c0, s.k1, s.m0, s.k2),
            "total" => total(s, x[1] as i64, x[2] as i64, x[3] as i64, x[4] as u64).to_string(),
            "noise" => {
                let n = shaped(s, &shake(&name, 8 * s.planes.words()), &shake("dither", 8)).unwrap();
                format!("{} {} {}", n.0[0], n.0[1], n.0[2] as u64)
            }
            "tie" => {
                let mut b = shake("tie", 5320);
                for (from, count, bits) in [(0, 8, x[2]), (36, 36, x[3])] {
                    for (p, r) in (0..x[1] as usize).flat_map(|p| (0..count).map(move |r| (p, r))) {
                        b[8 * (from + p + 4 * r)..][..8].fill(255 * (bits >> r & 1) as u8);
                    }
                }
                shaped(s, &b, &[0; 8]).map_or("fails".into(), |n| format!("{} {}", n.0[0], n.0[1]))
            }
            "shifted" => {
                let noise = Wiped::new([x[2] as i64, x[3] as i64, x[4] as u64 as i64]);
                let c =
                    core::array::from_fn(|p| i32::from(p % 5 == 0 && p < 245) * (1 - 2 * (p as i32 / 5 % 2)));
                let w = rime::parts::times(65, &c, &vector(x[1] as i64, 13, 13));
                count(s, &vector(x[1] as i64, 200_001, 40_001), &w, &noise).to_string()
            }
            _ => {
                let noise = Wiped::new([x[2] as i64, x[3] as i64, x[4] as u64 as i64]);
                let (y, w) = (vector(x[1] as i64, 200_001, 40_001), vector(x[1] as i64 + 2, 201, 151));
                count(s, &y, &w, &noise).to_string()
            }
        };
        v.text(&name, &value);
    }
    v.finish();
}

#[test]
fn the_root_rounds_down() {
    for r in [0u128, 1, 2, 3, 1 << 59, (1 << 63) + 12_345, u64::MAX.into()] {
        assert!(isqrt(r * r) == r && isqrt(r * r + 2 * r) == r);
        assert!(r == 0 || isqrt(r * r - 1) == r - 1);
    }
}

/// The count before rounding, from the definitions in real numbers.
fn real(row: &Row, y: &Vector, w: &Vector, n: &Noise) -> f64 {
    let (v, b, step) = (row.v as f64, row.bnd as f64 / 1e4, LN_2 / f64::from(1 << row.g));
    let (nu2, sigma) = (wt(w, w) as f64 / (288.0 * v), (2f64.powi(115) + 2f64.powi(87)).sqrt());
    let theta = -(wt(y, w) as f64) / (96.0 * v) - nu2 / 2.0;
    let (d2, first) = (b * b - nu2, sigma * LN_2 / 2f64.powi(65));
    let pad = (first * n.0[0] as f64 + (d2 - first * first).sqrt() * n.0[1] as f64) / sigma;
    let kap = 2f64.powf(1.0 / f64::from(1 << row.g)) - 1.0;
    let tau = f64::from(1 << row.g) * (1.0 + n.0[2] as u64 as f64 / 2f64.powi(64) * kap).log2();
    (row.level as f64 / 3000.0 - (theta + pad - d2 / 2.0)) / step + tau
}

#[test]
fn counts_follow_the_definition_and_their_law() {
    for number in [1, 4] {
        let (g, signers) = lab::deal(&lab::description(Form::Three, number, 2, 3, 0), "score");
        let (row, link, share) = (g.row(), Link::new(&signers[0], 2, &[1; 64]), signers[0].triple(7, 3));
        let w = vec![[5u32; 256]; 6];
        let (mut mean, mut flipped, runs) = (0.0, 0, 400);
        for j in 0..runs {
            let c = (0..).find_map(|m| g.steer(&[m + (j % 8) as u8 * 16; 64], &w)).unwrap().c;
            let shift = rime::parts::times(65, &c, &share);
            let y = crate::nonce::draw(&g, &link, &[2; 64], j).unwrap().y;
            let n = noise(&g, &link, &[2; 64], j).unwrap();
            let (got, exact) = (count(&g.scale, &y, &shift, &n), real(row, &y, &shift, &n));
            assert!((exact - exact.round()).abs() < 1e-9 || got == exact.floor() as i64);
            mean += 2f64.powf(-got as f64 / f64::from(1 << row.g)) / f64::from(runs);
            // The control: with the sign of the challenge turned the count differs.
            let other = rime::parts::times(65, &c.map(|x| -x), &share);
            flipped += u16::from(count(&g.scale, &y, &other, &n) != got);
        }
        assert!((mean - (-(row.level as f64) / 3000.0).exp()).abs() < 0.012, "{mean}");
        assert!(flipped > runs / 4);
    }
}
