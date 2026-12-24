//! Test vectors: the tables, the derived numbers of each row, the samplers, the rotation, the latent, kappa, w and the
//! centres on a rest in the clear, and four whole runs (both formats, both widths of a cell, more signers than T), pinned in vectors/glaze.txt. WRITE_VECTORS=1 writes the file anew.
#[allow(dead_code)]
mod common;
mod lines;
#[path = "lines/printed.rs"]
mod printed;
use glaze::draw::Draw;
use glaze::params;
use glaze::rotation::Rotation;
use glaze::session::Signer;
use glaze::{key, latent, nonce, normal, quick, score, tables};
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;

fn le(xs: impl IntoIterator<Item = i128>) -> Vec<u8> {
    let mut out = Vec::new();
    for x in xs {
        out.extend_from_slice(&x.to_le_bytes());
    }
    out
}

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze.txt");
    let mut v = Vectors::open(path, "Glaze: tables, rows, samplers, rotation, latent and four whole runs.");
    v.digest("ends", &le(tables::ENDS));
    v.digest("low", &le(tables::LOW.iter().map(|&x| x as i128)));
    v.digest("high", &le(tables::HIGH.iter().map(|&x| x as i128)));
    v.digest("comb", &le(tables::COMB.iter().map(|&x| x as i128)));
    v.digest("round", &le(tables::ROUND.iter().map(|&x| x as i128)));
    v.digest("keep", &le(tables::KEEP));
    v.digest("log2", &le(tables::LOG2));
    v.digest("radius low", &le(tables::RADIUS_LOW.as_flattened().iter().copied()));
    v.digest("radius high", &le(tables::RADIUS_HIGH.as_flattened().iter().copied()));
    v.digest("normal", &le(tables::NORMAL.as_flattened().iter().copied()));
    for r in params::ROWS.iter() {
        let d = params::derive(r);
        v.text(
            &format!("row {} of {}", r.t, r.n),
            &format!(
                "m0 {} b {} half_b2 {} level {} window {} slack {}",
                d.m0, d.b, d.half_b2_units, d.level, d.window, d.slack
            ),
        );
    }
    let mut d = Draw::new("glaze/vectors", &[b"normal"]);
    v.bytes("normal values", &le(normal::vector_wide(&mut d, 2)));
    let (a, b) = quick::pair(&mut d);
    v.bytes("quick pair", &le([a, b]));
    let r = normal::radius(&mut d, 40);
    v.bytes("radius in shell 40", &le([r]));
    let rounder = normal::Rounder::new();
    let z: Vec<i128> = (0..8).map(|i| rounder.round(&mut d, (i << 64) / 3) as i128).collect();
    v.text("rounding around i/3", &format!("{z:?}"));
    let rot = Rotation::expand(&[5u8; 32], 0, 0);
    let o = rot.rounded();
    v.digest("rounded rotation of seed 05..05", &le(o.iter().map(|&x| x as i128)));
    let f = latent::fix(&mut d);
    v.digest("direction", &le(f.a.iter().map(|&x| x as i128)));
    v.text("indices", &format!("{} {}", f.j, f.j2));
    let l = latent::draw(&mut d, &f, &latent::Toss { shift: 1, shift2: 2 }, &rot);
    v.digest("latent", &le(l.g.iter().copied()));
    let row = params::derive(&params::ROWS[0]);
    let theta = score::padded(&row, &core::array::from_fn(|i| 20 * i as i64 - 2000), row.b, &l);
    v.bytes("score in nats and in units", &le([theta, score::in_units(theta, normal::standard(&mut d))]));
    let mut meter = Meter::new(8).with_transcript();
    let (pk, sig) = common::whole(&mut meter, 8, 8, Seeds::Fixed("glaze/vectors")).expect("signed");
    v.digest("public key", &pk);
    v.digest("signature", &sig);
    v.bytes("transcript", &meter.transcript());
    for r in params::ROWS_87.iter().chain(&params::ROWS_65_GROUPS) {
        let d = params::derive(r);
        v.text(
            &format!("row {} {:?} {} of {} by {}", r.format.name(), r.widths, r.t, r.n, r.signers),
            &format!("m0 {} b {} half_b2 {} level {}", d.m0, d.b, d.half_b2_units, d.level),
        );
    }
    // The nonce's path on a rest with uniform entries in [-2, 2] on the scale 3, a uniform draw and the latent above.
    for r in [params::ROWS[8], params::ROWS_87[0]] {
        let (d, name) = (params::derive(&r), r.format.name());
        let mut s = Draw::new("glaze/vectors", &[b"rest"]);
        let mut polys = |bound: i64| -> Vec<[i64; 256]> {
            let mut entry = |_| s.below(2 * bound as u64 + 1) as i64 - bound;
            (0..r.format.l() + r.format.k()).map(|_| core::array::from_fn(&mut entry)).collect()
        };
        let t = key::test(&r, &d, key::Rest { x: polys(2), scale: 3 }).expect("passes");
        let n0 = polys(10_000);
        let w = key::weigh_wide(&key::part_sums(t.l, &t.rest.x, &n0), &t.variances, 3);
        v.digest(&format!("{name} kappa"), &le(t.kappa.map(i128::from)));
        v.digest(&format!("{name} w"), &le(w));
        v.digest(
            &format!("{name} centres to 2^-32"),
            &le(nonce::centres(&t, &l.g, &n0).concat().iter().map(|c| c >> 32)),
        );
    }
    let mut meter = Meter::new(5).with_transcript();
    let seeds = Seeds::Fixed("glaze/vectors");
    let (pk, sig) =
        common::whole_row(&mut meter, params::ROWS_87[0], 8, seeds, &|_| {}, &|_| {}).expect("signed");
    v.digest("ML-DSA-87 public key", &pk);
    v.digest("ML-DSA-87 signature", &sig);
    v.bytes("ML-DSA-87 transcript", &meter.transcript());
    // Cells of 11 bits on ML-DSA-65: the numbers of the row for five signers at 5 of 7, on a key dealt to the five.
    let row = params::Row { n: 5, ..params::ROWS_65_GROUPS[0] };
    let mut meter = Meter::new(5).with_transcript();
    let (pk, sig) = common::whole_row(&mut meter, row, 8, seeds, &|_| {}, &|_| {}).expect("signed");
    v.digest("ML-DSA-65 with 11 bits public key", &pk);
    v.digest("ML-DSA-65 with 11 bits signature", &sig);
    v.bytes("ML-DSA-65 with 11 bits transcript", &meter.transcript());
    // More signers than T, with shares on the scale 6: seven sign at 5 of 7 on ML-DSA-87, on a key of the big deal.
    let (group, keys) = common::big_key(params::ROWS_87[5], 70, 2).expect("the key passes its check");
    assert!(keys.len() == 7 && keys[0].scale == 6);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let (mut meter, set) = (Meter::new(7).with_transcript(), [0, 1, 2, 3, 4, 5, 6]);
    let pool = common::prepare(&mut meter, &group, &mut signers, &set, 8, seeds, 0).expect("a pool");
    let sig = common::sign(&mut meter, &group, &mut signers, &set, &pool, &mut 0, b"a message", seeds, 0);
    v.digest("ML-DSA-87 by 7 at 5 of 7 public key", &group.public().pk);
    v.digest("ML-DSA-87 by 7 at 5 of 7 signature", &sig.expect("signed"));
    v.bytes("ML-DSA-87 by 7 at 5 of 7 transcript", &meter.transcript());
    v.finish();
}

const EXACT: &str = include_str!("../vectors/exact.txt");

/// The radius against mpmath, at ten values of u in each shell, 0 and 1 - 2^-128 among them, and at every depth of both
/// tails. The file holds 2^72 times the exact value, and the radius is its rounding to 64 bits.
#[test]
fn radius_against_exact_values() {
    let mut seen = 0;
    for line in EXACT.lines().filter(|l| l.starts_with("r ")) {
        let w: Vec<&str> = line.split(' ').collect();
        let (s, exact): (usize, i128) = (w[1].parse().unwrap(), w[3].parse().unwrap());
        let u = u128::from_str_radix(w[2], 16).unwrap();
        let off = (normal::radius_at(s, u) << 8) - exact;
        assert!(off.abs() <= 1 << 7, "shell {s}, u {u:#x}: off by {off} / 2^72");
        seen += 1;
    }
    assert_eq!(seen, 779);
}

/// Normal values against mpmath, at both ends of the draw, at the ends of the pieces and at every depth of the tail.
/// The file holds 2^88 times the exact value.
#[test]
fn normal_against_exact_values() {
    let mut seen = 0;
    for line in EXACT.lines().filter(|l| l.starts_with("z ")) {
        let w: Vec<&str> = line.split(' ').collect();
        let x = [32, 16, 0].map(|at| u64::from_str_radix(&w[1][at..at + 16], 16).unwrap());
        let off = (normal::standard_at(x) << 8) - w[2].parse::<i128>().unwrap();
        assert!(off.abs() < 150, "{}: off by {off} / 2^88", w[1]);
        seen += 1;
    }
    assert_eq!(seen, 197);
}
