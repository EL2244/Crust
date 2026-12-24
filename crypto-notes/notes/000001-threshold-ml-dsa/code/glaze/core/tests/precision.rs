//! The precision of the path from the normal values to the score and the nonce's centres, against exact reals: a dump
//! for tests/precision.py, which computes each step again with mpmath. Run: cargo test -p glaze --test precision --
//! --ignored --nocapture, then python3 glaze/core/tests/precision.py on the file that it names. check.sh runs both.
#[allow(dead_code)]
mod common;
use glaze::draw::Draw;
use glaze::key::{Rest, Tested};
use glaze::latent::Toss;
use glaze::params::Derived;
use glaze::ring::N;
use glaze::rotation::{DIM, Rotation};
use glaze::{dealer, key, latent, nonce, normal, params, ring, score};

/// Rounded normal values of the given deviation.
fn rounded(d: &mut Draw, deviation: f64) -> [i64; N] {
    let g = normal::vector(d, N);
    core::array::from_fn(|i| (g[i] as f64 / 2f64.powi(64) * deviation).round() as i64)
}

/// A challenge of 49 signs whose product with kappa is within the pad.
fn challenge(d: &mut Draw, t: &Tested, b: i64) -> [i64; N] {
    loop {
        let mut c = [0i64; N];
        while c.iter().filter(|&&x| x != 0).count() < params::Format::MlDsa65.tau() {
            c[d.below(N as u64) as usize] = 2 * d.below(2) as i64 - 1;
        }
        if let Some((kc, _)) = score::pad(&t.kappa, &c, b) {
            return kc;
        }
    }
}

/// One rest and one rotation, with latents in the top shell, the lowest and the middle one. The centres are those of the
/// first, with their stages: kappa^-1 / scale, phi / scale and w.
fn case(name: &str, t: &Tested, derived: &Derived, d: &mut Draw) -> String {
    let rotation = Rotation::expand(&d.key(), 0, 0);
    let reflections: Vec<&[i64]> = (0..DIM).map(|i| rotation.reflection(i)).collect();
    let n0: Vec<[i64; N]> = (0..t.rest.x.len())
        .map(|j| t.variances[(j >= t.l) as usize])
        .map(|v| rounded(d, (v.0 as f64 / v.1 as f64).sqrt()))
        .collect();
    let w = key::weigh_wide(&key::part_sums(t.l, &t.rest.x, &n0), &t.variances, t.rest.scale as i128);
    let (mut latents, mut centres) = (Vec::new(), Vec::new());
    for index in [31, 0, 16] {
        let seed = d.key();
        let normals = normal::vector_wide(&mut Draw::new("glaze/precision", &[&seed]), DIM);
        let f = latent::fix(&mut Draw::new("glaze/precision", &[&seed]));
        let l = latent::draw(d, &f, &Toss { shift: 32 + index - f.j, shift2: 31 - f.j2 }, &rotation);
        let kc = challenge(d, t, derived.b);
        let theta = score::padded(derived, &kc, derived.b, &l);
        let z = normal::standard(d);
        if centres.is_empty() {
            centres = nonce::centres(t, &l.g, &n0);
        }
        latents.push(format!(
            r#"{{"normals":{normals:?},"direction":{:?},"a":{:?},"turned":{:?},"rho":{},"g":{:?},"kc":{kc:?},"theta":{theta},"z":{z},"units":{}}}"#,
            f.direction,
            f.a,
            rotation.apply(&f.direction),
            l.rho,
            l.g,
            score::in_units(theta, z),
        ));
    }
    format!(
        r#"{{"name":"{name}","m0":{},"b":{},"scale":{},"kappa":{:?},"var":[[{},{}],[{},{}]],"x":{:?},"n0":{n0:?},"inverse":{:?},"phi":{:?},"w":{w:?},"centres":{centres:?},"reflections":{reflections:?},"latents":[{}]}}"#,
        derived.m0,
        derived.b,
        t.rest.scale,
        t.kappa,
        t.variances[0].0,
        t.variances[0].1,
        t.variances[1].0,
        t.variances[1].1,
        t.rest.x,
        t.inverse,
        t.phi,
        latents.join(",")
    )
}

/// A rest m r / scale that passes the key check of a row, for r with the given multiple of the deviations of a piece.
fn made(row: (usize, usize), m: &[i64], times: f64, scale: i64, d: &mut Draw) -> (Box<Tested>, Derived) {
    let row = params::row(row.0, row.1).expect("a row");
    let derived = params::derive(&row);
    let mut factor = [0i64; N];
    factor[..m.len()].copy_from_slice(m);
    loop {
        let (l, k) = (params::Format::MlDsa65.l(), params::Format::MlDsa65.k());
        let deviation = |j| times * if j < l { 7.2 } else { 1.475 };
        let x = (0..l + k).map(|j| ring::mul_sparse(&factor, &rounded(d, deviation(j)))).collect();
        if let Ok(t) = key::test(&row, &derived, Rest { x, scale }) {
            return (t, derived);
        }
    }
}

#[test]
#[ignore]
fn dump() {
    let mut d = Draw::new("glaze/precision", &[b"path"]);
    let mut cases = Vec::new();
    let deal = |s| dealer::deal(8, 8, glaze_proof::Params::level192(), &[s; 32]).ok();
    let (group, keys) = (11..19).find_map(deal).expect("dealt");
    for k in &keys[..2] {
        cases.push(case("8 of 8, dealt", &k.tested, group.derived(), &mut d));
    }
    let row = params::row(5, 7).expect("a row");
    let (group, keys) = (0..8u8).find_map(|s| common::big_key(row, 40 + s, 1).ok()).expect("a key");
    for k in &keys[..2] {
        cases.push(case("5 of 7, group estimates", &k.tested, group.derived(), &mut d));
    }
    // The largest B of the rows, the largest scale of Table 1, and rests (1 + X) r with kappa at its floor.
    let (t, derived) = made((14, 20), &[1], 1.5 * 420.0, 420, &mut d);
    cases.push(case("14 of 20, scale 420", &t, &derived, &mut d));
    let (t, derived) = made((5, 7), &[1, 1], 0.6, 6, &mut d);
    cases.push(case("5 of 7, at the floor", &t, &derived, &mut d));
    let (t, derived) = made((14, 20), &[1, 1], 50.0, 420, &mut d);
    cases.push(case("14 of 20, at the floor", &t, &derived, &mut d));
    // Last, a short rest on which Gamma times the error of phi passes 3 * 2^-72. Its stream is picked for that.
    let mut s = Draw::new("glaze/precision", &[b"short", &2608u16.to_le_bytes()]);
    let (t, derived) = made((5, 7), &[1], 0.6, 6, &mut s);
    cases.push(case("5 of 7, a short rest", &t, &derived, &mut s));
    // Score plus dither in units, for scores of up to 11 nats, at drawn values and at both ends of the draw.
    let mut zs = normal::vector_wide(&mut d, 4000);
    zs.extend([0, 1 << 63].map(|sign| normal::standard_at([0, 1 << 32, sign])));
    let sums: Vec<[i128; 3]> = (0..zs.len())
        .map(|i| (zs[zs.len() - 1 - i], zs[i]))
        .map(|(theta, z)| [theta, z, score::in_units(theta, z)])
        .collect();
    let path = concat!(env!("CARGO_TARGET_TMPDIR"), "/glaze-precision.json");
    std::fs::write(path, format!(r#"{{"cases":[{}],"sums":{sums:?}}}"#, cases.join(","))).expect("written");
    println!("{path}");
}
