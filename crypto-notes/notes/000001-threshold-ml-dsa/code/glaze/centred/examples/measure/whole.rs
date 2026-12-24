//! Whole signatures with no joint test: T' nonces from the crate's samplers at the three widths of the row, their images
//! and cells, the pick, and Combine. The rounding of deviation 16 is left out. The key is one draw at the variance of a
//! dealt key, new for each hundred attempts, under the matrices of keys 11, 13 and 15. Each signature goes to the three
//! stock verifiers of the harness, and each tenth one also with a changed byte.
use crate::{Row, centred_rows, kept, read, spread};
use glaze::centred::File;
use glaze::draw::Draw;
use glaze::fips::{self, Public};
use glaze::nonce::Samplers;
use glaze::params::{self, Q};
use glaze::steer::{self, Table};
use harness::stock;

#[allow(dead_code)]
#[path = "../../../core/tests/common/mod.rs"]
mod common;

/// The variance of a key over the squares of the row's widths, in thousandths (specs/glaze.md, section 5).
fn key_variance(row: &Row) -> i64 {
    let pieces = (1..row.t).fold(1, |c, i| c * (row.n + 1 - i) / i) as i64;
    match common::budget(row.t, row.n) {
        _ if row.recentred() => 100_000,
        Some((alpha, _)) => alpha as i64 * pieces,
        None => 1000 * row.n as i64,
    }
}

/// Of a hundred attempts: signatures, those that all verifiers accept, changed ones, and those that one accepts.
fn hundred(row: &Row, key: u8, file: Option<&[u8]>, kind: &str, part: u8) -> [usize; 4] {
    let (derived, k, l) = (params::derive(row), row.format.k(), row.format.l());
    let mut d = Draw::new("glaze-centred/test", &[kind.as_bytes(), &[row.number, key, part]]);
    let variances = row.widths.map(|w| (w * w / 1000 * key_variance(row), 1_000_000));
    let s = Samplers::with_variances(variances, l, k).draw(&mut d);
    let (public, samplers) = (Public::of_key(row.format, [key; 32], &s), Samplers::new(&derived));
    let table = match file.and_then(File::read) {
        Some(file) => Table::centred(&public, row.dev2, derived.cell, file),
        None => Table::new(&public, row.dev2, derived.cell),
    };
    let mut out = [0; 4];
    for attempt in 0..100u8 {
        let (mut cells, mut z, mut drawn) = (vec![[0u16; 256]; k], vec![[0i64; 256]; l], 0);
        while drawn < row.signers {
            let y = samplers.draw(&mut d);
            let w = public.image(&y);
            if w.as_flattened().contains(&(Q as u32 - 1)) {
                continue;
            }
            for (sum, w) in cells.iter_mut().flatten().zip(w.as_flattened()) {
                *sum = (*sum + (*w as i64 / derived.cell) as u16) % (1 << row.cell_bits);
            }
            z.iter_mut().flatten().zip(y.as_flattened()).for_each(|(z, y)| *z += y);
            drawn += 1;
        }
        let mu = fips::mu(&public, &[attempt]);
        let Some(pick) = steer::steer(&table, &mu, &cells, row.signers) else { continue };
        let u = steer::offset(row.format, &pick);
        for j in 0..l {
            let cs = glaze::ring::mul_sparse(&pick.c, &s[j]);
            (0..256).for_each(|i| z[j][i] += u[j][i] + cs[i]);
        }
        let Some(mut sig) = public.finish(&pick.c_tilde, &z, &pick.w1) else { continue };
        out[0] += 1;
        out[1] += stock::verifies(&public.pk, &[], &[attempt], &sig) as usize;
        if out[0] % 10 == 1 {
            sig[100] ^= 1;
            out[2] += 1;
            out[3] += stock::verdicts(&public.pk, &[], &[attempt], &sig).iter().any(|v| v.1) as usize;
        }
    }
    out
}

/// 1,500 attempts for each key on rows 7, 12, 20, 22 to 26 and 28, and 1,000 on the others. Each row also takes two
/// controls of 600 attempts under key 11: the plain rule, and the file of key 13.
pub fn run(folder: &str) {
    let files = [11, 13, 15].map(|key: u8| (key, read(folder, &key.to_string())));
    let mut runs = Vec::new();
    for row in centred_rows() {
        let nine = [7, 12, 20, 22, 23, 24, 25, 26, 28].contains(&row.number);
        for (key, file) in files.iter().filter(|f| kept("keys", f.0 as i64)) {
            runs.push((row, *key, Some(&file[..]), "own", if nine { 15 } else { 10 }));
        }
        if kept("keys", 11) {
            runs.push((row, 11, None, "plain", 6));
            runs.push((row, 11, Some(&files[1].1[..]), "other", 6));
        }
    }
    let jobs: Vec<_> = runs.iter().flat_map(|r| (0..r.4).map(move |part| (r, part))).collect();
    let mut done = spread(&jobs, |&(r, part)| hundred(&r.0, r.1, r.2, r.3, part)).into_iter();
    println!(
        "# row, key, file, attempts, signatures, accepted by all verifiers, changed ones, accepted by a verifier"
    );
    for r in &runs {
        let sum = |a: [usize; 4], b: [usize; 4]| core::array::from_fn(|i| a[i] + b[i]);
        let [a, b, c, d] = done.by_ref().take(r.4 as usize).fold([0; 4], sum);
        println!("{} {} {} {} {a} {b} {c} {d}", r.0.number, r.1, r.3, 100 * r.4 as usize);
    }
}
