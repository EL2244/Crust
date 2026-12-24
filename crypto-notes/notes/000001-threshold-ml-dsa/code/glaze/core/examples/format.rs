//! The share of steered attempts whose signature meets the format, on each plain row, with no joint test: T' nonces
//! of normal values at the row's variances, their real images and cells, the pick, and Combine.
//! Each line gives the count, the share with its standard error over keys, and the least and largest share of a key.
//! cargo run --release -p glaze --example format -- [KEYS [ATTEMPTS]]   (4 keys and 500 attempts each by default)
use glaze::centred::noise;
use glaze::draw::Draw;
use glaze::fips::{self, Public};
use glaze::params::{self, Row};
use glaze::{ring, steer};

/// l + k polynomials with these variances on the two parts.
fn normal(d: &mut Draw, row: &Row, var: [(i64, i64); 2]) -> Vec<[i64; 256]> {
    let l = row.format.l();
    let dev = var.map(|v| (((v.0 as i128) << 80) / v.1 as i128).isqrt());
    let one = |j: usize| {
        noise(d, 1 << 20)
            .map(|x| x.signum() * ((x.abs() as i128 * dev[(j >= l) as usize] + (1 << 59)) >> 60) as i64)
    };
    (0..l + row.format.k()).map(one).collect()
}

fn passes(row: &Row, key: u8, attempts: usize) -> usize {
    let (derived, l) = (params::derive(row), row.format.l());
    let mut d = Draw::new("glaze/format", &[&[key], &glaze::list::name(row)]);
    // Eleven widths cover a recentred key. The keys from 6 of 9 to 11 of 15 are wider, so their shares print a little high.
    let s = normal(&mut d, row, row.widths.map(|w| (121 * w * w, 1_000_000)));
    let public = Public::of_key(row.format, d.key(), &s);
    let table = steer::Table::new(&public, row.dev2, derived.cell);
    let attempt = |a: &usize| {
        let (mut cells, mut z) = (vec![[0u16; 256]; row.format.k()], vec![[0i64; 256]; l]);
        for _ in 0..row.signers {
            let y = normal(&mut d, row, [derived.var1, derived.var2]);
            for (sum, w) in cells.iter_mut().flatten().zip(public.image(&y).as_flattened()) {
                *sum = (*sum + (*w as i64 / derived.cell) as u16) % (1 << row.cell_bits);
            }
            z.iter_mut().flatten().zip(y.as_flattened()).for_each(|(z, y)| *z += y);
        }
        let mu = fips::mu(&public, &a.to_le_bytes());
        let Some(pick) = steer::steer(&table, &mu, &cells, row.signers) else { return false };
        let u = steer::offset(row.format, &pick);
        for j in 0..l {
            let cs = ring::mul_sparse(&pick.c, &s[j]);
            (0..256).for_each(|i| z[j][i] += u[j][i] + cs[i]);
        }
        public.finish(&pick.c_tilde, &z, &pick.w1).is_some()
    };
    (0..attempts).filter(attempt).count()
}

fn main() {
    let numbers: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("a number")).collect();
    let (keys, attempts) = (*numbers.first().unwrap_or(&4), *numbers.get(1).unwrap_or(&500));
    let rows = params::ROWS.iter().chain(&params::ROWS_65_GROUPS).chain(&params::ROWS_87);
    std::thread::scope(|s| {
        let run = |row| {
            s.spawn(move || (row, (0..keys).map(|k| passes(row, k as u8, attempts)).collect::<Vec<_>>()))
        };
        for handle in rows.map(run).collect::<Vec<_>>() {
            let (r, counts) = handle.join().expect("a row");
            let (name, passed, all) = (r.format.name(), counts.iter().sum::<usize>(), keys * attempts);
            let shares: Vec<f64> = counts.iter().map(|c| *c as f64 / attempts as f64).collect();
            let share = passed as f64 / all as f64;
            let squares: f64 = shares.iter().map(|x| (x - share) * (x - share)).sum();
            let error = (squares / (keys * (keys - 1).max(1)) as f64).sqrt();
            let (least, most) = shares.iter().fold((1.0f64, 0.0f64), |(a, b), x| (a.min(*x), b.max(*x)));
            println!(
                "{name}, {} of {}, {} sign, {} bits, {:?}: {passed} of {all}, {share:.3} +- {error:.3}, keys {least:.3} to {most:.3}",
                r.t, r.n, r.signers, r.cell_bits, r.widths
            );
        }
    });
}
