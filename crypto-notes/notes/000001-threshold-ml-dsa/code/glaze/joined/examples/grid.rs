//! The chance that the hints pass under wider steering, computed for each pick from independent normal noise. It reads
//! the files that the example measure of glaze-centred makes in FOLDER. The reports are in runs/.
//! cargo run --release -p glaze-joined --example grid -- MODE FOLDER [format=65 dev2=30000 dev0=50000 keys=4 rows=213]
//!
//! widths    rules of 8 to 64 centrings and 64 to 4,096 points on a grid of widths (2 to 3 hours of one core)
//! quarters  the same attempts in the order of their scores, on other draws (2 hours)
//! rows      the crate's rule with its own hash and score, at the widths of the 15 rows (15 minutes)
//! times     the work of eight centrings and of 24 more searches among 512 offsets, on one thread (1 minute)
//!
//! The first two modes take the offsets from the crate and an ideal hash: a point is admissible by a coin with the
//! measured share, and its challenge is a turn of one of 1,500 admissible ones, which are new with t0 for each 40
//! attempts. They score points in full words, as SteerC does, and quarters also by the expected count of hints.
#[allow(dead_code)]
#[path = "../../centred/examples/measure/tools.rs"]
mod tools;

use glaze::centred::File;
use glaze::draw::Draw;
use glaze::fips::{self, GAMMA1, GAMMA2, Public};
use glaze::params::{Format, Q};
use glaze::ring::{self, Int};
use glaze_joined::rows::{self, Row};
use glaze_joined::steer::{self, Table};
use tools::{Coins, Tails, kept, matrix, number, read, spread, word};

const CENTRINGS: [u32; 4] = [3, 4, 5, 6];
const MOVES: [usize; 4] = [6, 8, 10, 12];
type Low = Vec<[i32; 256]>;

/// W + A U mod q.
fn moved(public: &Public, signers: usize, x: &[[u16; 256]], u: &[Int]) -> Vec<[u32; 256]> {
    let mut v = public.image(&[u, &vec![[0; 256]; x.len()]].concat());
    let w = glaze::steer::summed(4092, x, signers);
    v.iter_mut().zip(&w).for_each(|(v, w)| mldsa::ring::add_assign(v, w));
    v
}

fn pass(tails: &Tails, format: Format, low: &[Int], dev2: i64, dev0: i64) -> f64 {
    let mut ones = vec![0.0; format.omega() + 1];
    ones[0] = 1.0;
    for (r, row) in low.iter().enumerate() {
        tails.add(&mut ones, row, if r == 0 { dev0 } else { dev2 });
    }
    ones.iter().sum()
}

/// The products c t0 of 1,500 admissible challenges with a new t0, each row as (-a, a).
fn pool(format: Format, coins: &mut Coins) -> Vec<Vec<[i32; 512]>> {
    let row = |_| [0; 256].map(|_: i64| (coins.word() >> 40) as i64 % 8192 - 4095);
    let (t0, mut out): (Vec<Int>, _) = ((0..format.k()).map(row).collect(), Vec::new());
    while out.len() < 1500 {
        let bytes: Vec<u8> = (0..8).flat_map(|_| coins.word().to_le_bytes()).collect();
        let c = mldsa::sample::challenge(format.set(), &bytes[..format.set().params().hash]);
        let c = c.map(|x| mldsa::ring::centre(x) as i64);
        if glaze::steer::admissible(format, &c) {
            let twice =
                |a: Int| core::array::from_fn(|i| if i < 256 { -a[i] as i32 } else { a[i - 256] as i32 });
            out.push(t0.iter().map(|t| twice(ring::mul_sparse(&c, t))).collect());
        }
    }
    out
}

/// What the points around one sum give, as pairs of score and pass: the first admissible point, the best for each count
/// of moves by the score of SteerC, and, if asked, the best by the expected count of hints.
fn points(
    (format, dev2, dev0): (Format, i64, i64),
    v: &[[u32; 256]],
    pool: &[Vec<[i32; 512]>],
    expected: Option<&[Vec<u32>; 2]>,
    tails: &Tails,
    coins: &mut Coins,
) -> Vec<(i64, f64)> {
    let lo: Low = v.iter().map(|row| fips::decompose(format, row).1).collect();
    let mut near: Vec<usize> = (0..256 * lo.len()).collect();
    near.sort_by_key(|&p| -lo[p / 256][p % 256].abs());
    let (share, reach) = (if format == Format::MlDsa65 { 0.1964 } else { 0.1980 }, (dev2 * 24 / 10) as i32);
    let (mut best, mut low) = (vec![(i64::MAX, Low::new()); 1 + 2 * MOVES.len()], lo.clone());
    for choice in 0..1usize << 12 {
        if (coins.word() >> 11) as f64 / (1u64 << 53) as f64 > share {
            continue;
        }
        let z = coins.word();
        let (c, turn, sign) =
            (&pool[(z >> 32) as usize % pool.len()], z as usize % 256, 1 - (z >> 7 & 2) as i32);
        for r in 0..lo.len() {
            let part = &c[r][256 - turn..512 - turn];
            (0..256).for_each(|i| low[r][i] = lo[r][i].wrapping_add(sign.wrapping_mul(part[i])));
        }
        for p in (0..12).filter(|n| choice >> n & 1 == 1).map(|n| near[n]) {
            low[p / 256][p % 256] -= if lo[p / 256][p % 256] >= 0 { 2 } else { -2 } * GAMMA2 as i32;
        }
        let (mut sum, mut past, mut hints) = (0i64, 0i64, 0);
        for y in low.as_flattened() {
            let gap = (GAMMA2 as i32).wrapping_sub(y.wrapping_abs());
            let close = reach.wrapping_sub(gap.wrapping_abs()).max(0) as i64;
            sum = sum.wrapping_add(close.wrapping_mul(if gap >= 0 { close } else { close.wrapping_neg() }));
            past = past.wrapping_add((gap < 0) as i64);
        }
        let score = sum + 2 * (reach as i64).pow(2) * past;
        for (r, row) in low.iter().enumerate() {
            let Some(tables) = expected else { break };
            let table = &tables[(r > 0) as usize];
            hints +=
                row.iter().map(|y| table[(y.unsigned_abs() >> 10).min(1023) as usize] as i64).sum::<i64>();
        }
        if best[0].1.is_empty() {
            best[0] = (score, low.clone());
        }
        for (at, _) in MOVES.iter().enumerate().filter(|m| choice < 1 << m.1) {
            if score < best[1 + at].0 {
                best[1 + at] = (score, low.clone());
            }
            if expected.is_some() && hints < best[1 + MOVES.len() + at].0 {
                best[1 + MOVES.len() + at] = (hints, low.clone());
            }
        }
    }
    let chance = |low: &Low| {
        let wide: Vec<Int> = low.iter().map(|row| row.map(i64::from)).collect();
        if low.is_empty() { 0.0 } else { pass(tails, format, &wide, dev2, dev0) }
    };
    best.iter().map(|(score, low)| (*score, chance(low))).collect()
}

/// The 640 attempts of one key at one pair of widths: for each, what points gives at each count of centrings.
fn cell(
    format: Format,
    key: u8,
    file: &[u8],
    dev2: i64,
    dev0: i64,
    quarters: bool,
) -> Vec<Vec<Vec<(i64, f64)>>> {
    let seed: u64 = format!("{}{key}{dev2}{dev0}000", if quarters { 9 } else { 7 }).parse().expect("a seed");
    let (mut coins, tails, public) = (Coins::new(seed), Tails::new(), matrix(format, key));
    let mut row = rows::row(if format == Format::MlDsa65 { 213 } else { 203 }).expect("a row");
    (row.core.dev2, row.moves) = (dev2, 6);
    let table = |centrings| Table::new(&public, &Row { centrings, ..row }, File::read(file).expect("a file"));
    let tables = CENTRINGS.map(table);
    // Expected hints in units of 2^-16, by the size of a low part over 2^10.
    let by_size = |dev: i64| {
        let at = |j: usize| tails.tail((GAMMA2 as f64 - (j as f64 + 0.5) * 1024.0) / dev as f64);
        (0..1024).map(|j| (65536.0 * at(j)).round() as u32).collect::<Vec<_>>()
    };
    let (expected, mut products, mut out) = ([by_size(dev0), by_size(dev2)], Vec::new(), Vec::new());
    for attempt in 0..640 {
        if attempt % 40 == 0 {
            products = pool(format, &mut coins);
        }
        let x: Vec<_> =
            (0..format.k()).map(|_| [0; 256].map(|_: u16| (coins.word() >> 40) as u16 % 2048)).collect();
        let (mut last, mut all): (_, Vec<Vec<_>>) = (Vec::new(), Vec::new());
        for table in &tables {
            // The offset does not read mu. More centrings that keep the same offset keep its points.
            let u = (0..).find_map(|mu| steer::steer(table, &[mu; 64], &x)).expect("a pick").offset;
            all.push(if u == last {
                all[all.len() - 1].clone()
            } else {
                let v = moved(&public, 17, &x, &u);
                points((format, dev2, dev0), &v, &products, quarters.then_some(&expected), &tails, &mut coins)
            });
            last = u;
        }
        out.push(all);
    }
    out
}

fn mean(x: &[f64]) -> f64 {
    x.iter().sum::<f64>() / x.len() as f64
}

fn error(x: &[f64]) -> f64 {
    ((mean(&x.iter().map(|v| v * v).collect::<Vec<_>>()) - mean(x).powi(2)).max(0.0) / x.len() as f64).sqrt()
}

/// The means over equal parts of the attempts, in the order of their scores.
fn parts<S: Ord + Copy>(mut all: Vec<(S, f64)>, count: usize) -> String {
    all.sort_by_key(|a| a.0);
    let part = |p: &[(S, f64)]| format!("{:.5}", mean(&p.iter().map(|a| a.1).collect::<Vec<_>>()));
    all.chunks(all.len() / count).map(part).collect::<Vec<_>>().join(" ")
}

fn grid(folder: &str, quarters: bool) {
    let (files, mut jobs) = ([4, 5, 6].map(|key: u8| (key, read(folder, &key.to_string()))), Vec::new());
    let cut = 2 * quarters as i64;
    for (format, second, centred) in
        [(Format::MlDsa87, 20 + cut..33, 3 + cut / 2..8), (Format::MlDsa65, 22 + cut..37, 4..9 - cut / 2)]
    {
        for (dev2, dev0) in second.flat_map(|a| centred.clone().map(move |b| (1000 * a, 10_000 * b))) {
            let keep = kept("format", number(format) as i64) && kept("dev2", dev2) && kept("dev0", dev0);
            let keys = files.iter().filter(|f| keep && kept("keys", f.0 as i64));
            jobs.extend(keys.map(|(key, file)| (format, *key, file, dev2, dev0)));
        }
    }
    // A rule as places in CENTRINGS and among the results of points.
    let rules = [(0, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3), (2, 3), (3, 4)];
    let line = |&(format, key, file, dev2, dev0): &(Format, u8, &Vec<u8>, i64, i64)| {
        let all = cell(format, key, file, dev2, dev0, quarters);
        let of = |(c, m): (usize, usize)| all.iter().map(|a| a[c][m]).collect::<Vec<_>>();
        let both = |rule| {
            let passes: Vec<f64> = of(rule).iter().map(|a| a.1).collect();
            format!("{:.5} {:.5}", mean(&passes), error(&passes))
        };
        let figures = match quarters {
            true => [(2, 7), (3, 8), (2, 3), (3, 4)]
                .map(|rule| parts(of(rule), if rule.1 > 4 { 16 } else { 4 }))
                .join(" "),
            false => rules.map(both).join(" "),
        };
        format!("{} {key} {dev2} {dev0} {figures}", number(format))
    };
    if quarters {
        println!(
            "# format, key, dev2, dev0; the pass in 16 parts of 40 attempts, picked and ordered by expected hints, for the rules"
        );
        println!(
            "# (32, 10) and (64, 12); the pass in four parts, picked and ordered by the score of SteerC, for the same rules"
        );
    } else {
        println!(
            "# format, key, dev2, dev0; pass and error over 640 attempts for the rules (centrings, moves) = (8, 0), (32, 0),"
        );
        println!(
            "# (64, 0), (8, 6), (8, 8), (8, 10), (32, 10), (64, 12), where moves = 0 is the first admissible point"
        );
    }
    spread(&jobs, line).iter().for_each(|line| println!("{line}"));
}

/// A hundred attempts under the crate's rule, with a new t0: score, pass of the hints, and of the box on polynomial 0.
fn hundred(row: &Row, key: u8, file: &[u8], part: u8) -> Vec<(u64, f64, f64)> {
    let (c, tails) = (row.core, Tails::new());
    let (mut d, mut public) =
        (Draw::new("glaze-joined/test", &[b"grid", &[c.number, key, part]]), matrix(c.format, key));
    public.t0.iter_mut().flatten().for_each(|t| *t = d.below(8192) as i64 - 4095);
    let table = Table::new(&public, row, File::read(file).expect("a file"));
    let attempt = |at: u8| {
        let x: Vec<_> = (0..c.format.k()).map(|_| [0; 256].map(|_: u16| d.below(2048) as u16)).collect();
        let Some(pick) = steer::steer(&table, &[at; 64], &x) else { return (u64::MAX, 0.0, 0.0) };
        let v = moved(&public, c.signers, &x, &pick.offset);
        let low = |r: usize| -> Int {
            let ct0 = ring::mul_sparse(&pick.c, &public.t0[r]);
            let sum = |i: usize| v[r][i] as i64 + ct0[i] - 2 * GAMMA2 * pick.w1[r][i] as i64;
            core::array::from_fn(|i| (sum(i) + Q / 2).rem_euclid(Q) - Q / 2)
        };
        let bound = (GAMMA1 - c.format.beta()) as f64 - 0.5;
        let inside =
            pick.offset[0].iter().map(|&u| 1.0 - tails.beyond(u as f64, bound, c.dev1 as f64)).product();
        (
            pick.score,
            pass(&tails, c.format, &(0..v.len()).map(low).collect::<Vec<_>>(), c.dev2, c.dev0),
            inside,
        )
    };
    (0..100).map(attempt).collect()
}

/// 2,000 attempts on each of three keys that the grid does not read, or on those that the word keys= names.
fn at_rows(folder: &str) {
    let keys = word("keys").unwrap_or(vec![11, 13, 15]);
    let files: Vec<_> = keys.iter().map(|key| (*key as u8, read(folder, &key.to_string()))).collect();
    println!(
        "# row, format, dev1, dev2, dev0, attempts, hint pass, its error, its four quarters in the order of the scores,"
    );
    println!("# the pass of the box on polynomial 0, and of both");
    for row in rows::ROWS.iter().filter(|r| kept("rows", r.core.number as i64)) {
        let jobs: Vec<_> = files.iter().flat_map(|f| (0..20).map(move |part| (f, part))).collect();
        let all = spread(&jobs, |(f, part)| hundred(row, f.0, &f.1, *part)).concat();
        let column = |f: fn(&(u64, f64, f64)) -> f64| all.iter().map(f).collect::<Vec<_>>();
        let (c, hints) = (row.core, column(|a| a.1));
        print!("{} {} {} {} {} {} ", c.number, number(c.format), c.dev1, c.dev2, c.dev0, all.len());
        print!(
            "{:.5} {:.5} {} ",
            mean(&hints),
            error(&hints),
            parts(all.iter().map(|a| (a.0, a.1)).collect(), 4)
        );
        println!("{:.5} {:.5}", mean(&column(|a| a.2)), mean(&column(|a| a.1 * a.2)));
    }
}

/// Medians of 31 samples under key 1. With a first cell of zero the rule stops at its first admissible point, so 32
/// centrings take 24 centrings and 24 searches more than eight do. A centring is timed as Centre with its image.
fn times(folder: &str) {
    let (bytes, mut d) = (read(folder, "1"), Draw::new("glaze-joined/test", &[b"times"]));
    for row in [213, 203].map(|x| rows::row(x).expect("a row")) {
        let (public, file, k) =
            (matrix(row.core.format, 1), File::read(&bytes).expect("a file"), row.core.format.k());
        let mut cells: Vec<Vec<_>> =
            (0..32).map(|_| (0..k).map(|_| [0; 256].map(|_: u16| d.below(2048) as u16)).collect()).collect();
        cells.iter_mut().for_each(|x| x[0][0] = 0);
        let time = |call: &dyn Fn(&Vec<[u16; 256]>) -> u32| {
            harness::Row::time("", &Default::default(), "", || cells.iter().map(call).max()).value / 32.0
        };
        let rule = |centrings| {
            let table =
                Table::new(&public, &Row { centrings, moves: 6, ..row }, File::read(&bytes).expect("a file"));
            time(&|x| steer::steer(&table, &[7; 64], x).is_some() as u32)
        };
        let centring = time(&|x| {
            let mut y =
                file.centre(&x[0].map(|v| 4092 * v as u32)).map(|v| mldsa::ring::reduce_signed(v as i64));
            mldsa::ring::ntt(&mut y);
            let mut image: Vec<_> = (0..k).map(|r| mldsa::ring::product(&public.a.rows[r][0], &y)).collect();
            image.iter_mut().for_each(mldsa::ring::intt);
            image.iter().map(|p| p[0]).sum()
        });
        let (eight, all) = (rule(3), rule(5));
        print!(
            "row {}: 8 and 32 centrings with their searches {eight:.3} and {all:.3} ms; ",
            row.core.number
        );
        println!(
            "eight centrings {:.3} ms; 24 searches {:.3} ms",
            8.0 * centring,
            all - eight - 24.0 * centring
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let folder = args.get(2).expect("a mode and a folder");
    match args[1].as_str() {
        "widths" => grid(folder, false),
        "quarters" => grid(folder, true),
        "rows" => at_rows(folder),
        "times" => times(folder),
        _ => panic!("no such mode"),
    }
}
