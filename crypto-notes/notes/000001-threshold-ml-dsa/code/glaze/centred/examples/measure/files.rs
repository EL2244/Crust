//! The files. For each key the four stages of Make run on the crate's sweeps, and step 5 runs twice on the same rows:
//! here, with coins from 16 fixed streams (i.bin), and in the crate under a seed (i-crate.bin, its first offer, with no
//! test). Key 1 also gives the poorer files of Table 6.
use crate::reduce::{self, Int, Real, add, add_int};
use crate::{Alone, DIM, KEYS, N, REDUCED, Tails, kept, matrix, spread};
use glaze::centred::{self, File};
use glaze::draw::Draw;
use glaze::fips::{self, GAMMA2, Public};
use glaze::params::{Format, Q};
use glaze_centred::Basis;

const PLANES: usize = 192;
const LAMBDA: i64 = 14;
const HEAD: usize = 618_304;
const STAGES: [(usize, f64); 4] = [(2, 2000.0), (10, 300.0), (20, 300.0), (20, 100.0)];

/// Step 1: the rows (q e_j, 0) and (16 X^j A_00 mod q, 14 e_j).
fn start(public: &Public) -> Int {
    let mut a = public.a.rows[0][0];
    mldsa::ring::intt(&mut a);
    let mut rows = vec![vec![0; DIM]; DIM];
    for j in 0..N {
        (rows[j][j], rows[N + j][N + j]) = (Q, LAMBDA);
        for i in 0..N {
            let turned = if i >= j { a[i - j] as i64 } else { -(a[i + N - j] as i64) };
            rows[N + j][i] = (16 * turned).rem_euclid(Q);
        }
    }
    rows
}

fn mu(l: &Real) -> impl Iterator<Item = f64> {
    (0..PLANES).flat_map(move |j| (j + 1..DIM).map(move |i| (512.0 * l[i][j] / l[j][j]).round()))
}

/// The layout of Table 3.
fn encode(l: &Real, b: &Int, v0: &[i64]) -> Vec<u8> {
    let d = reduce::dual(b, LAMBDA).expect("a basis of the lattice");
    let pair = |j: usize, p: usize| d[2 * p][DIM + j] & 15 | d[2 * p + 1][DIM + j] << 4;
    let mut out: Vec<u8> = (0..DIM).flat_map(|j| (0..N / 2).map(move |p| pair(j, p))).collect();
    out.extend(mu(l).flat_map(|m| (m as i16).to_le_bytes()));
    for row in b.iter().map(|r| &r[..]).chain([v0]) {
        out.extend(row[N..].iter().flat_map(|y| (y / LAMBDA).to_le_bytes().into_iter().take(3)));
    }
    out
}

/// Step 5, on 16 streams of 200,000 tries. The first 2,000 tries of a stream fix its cut. With shortest it keeps the
/// shortest vector of all tries.
fn search(l: &Real, b: &Int, shortest: bool) -> Vec<i64> {
    let (tails, mut best, mut keep) = (Tails::new(), f64::MAX, Vec::new());
    for mut coins in 1..=16u64 {
        let (mut seen, mut cut) = (Vec::new(), f64::MAX);
        for at in 0..200_000 {
            let (mut x, mut r, mut length) = ([0i64; 160], [0.0; 160], 0.0);
            for _ in 0..4 {
                coins = coins.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                x[110 + (coins >> 33) as usize % 50] += 1 - (coins >> 62 & 2) as i64;
            }
            for j in (0..160).rev() {
                x[j] -= (r[j] / l[j][j]).round() as i64;
                add(&mut r[..=j], x[j] as f64, &l[j]);
                length += r[j] * r[j];
            }
            if length <= 0.0 {
                continue;
            }
            if at < 2000 {
                seen.push(length);
                if at == 1999 {
                    seen.sort_by(f64::total_cmp);
                    cut = seen[2000 / 64];
                }
            }
            if if shortest { length >= best } else { at < 2000 || length > cut } {
                continue;
            }
            let mut v = vec![0; DIM];
            x.iter().zip(b).filter(|c| *c.0 != 0).for_each(|(&c, row)| add_int(&mut v, c, row));
            let hints: f64 = v[..N].iter().map(|&u| tails.beyond(u as f64 / 16.0, GAMMA2 as f64, 7e4)).sum();
            let square: f64 = v[N..].iter().map(|&y| (y as f64 / LAMBDA as f64).powi(2)).sum();
            let cost = if shortest { length } else { hints + square / 256.0 / 4e8 * 0.2 };
            if cost < best && square > 0.0 {
                (best, keep) = (cost, v);
            }
        }
    }
    keep
}

/// Size reduction of all rows, in place of Seysen's reduction. The lengths of Gram and Schmidt stay.
fn size_reduced(mut b: Int) -> Int {
    for _ in 0..2 {
        let mut l = reduce::factor(&b, &Alone);
        for (i, j) in (1..DIM).flat_map(|i| (0..i).rev().map(move |j| (i, j))) {
            let c = (l[i][j] / l[j][j]).round();
            if c != 0.0 {
                let ((l1, l2), (b1, b2)) = (l.split_at_mut(i), b.split_at_mut(i));
                add(&mut l2[0][..=j], -c, &l1[j]);
                add_int(&mut b2[0], -c as i64, &b1[j]);
            }
        }
    }
    b
}

/// What the rows give: (T1), (T2), the rows (q e_j, 0) that stay, and the largest length above index 191 over q.
fn of_rows(l: &Real, b: &Int) -> String {
    let stay = b.iter().filter(|r| r[N..].iter().all(|&y| y == 0)).count();
    let tail = (PLANES..DIM).map(|i| l[i][i].abs()).fold(0.0, f64::max) / Q as f64;
    let largest = mu(l).map(f64::abs).fold(0.0, f64::max);
    format!("{:.0} {largest} {stay} {tail:.4}", reduce::potential(l))
}

/// Centre on 400 uniform targets, in words of 64 bits beside the crate's program.
fn of_centre(public: &Public, bytes: &[u8]) -> String {
    let (file, mut d) = (File::read(bytes).expect("a file"), Draw::new("glaze-centred/test", &[b"targets"]));
    let three = |at: usize| (i32::from_le_bytes([0, bytes[at], bytes[at + 1], bytes[at + 2]]) >> 8) as i64;
    let ys: Vec<i64> = (0..DIM * N).map(|i| three(225_088 + 3 * i)).collect();
    let mus: Vec<i64> =
        bytes[65_536..225_088].chunks(2).map(|x| i16::from_le_bytes([x[0], x[1]]) as i64).collect();
    let (mut most, mut wraps, mut term, mut offset, mut low) = ([0i64; 3], 0, 0.0, 0.0, [0.0; N]);
    for _ in 0..400 {
        let w = [0; N].map(|_: u32| d.below(Q as u64) as u32);
        let (mut g, mut at) = (file.start(&w).map(i64::from), mus.len());
        for j in (0..PLANES).rev() {
            at -= DIM - 1 - j;
            let a = 512 * g[j] + mus[at..].iter().zip(&g[j + 1..]).map(|(m, x)| m * x).sum::<i64>() + 4096;
            g[j] -= 16 * (a >> 13);
            most = [most[0].max(g[j].abs()), most[1].max(a.abs()), most[2]];
        }
        let sum: [i64; N] = core::array::from_fn(|p| (0..DIM).map(|j| g[j] * ys[N * j + p]).sum());
        let y = file.centre(&w).map(i64::from);
        wraps += (sum != y.map(|x| 16 * x)) as usize;
        most[2] = sum.iter().fold(most[2], |m, x| m.max(x.abs()));
        term += g.iter().map(|x| x.abs()).sum::<i64>() as f64 / 16384.0 / 400.0;
        offset += y.iter().map(|&x| (x * x) as f64).sum::<f64>() / 400.0 / 256.0;
        let mut u = vec![[0; N]; 11];
        u[0] = y;
        let mut v = public.image(&u)[0];
        mldsa::ring::add_assign(&mut v, &w);
        let lo = fips::decompose(public.format, &v).1;
        (0..N).for_each(|p| low[p] += (lo[p] as f64).powi(2) / 400.0);
    }
    // A uniform place has a root mean square of 151,000.
    let centred: Vec<f64> = low.iter().copied().filter(|&x| x.sqrt() <= 130_000.0).collect();
    let root = |x: &[f64]| (x.iter().sum::<f64>() / x.len().max(1) as f64).sqrt().abs();
    let v0: Vec<f64> = file.v0().iter().map(|&x| (x as f64).powi(2)).collect();
    let sizes = most.map(|x| format!("{:.1}", (x as f64).log2())).join(" ");
    let (all, uniform, off) = (root(&low), N - centred.len(), root(&centred));
    format!("{sizes} {wraps} {term:.2} {all:.0} {uniform} {off:.0} {:.0} {:.0}", offset.sqrt(), root(&v0))
}

fn one_key(folder: &str, key: u8) -> String {
    let public = matrix(Format::MlDsa65, key);
    let mut lines = String::new();
    let mut keep = |name: &str, l: &Real, b: &Int, file: &[u8]| {
        std::fs::write(format!("{folder}/{name}.bin"), file).expect("a folder");
        let bd: String = centred::digest(&public.rho, file)[..8].iter().map(|x| format!("{x:02x}")).collect();
        lines += &format!("{name} {bd} {} {}\n", of_rows(l, b), of_centre(&public, file));
    };
    let mut b = start(&public);
    for (stage, (beta, slow)) in STAGES.into_iter().enumerate() {
        reduce::reduce(&mut b, beta, slow, &Alone);
        if key == 1 && (stage == 1 || stage == 2) {
            let l = reduce::factor(&b, &Alone);
            let name = if stage == 1 { "1-two-stages" } else { "1-three-stages" };
            keep(name, &l, &b, &encode(&l, &b, &search(&l, &b, false)));
        }
    }
    let l = reduce::factor(&b, &Alone);
    let v0 = search(&l, &b, false);
    let file = encode(&l, &b, &v0);
    keep(&key.to_string(), &l, &b, &file);
    let mut basis = Basis::make(&public, &Alone).expect("a basis");
    let made = basis.file(&[key; 32], &Alone, |_| true).expect("a file");
    assert!(made[..HEAD] == file[..HEAD], "the crate stops at these rows");
    keep(&format!("{key}-crate"), &l, &b, &made);
    if key == 1 {
        keep("1-shortest", &l, &b, &encode(&l, &b, &search(&l, &b, true)));
        let sized = size_reduced(b);
        let l = reduce::factor(&sized, &Alone);
        keep("1-size-reduced", &l, &sized, &encode(&l, &sized, &v0));
        lines += &format!("# file 1 is the file reduced of the vectors: {}\n", file == REDUCED);
        let other = of_centre(&matrix(Format::MlDsa65, 2), &file);
        lines += &format!("# control, file 1 under key 2, from g on: {other}\n");
    }
    lines
}

pub fn run(folder: &str) {
    std::fs::create_dir_all(folder).expect("a folder");
    println!(
        "# file, bd (8 bytes), potential, largest Mu, rows (q e_j, 0), largest length above index 191 over q;"
    );
    println!(
        "# on 400 targets: log2 of the largest g, a and sum of Centre, targets with a wrap, mean sum of |g| over 2^14,"
    );
    println!(
        "# root mean square of the low parts, uniform places, the same off these places, of the offset, and of v0"
    );
    let keys: Vec<u8> = KEYS.into_iter().filter(|&k| kept("keys", k as i64)).collect();
    spread(&keys, |&key| one_key(folder, key)).iter().for_each(|lines| print!("{lines}"));
}
