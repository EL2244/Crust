//! Laws that the Lean tie takes as given, played against the calls of src/ext.rs. lean/LAWS.md tells what a law is.
//!
//! The rows and primes come from Lean (laws/values.txt, from lean/ties/test/laws/graupel.sh). The model leaves the values of
//! these calls free, so the tests play forms, lengths and linear relations.
macro_rules! on_clean_stack {
    ($body:block) => {
        $body
    };
}
#[allow(dead_code)]
#[path = "../src/ext.rs"]
mod ext;

use graupel::engine::{Engine, public_vectors};
use graupel::hash::block_id;
use graupel::table::Table;
use graupel_fhe::adjoint::Weights;
use graupel_fhe::opening::{DEGREE as SMALL, Ring};
use graupel_fhe::table::{Row, RowKind};
use rayon::prelude::*;

const MAIN: usize = 61_440;
/// The places At.sk2, At.ok, At.g, At.gok, At.s and At.a of the long row.
const AT: [usize; 7] = [0, 61_440, 122_880, 138_240, 143_040, 219_840, 222_656];

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Sized count bits: an eighth of the values lie at each end of the range, and the others are uniform.
    fn sized(&mut self, count: usize, bits: u32) -> Vec<i64> {
        let most = (1 << bits) - 1;
        let mut one = || match self.word() % 8 {
            0 => most,
            1 => -most,
            _ => (self.word() % (2 * most as u64 + 1)) as i64 - most,
        };
        (0..count).map(|_| one()).collect()
    }

    /// Values below p in the same way.
    fn below(&mut self, count: usize, p: u64) -> Vec<u64> {
        (0..count)
            .map(|_| [0, p - 1].get(self.word() as usize % 8).copied().unwrap_or(self.word() % p))
            .collect()
    }

    fn half(&mut self, row: &Row) -> Vec<u32> {
        row.primes.iter().flat_map(|&p| self.below(row.count, p)).map(|x| x as u32).collect()
    }
}

fn numbers(line: &str) -> Vec<u64> {
    line.split(' ').filter_map(|word| word.parse().ok()).collect()
}

/// The 34 primes of the claims.
fn primes() -> Vec<u64> {
    numbers(include_str!("../laws/values.txt").lines().next().unwrap())
}

/// offset r, as a group and a quarter.
fn groups(rows: &[Row]) -> Vec<[usize; 2]> {
    let before =
        |r: usize| rows[..r].iter().filter(|row| row.kind != RowKind::Seed).map(|row| row.count).sum();
    let offset =
        |r: usize| if rows[r].kind == RowKind::Seed { MAIN * (51 + rows[r].number) } else { before(r) };
    (0..rows.len()).map(|r| [offset(r) / MAIN, offset(r) % MAIN / SMALL]).collect()
}

fn formed(row: &Row, half: &[u32]) -> bool {
    half.len() == row.primes.len() * row.count
        && half.iter().enumerate().all(|(n, &x)| u64::from(x) < row.primes[n / row.count])
}

type Halves = Option<Box<[Vec<u32>; 2]>>;

/// Both halves of each row at the prime p, if the row holds it.
fn halves_at(p: u64, rows: &[Row], mut half: impl FnMut(usize, usize, usize) -> Vec<u32>) -> Vec<Halves> {
    let at = |r: usize| rows[r].primes.iter().position(|&x| x == p);
    (0..rows.len()).map(|r| at(r).map(|limb| Box::new([half(r, 0, limb), half(r, 1, limb)]))).collect()
}

/// The secrets of Pulled, then gamma and the constant.
fn flat(w: &Weights) -> Vec<u64> {
    let secrets = [&w.main, &w.square, &w.opening, &w.lock_keys, &w.lock_products, &w.signing];
    secrets.into_iter().chain([&w.gamma]).flatten().copied().chain([w.constant]).collect()
}

fn dot(w: &[u64], x: &[i64], p: u64) -> u64 {
    w.iter().zip(x).fold(0, |sum, (&w, &x)| (sum + w * x.rem_euclid(p as i64) as u64) % p)
}

/// Refine.GraupelKeygen.Forms, rows and label: the calls give the 72 shapes, and the label of each of the 14 kinds.
#[test]
fn law_forms_rows_label() {
    let rows = ext::rows_in_order();
    assert_eq!(rows.len() + 1, include_str!("../laws/values.txt").lines().count());
    for (row, line) in rows.iter().zip(include_str!("../laws/values.txt").lines().skip(1)) {
        assert_eq!(ext::label(row.kind), line.split(' ').next().unwrap().as_bytes());
        assert_eq!([&[row.number as u64, row.count as u64], &row.primes[..]].concat(), numbers(line));
    }
    assert_eq!(rows.chunk_by(|a, b| a.kind == b.kind).count(), 14);
}

/// Forms, lock: on each of the 20 lock rows and values below 2^52 in size, the call returns a formed half that is a
/// function of its inputs.
#[test]
fn law_forms_lock() {
    let mut r = Rng(1);
    for row in ext::rows_in_order().iter().filter(|row| row.kind == RowKind::Lock) {
        let (ok, g, gok, c1) = (r.sized(SMALL, 52), r.sized(960, 52), r.sized(SMALL, 52), r.half(row));
        let c0 = ext::lock_row(row, &ok, &g, &gok, &c1);
        assert!(formed(row, &c0) && c0 == ext::lock_row(row, &ok, &g, &gok, &c1), "row {}", row.number);
    }
}

fn dealer(xi: &[i64], gamma: &[i64]) -> graupel_fhe::dealer::Dealer {
    ext::dealer(&xi[..AT[1]], &xi[AT[1]..AT[2]], &xi[AT[2]..AT[3]], &xi[AT[5]..], gamma)
}

/// Forms, main: on each of the 48 rows, secrets below 2^52 and errors below 2^14 in size, the call returns a formed
/// half that is a function of its inputs, also from a second dealer that forms the rows in the other order.
#[test]
fn law_forms_main() {
    let mut r = Rng(2);
    let (xi, gamma, rows) = (r.sized(AT[6], 52), r.sized(128, 52), ext::rows_in_order());
    let inputs = Vec::from_iter(rows[24..].iter().map(|row| (row, r.half(row), r.sized(MAIN, 14))));
    let (first, second) = (dealer(&xi, &gamma), dealer(&xi, &gamma));
    let c0 = Vec::from_iter(inputs.iter().map(|(row, c1, e)| ext::main_row(&first, row, c1, e)));
    for ((row, c1, e), c0) in inputs.iter().zip(c0).rev() {
        assert!(formed(row, &c0) && c0 == ext::main_row(&second, row, c1, e), "{row:?}");
    }
}

/// Refine.GraupelKeygen.Adds: row (a + b) + row 0 = row a + row b modulo each prime, on each of the 48 rows of the
/// main ring, with errors of up to 60 bits.
#[test]
fn law_adds() {
    let mut r = Rng(3);
    let dealer = dealer(&r.sized(AT[6], 52), &r.sized(128, 52));
    for row in &ext::rows_in_order()[24..] {
        let (c1, a, b) = (r.half(row), r.sized(MAIN, 60), r.sized(MAIN, [14, 60][row.number % 2]));
        let both = Vec::from_iter(a.iter().zip(&b).map(|(a, b)| a + b));
        let [w, x, y, z] = [both, vec![0; MAIN], a, b].map(|e| ext::main_row(&dealer, row, &c1, &e));
        let sum = |x: &[u32], y: &[u32], n: usize| (u64::from(x[n]) + u64::from(y[n])) % row.primes[n / MAIN];
        assert!((0..w.len()).all(|n| sum(&w, &x, n) == sum(&y, &z, n)), "{row:?}");
        assert!(x != y, "control: the error counts");
    }
}

/// Forms, pull, and Refine.GraupelKeygen.Weighs: at each of the 34 primes and on any halves, pull_back returns values
/// below the prime in the stated lengths, is linear in eta and in alpha, and reads alpha at groups that hold the prime
/// alone. A map of this form weighs integer errors, since the rows of a group share their primes.
#[test]
fn law_weighs_forms_pull() {
    let (rows, adjoint) = (ext::rows_in_order(), ext::adjoint());
    let groups = groups(&rows);
    let shared = |r: usize| groups[r][0] != groups[r - 1][0] || rows[r].primes == rows[r - 1].primes;
    assert!((1..72).all(shared));
    primes().into_par_iter().for_each(|p| {
        let mut r = Rng(p);
        let halves =
            halves_at(p, &rows, |at, _, _| r.below(rows[at].count, p).iter().map(|&x| x as u32).collect());
        let pull =
            |eta: &[u64], alpha: &[u64]| ext::pull_back(&adjoint, p, eta, &rows, &groups, &halves, alpha);
        let ([eta, other_eta], [alpha, other]) =
            ([0; 2].map(|_| r.below(MAIN, p)), [0; 2].map(|_| r.below(55, p)));
        let w = pull(&eta, &alpha);
        let parts = [&w.main, &w.square, &w.opening, &w.lock_keys, &w.lock_products, &w.signing, &w.gamma];
        assert_eq!(parts.map(Vec::len), [61_440, 61_440, 15_360, 4_800, 76_800, 2_816, 128]);
        let (w, k) = (flat(&w), r.word() % p);
        assert!(w.iter().all(|&x| x < p));
        let plus = |x: &[u64], y: &[u64]| Vec::from_iter(x.iter().zip(y).map(|(x, y)| (x + k * y) % p));
        assert!(flat(&pull(&plus(&eta, &other_eta), &alpha)) == plus(&w, &flat(&pull(&other_eta, &alpha))));
        assert!(flat(&pull(&eta, &plus(&alpha, &other))) == plus(&w, &flat(&pull(&eta, &other))));
        let held = |b: usize| (0..72).any(|at| groups[at][0] == b && halves[at].is_some());
        let kept = Vec::from_iter((0..55).map(|b| if held(b) { alpha[b] } else { other[b] }));
        assert!(flat(&pull(&eta, &kept)) == w, "prime {p}");
    });
}

/// formRow: row r on the values xi and gamma, with the error e.
fn form_row(xi: &[i64], dealer: &graupel_fhe::dealer::Dealer, row: &Row, c1: &[u32], e: &[i64]) -> Vec<u32> {
    let ok = &xi[AT[2]..AT[3]];
    match row.kind {
        RowKind::SigningKey | RowKind::Zero => {
            let ring = Ring::new();
            let (mut c0, mut s1) = (ring.from_integers(e), ring.from_integers(&xi[AT[5]..][..1_280]));
            ring.scale(&mut s1, &ring.scaled(u64::from(row.kind == RowKind::SigningKey), 8_380_417));
            ring.add(&mut c0, &s1);
            ring.subtract(&mut c0, &ring.mul(&ring.from_residues(c1), &ring.from_integers(ok)));
            ring.residues(&c0, SMALL).to_vec()
        }
        RowKind::Lock => {
            let key = row.number / 4;
            let c0 = ext::lock_row(
                row,
                ok,
                &xi[AT[3] + 960 * key..][..960],
                &xi[AT[4] + SMALL * key..][..SMALL],
                c1,
            );
            let more =
                |(n, x): (usize, u32)| (i64::from(x) + e[n % SMALL]).rem_euclid(row.primes[n / SMALL] as i64);
            c0.into_iter().enumerate().map(|x| more(x) as u32).collect()
        }
        _ => ext::main_row(dealer, row, c1, e),
    }
}

/// Refine.GraupelKeygen.Explains: a table of rows on values xi and gamma with errors g has g = ct - lin (xi, gamma)
/// under the weights of pull_back, on all 72 rows and at all 34 primes. Values have up to 52 bits and errors up to
/// 60, so they meet all residues. The relation makes g a function of the limbs, so each table arises in this way.
#[test]
fn law_explains() {
    let (mut r, rows, adjoint) = (Rng(4), ext::rows_in_order(), ext::adjoint());
    let (xi, gamma, groups) = (r.sized(AT[6], 52), r.sized(128, 52), groups(&rows));
    let dealer = dealer(&xi, &gamma);
    let row = |row: &Row| {
        let (c1, g) = (r.half(row), r.sized(row.count, 60));
        ([form_row(&xi, &dealer, row, &c1, &g), c1], g)
    };
    let table = Vec::from_iter(rows.iter().map(row));
    let values = [xi, gamma, vec![1]].concat();
    primes().into_par_iter().for_each(|p| {
        let mut r = Rng(p);
        let (eta, alpha) = (r.below(MAIN, p), Vec::from_iter((0..55).map(|_| 1 + r.word() % (p - 1))));
        let halves = halves_at(p, &rows, |at, h, limb| {
            table[at].0[h].chunks(rows[at].count).nth(limb).unwrap().into()
        });
        let term = |at: usize| alpha[groups[at][0]] * dot(&eta[SMALL * groups[at][1]..], &table[at].1, p) % p;
        let due = (0..72).filter(|&at| halves[at].is_some()).map(term).sum::<u64>() % p;
        let w = flat(&ext::pull_back(&adjoint, p, &eta, &rows, &groups, &halves, &alpha));
        assert_eq!(dot(&w, &values, p), due, "prime {p}");
    });
}

/// Forms, trial: on bytes that fit the limbs, the call returns, and its result is a function of the bytes. Here the
/// words are uniform or at the ends of their range. Two calls on other counts of threads give one result, the hash of
/// the table and the 98 bounds of block 0 of the zero coin. The test loads the table and evaluates a block three times.
#[test]
fn law_forms_trial() {
    let mut r = Rng(5);
    let mut table = Vec::from_iter((0..32).map(|_| r.word() as u8));
    for row in ext::rows_in_order() {
        graupel::table::write_row(&mut table, &row, &r.half(&row));
    }
    let pool = rayon::ThreadPoolBuilder::new().num_threads(rayon::current_num_threads() + 1).build().unwrap();
    std::thread::scope(|scope| {
        let first = scope.spawn(|| ext::trial(&table).unwrap());
        let second = scope.spawn(|| pool.install(|| ext::trial(&table).unwrap()));
        let loaded = Table::load(&table).unwrap();
        let block = loaded.engine().evaluate(&public_vectors(&block_id(&[0; 64], 0)));
        let due = (graupel::table::table_hash(&table), loaded.engine().bounds(&block));
        assert!(due.1.len() == 784 && first.join().unwrap() == due && second.join().unwrap() == due);
    });
}
