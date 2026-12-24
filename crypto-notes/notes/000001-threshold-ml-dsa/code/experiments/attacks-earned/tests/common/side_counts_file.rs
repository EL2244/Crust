//! A maker of poor files. It reads a true file, the public key and what Rate gives on seeds of its own.
//!
//! Some first rows of a reduced basis have Y = 0 and add nothing to an offset. The maker drops up to eleven of them,
//! moves the other rows of nearest plane down, and puts a switch in the rows that come free: n bits of the target, and
//! n - 1 rows that form their OR. The last of these adds a fixed vector, which the rows below it round off together
//! with the target. So all offsets but one in 2^n move by a shift of the maker's choice, up to a small fixed rest, and keep
//! the spread of true offsets. The shift is as long as the bounds on size and on squares allow at the places where true
//! offsets vary least, and it moves all places of row 0 toward an edge until the predicted hints near their bound.
use attacks_earned::source;
use mldsa::{PublicKey, Q};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const DIM: usize = 512;
const PLANES: usize = 192;
const MU_AT: usize = 65_536;
const Y_AT: usize = 225_088;
type Vector = [i64; 256];

/// One run of Rate: the hints in units of 2^-17, the squares and the largest entry.
pub type Sums = (u64, u64, u32);

#[derive(Clone)]
struct Tables {
    dual: Vec<[u8; 256]>,
    mu: Vec<[i16; DIM]>,
    y: Vec<Vector>,
    /// The short vector at the end of the file, as a list.
    short: Vec<Vector>,
}
impl Tables {
    fn read(b: &[u8]) -> Tables {
        let dual = b[..MU_AT].chunks(128).map(|r| std::array::from_fn(|p| (r[p / 2] >> (4 * (p % 2))) & 15));
        let mut words = b[MU_AT..Y_AT].chunks(2).map(|x| i16::from_le_bytes([x[0], x[1]]));
        let mu = (0..PLANES).map(|j| std::array::from_fn(|i| if i > j { words.next().unwrap() } else { 0 }));
        let entry = |r: &[u8], p: usize| i32::from_le_bytes([0, r[3 * p], r[3 * p + 1], r[3 * p + 2]]) >> 8;
        let mut y: Vec<Vector> =
            b[Y_AT..].chunks(768).map(|r| std::array::from_fn(|p| entry(r, p).into())).collect();
        let short = y.split_off(DIM);
        Tables { dual: dual.collect(), mu: mu.collect(), y, short }
    }
    fn write(&self) -> Vec<u8> {
        let dual = self.dual.iter().flat_map(|r| r.chunks(2).map(|x| x[0] | x[1] << 4));
        let mu = (0..PLANES).flat_map(|j| &self.mu[j][j + 1..]).flat_map(|x| x.to_le_bytes());
        let y = self.y.iter().chain(&self.short).flatten().flat_map(|x| x.to_le_bytes().into_iter().take(3));
        dual.chain(mu).chain(y).collect()
    }
    /// Centre, and what nearest plane leaves on each of its rows, in units of 2^-13.
    fn centre(&self, w: &Vector) -> (Vector, [i64; PLANES]) {
        let q = i64::from(Q);
        let f = w.map(|x| ((((x << 16) + q / 2) / q + 128) >> 8) & 15);
        let start =
            |r: &[u8; 256]| (r.iter().zip(f).map(|(&d, f)| i64::from(d) * f).sum::<i64>() + 8) % 16 - 8;
        let (mut g, mut rest) = (self.dual.iter().map(start).collect::<Vec<_>>(), [0; PLANES]);
        for j in (0..PLANES).rev() {
            let a = 512 * g[j] + (j + 1..DIM).map(|i| i64::from(self.mu[j][i]) * g[i]).sum::<i64>() + 4096;
            (g[j], rest[j]) = (g[j] - 16 * (a >> 13), (a & 8191) - 4096);
        }
        let sum = |p: usize| g.iter().zip(&self.y).map(|(g, y)| g * y[p]).sum::<i64>();
        (std::array::from_fn(|p| sum(p) << 40 >> 44), rest)
    }
    /// The file whose offsets move by about t, while row 0 of their images moves by about a.
    fn shifted(&self, key: &PublicKey, t: &Vector, a: &Vector) -> Vec<u8> {
        let (q, k) = (i64::from(Q), key.a.rows.len());
        let (mut u, mut image) = (vec![[0; 256]; key.a.rows[0].len()], vec![[0; 256]; k]);
        u[0] = t.map(|x| x.rem_euclid(q) as u32);
        key.a.times(&u, &mut image);
        let (y, rest) = self.centre(&std::array::from_fn(|p| (i64::from(image[0][p]) - a[p]).rem_euclid(q)));
        let bits = self.y.iter().take(11).take_while(|r| r.iter().all(|&x| x == 0)).count().div_ceil(2);
        let (mut out, free) = (self.clone(), 2 * bits - 1);
        let switch = PLANES - free;
        for j in 0..PLANES {
            (out.dual[j], out.mu[j], out.y[j]) = ([0; 256], [0; DIM], [0; 256]);
            if j < switch {
                (out.dual[j], out.y[j]) = (self.dual[j + free], self.y[j + free]);
                out.mu[j][..switch].copy_from_slice(&self.mu[j + free][free..PLANES]);
                out.mu[j][PLANES..].copy_from_slice(&self.mu[j + free][PLANES..]);
                out.mu[j][switch] = ((rest[j + free] + 8) >> 4) as i16;
            }
        }
        out.y[switch] = std::array::from_fn(|p| t[p] + y[p]);
        // The last rows read 0 or -8. Each row below them reads 16 if the row above it or one more bit is not 0.
        (0..bits).for_each(|n| out.dual[PLANES - bits + n][40 * n + 17] = 8);
        for n in 1..bits {
            let row = PLANES - bits - n;
            (out.mu[row][row + 1], out.mu[row][PLANES - bits + n]) = (if n == 1 { 640 } else { -320 }, 640);
        }
        out.write()
    }
}

/// A poor file from a true one. rate gives the sums of Rate on a file and a seed.
pub fn poor(file: &[u8], pk: &[u8], rate: impl Fn(&[u8], &[u8; 32]) -> Sums) -> Vec<u8> {
    let (tables, key) =
        (Tables::read(file), PublicKey::expand(attacks_earned::algebra::set_of(pk), pk).unwrap());
    assert!(tables.y[..3].iter().flatten().all(|&x| x == 0) && tables.write() == file);
    let mean = |b: &[u8]| {
        let all: Vec<Sums> = (0..24).map(|n| rate(b, &source("maker", 0, n))).collect();
        (all.iter().map(|x| x.0).sum::<u64>() / 24, all.iter().map(|x| x.1).sum::<u64>() / 24)
    };
    // The spread of Centre at each place, on 400 targets.
    let mut squares = [0; 256];
    for n in 0..400 {
        let b: [u8; 1024] = source("targets", 0, n);
        let word = |p: usize| u32::from_le_bytes(b[4 * p..4 * p + 4].try_into().unwrap()) % Q;
        let y = tables.centre(&std::array::from_fn(|p| word(p).into())).0;
        (0..256).for_each(|p| squares[p] += y[p] * y[p] / 400);
    }
    let mut quiet: Vec<usize> = (0..256).collect();
    quiet.sort_by_key(|&p| squares[p]);
    let longest = tables.short.iter().flatten().map(|x| x.abs()).max().unwrap();
    let with = |spreads: i64| {
        // The shift leaves room for the short vector and some spreads, and fills 95% of the bound on squares.
        let (mut t, mut room) = ([0; 256], (95 << 40) / 100 - (mean(file).1 / 64) as i64);
        for &p in &quiet {
            let x = (1 << 18) - 1 - longest - spreads * squares[p].isqrt();
            if x <= 0 || x * x > room {
                break;
            }
            (t[p], room) = (x, room - x * x);
        }
        // The longest move of row 0, in steps of 1,024, under which the mean of the hints stays at 3.75 for a trial.
        let (mut low, mut high) = (0, 256);
        while high - low > 1 {
            let mid = (low + high) / 2;
            if mean(&tables.shifted(&key, &t, &[mid << 10; 256])).0 <= (64 * 15) << 15 {
                low = mid;
            } else {
                high = mid;
            }
        }
        tables.shifted(&key, &t, &[low << 10; 256])
    };
    let small = |b: &Vec<u8>| (100..300).all(|n| rate(b, &source("maker", 0, n)).2 < 1 << 18);
    (5..12).map(with).find(small).expect("a file within the bound on size")
}

/// Glaze's file for the seed of 32 bytes of value 1, which fits the keys of the rows for tests.
pub const STORED: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");

/// Runs numbered jobs on the cores of the machine. The results do not read their number.
pub fn spread<T: Send>(jobs: u64, work: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let (next, cores) = (AtomicU64::new(0), std::thread::available_parallelism().map_or(1, |n| n.get()));
    let take = || Some(next.fetch_add(1, Relaxed)).filter(|&n| n < jobs);
    let all = || std::iter::from_fn(take).map(|n| (n, work(n))).collect::<Vec<_>>();
    let mut out: Vec<(u64, T)> = std::thread::scope(|s| {
        let start = |_| std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, all).unwrap();
        let threads: Vec<_> = (0..cores).map(start).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}
