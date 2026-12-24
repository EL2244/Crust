//! A maker of the file of a centred row (specs/glaze-centred.md, sections 4 and 6): a reduced basis of the lattice of
//! all (16 A_00 v mod q, 14 v), in the form that glaze::centred reads. The file is public and any bytes made from
//! public values are safe, so this code is not normative, must hold no secret and uses floating point.
#![forbid(unsafe_code)]

mod reduce;

use glaze::centred::File;
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::params::Q;
use reduce::{Factor, Int, Real, add, add_int, each};

const N: usize = 256;
const DIM: usize = 2 * N;
const PLANES: usize = 192;
const LAMBDA: i64 = 14;
/// (T1) The potential that a basis must stay under.
const POTENTIAL: f64 = 2_206_000.0;
/// The entries of Mu.
const MU: usize = PLANES * (2 * DIM - PLANES - 1) / 2;
/// Rows that the search for v0 combines, and its tries on each of 16 streams.
const LOW: usize = 160;
const TRIES: usize = 200_000;

/// A part of the work.
pub type Job<'a> = Box<dyn FnOnce() + Send + 'a>;

/// What runs the parts of the work, in any order or at once.
pub trait Workers: Sync {
    /// The number of parts to cut the work into. 0 counts as 1.
    fn count(&self) -> usize;
    /// Runs each job to its end.
    fn run(&self, jobs: Vec<Job<'_>>);
}

/// One worker, which runs the jobs in turn.
pub struct Alone;

impl Workers for Alone {
    fn count(&self) -> usize {
        1
    }

    fn run(&self, jobs: Vec<Job<'_>>) {
        jobs.into_iter().for_each(|job| job());
    }
}

/// The rows (q e_j, 0) and (16 X^j A_00 mod q, 14 e_j).
fn start(public: &Public) -> Int {
    let mut a = public.a.rows[0][0];
    mldsa::ring::intt(&mut a);
    let mut rows = Vec::with_capacity(DIM);
    for j in 0..N {
        let mut row = vec![0; DIM];
        row[j] = Q;
        rows.push(row);
    }
    for e in 0..N {
        let mut row = vec![0; DIM];
        for i in 0..N {
            let turned = if i >= e { a[i - e] as i64 } else { -(a[i + N - e] as i64) };
            row[i] = (16 * turned).rem_euclid(Q);
        }
        row[N + e] = LAMBDA;
        rows.push(row);
    }
    rows
}

/// The rows in an order that the seed gives, each half on its own, so that the lattice and the lengths of Gram and
/// Schmidt stay.
fn reordered(mut rows: Int, seed: &[u8; 32]) -> Int {
    let mut places = [0u8; DIM];
    Draw::new("glaze/maker-order", &[seed]).fill(&mut places);
    for i in 0..DIM {
        rows.swap(i, i / N * N + places[i] as usize);
    }
    rows
}

/// The chance that a standard normal value exceeds x, within 10^-7 (Abramowitz and Stegun, 26.2.17).
fn tail(x: f64) -> f64 {
    let t = 1.0 / (1.0 + 0.231_641_9 * x.abs());
    let sum = t
        * (0.319_381_53
            + t * (-0.356_563_782 + t * (1.781_477_937 + t * (-1.821_255_978 + t * 1.330_274_429))));
    let p = (-x * x / 2.0).exp() / (2.0 * core::f64::consts::PI).sqrt() * sum;
    if x >= 0.0 { p } else { 1.0 - p }
}

/// The hints that a vector costs at a noise of 70,000, with a fifth of a hint for each 20,000^2 of mean square in v,
/// its second half over 14.
fn cost(v: &[i64]) -> f64 {
    let edge = ((Q - 1) / 32) as f64;
    let at = |u: i64| tail((edge - u as f64 / 16.0) / 7e4) + tail((edge + u as f64 / 16.0) / 7e4);
    let square: f64 = v[N..].iter().map(|&y| (y as f64 / LAMBDA as f64).powi(2)).sum();
    v[..N].iter().map(|&u| at(u)).sum::<f64>() + square / N as f64 / 4e8 * 0.2
}

/// The sorted sizes of a vector's entries, which a sign or a power of X leaves as they are.
fn sizes(v: &[i64]) -> Vec<i64> {
    let mut out: Vec<i64> = v[N..].iter().map(|y| y.abs()).collect();
    out.sort();
    out
}

/// v0: nearest plane from 0 on the first rows after four steps among rows 110 to 159. Among the shortest 1 in 64 of
/// the tries it keeps the one of least cost that was not offered before. It is empty if there is none.
fn short_vector(l: &Real, b: &Int, tried: &[Vec<i64>], coins: &mut Draw, workers: &dyn Workers) -> Vec<i64> {
    let stream = |_| (Draw::new("glaze/maker-stream", &[&coins.key()]), f64::MAX, vec![]);
    let mut found: Vec<(Draw, f64, Vec<i64>)> = (0..16).map(stream).collect();
    each(&mut found, workers, |(d, best, keep)| {
        let mut seen = Vec::new();
        for _ in 0..TRIES {
            let (mut x, mut r, mut length) = ([0i64; LOW], [0.0; LOW], 0.0);
            for _ in 0..4 {
                let step = d.below(100) as usize;
                x[110 + step / 2] += 1 - 2 * (step % 2) as i64;
            }
            for j in (0..LOW).rev() {
                x[j] -= (r[j] / l[j][j]).round() as i64;
                add(&mut r[..=j], x[j] as f64, &l[j]);
                length += r[j] * r[j];
            }
            // The first 2,048 tries fix the cut.
            if seen.len() < 2048 {
                seen.push(length);
                if seen.len() == 2048 {
                    seen.sort_by(f64::total_cmp);
                }
                continue;
            }
            if length > seen[32] {
                continue;
            }
            let mut v = vec![0; DIM];
            x.iter().zip(b).filter(|c| *c.0 != 0).for_each(|(&c, row)| add_int(&mut v, c, row));
            if v[N..].iter().any(|&y| y != 0) && cost(&v) < *best && !tried.contains(&sizes(&v)) {
                (*best, *keep) = (cost(&v), v);
            }
        }
    });
    found.into_iter().min_by(|a, b| a.1.total_cmp(&b.1)).expect("16 streams").2
}

/// Whether the basis has 512 rows of 512 entries, and Mu its count of entries, each of 16 bits (T2).
fn fits(mu: &[i64], b: &Int) -> bool {
    let mut fits = mu.len() == MU && b.len() == DIM;
    for i in 0..mu.len() {
        fits &= -(1 << 15) <= mu[i] && mu[i] < 1 << 15;
    }
    for j in 0..b.len() {
        fits &= b[j].len() == DIM;
    }
    fits
}

/// Appends the second half of a vector over 14, in 3 bytes a value.
fn put_half(out: &mut Vec<u8>, v: &[i64]) {
    for p in 0..N {
        out.extend_from_slice(&((v[N + p] / LAMBDA) as u64).to_le_bytes()[..3]);
    }
}

/// The bytes of the file before v0, if the parts fit and the basis has its dual.
fn head(mu: &[i64], b: &Int) -> Option<Vec<u8>> {
    if !fits(mu, b) {
        return None;
    }
    let d = reduce::dual(b, LAMBDA)?;
    let mut out = Vec::with_capacity(glaze::centred::FILE_BYTES);
    for j in 0..DIM {
        for p in 0..N / 2 {
            out.push(d[2 * p][DIM + j] & 15 | d[2 * p + 1][DIM + j] << 4);
        }
    }
    for i in 0..MU {
        out.extend_from_slice(&(mu[i] as u16).to_le_bytes());
    }
    for j in 0..DIM {
        put_half(&mut out, &b[j]);
    }
    Some(out)
}

/// The whole file.
fn encode(head: &[u8], v0: &[i64]) -> Vec<u8> {
    let mut out = head.to_vec();
    put_half(&mut out, v0);
    out
}

/// (T3) Whether the coefficients g stay under 2^11 on 400 fixed targets. A wrap that ends under this bound is left
/// to (T4).
fn small(bytes: &[u8]) -> bool {
    let Some(file) = File::read(bytes) else {
        return false;
    };
    let (mut d, mut small, mut tries) = (Draw::new("glaze/maker-test", &[]), true, 0);
    while small && tries < 400 {
        small = stays(&file, &mut d);
        tries += 1;
    }
    small
}

/// The test on one target.
fn stays(file: &File, d: &mut Draw) -> bool {
    let mut w = [0u32; N];
    for p in 0..N {
        w[p] = d.below(Q as u64) as u32;
    }
    let (mut g, mut small) = (file.start(&w), true);
    file.planes(&mut g);
    for j in 0..DIM {
        small &= -(1 << 11) < g[j] && g[j] < 1 << 11;
    }
    small
}

/// The steps in floating point.
trait Work {
    /// One stage of sweeps, and the factor of the basis after it.
    fn stage(&self, b: &mut Int, beta: usize, slow: u32) -> Factor;
    /// (T1).
    fn low(&self, l: &Factor) -> bool;
    /// The entries of Mu, in the order of the file.
    fn mu(&self, l: &Factor) -> Vec<i64>;
    /// A v0 that was not offered before, which it notes.
    fn short(&self, l: &Factor, b: &Int, tried: &mut Int, coins: &mut Draw) -> Vec<i64>;
}

struct Hands<'a>(&'a dyn Workers);

impl Work for Hands<'_> {
    fn stage(&self, b: &mut Int, beta: usize, slow: u32) -> Factor {
        reduce::reduce(b, beta, slow as f64, self.0);
        Factor(reduce::factor(b, self.0))
    }

    fn low(&self, l: &Factor) -> bool {
        reduce::potential(&l.0) < POTENTIAL
    }

    fn mu(&self, l: &Factor) -> Vec<i64> {
        let entry = |j: usize, i: usize| (512.0 * l.0[i][j] / l.0[j][j]).round() as i64;
        (0..PLANES).flat_map(|j| (j + 1..DIM).map(move |i| entry(j, i))).collect()
    }

    fn short(&self, l: &Factor, b: &Int, tried: &mut Int, coins: &mut Draw) -> Vec<i64> {
        let v0 = short_vector(&l.0, b, tried, coins, self.0);
        if !v0.is_empty() {
            tried.push(sizes(&v0));
        }
        v0
    }
}

/// (T1) to (T3).
fn serves<W: Work>(work: &W, factor: &Factor, rows: &Int) -> bool {
    match head(&work.mu(factor), rows) {
        Some(head) => small(&encode(&head, &[0; DIM])) && work.low(factor),
        None => false,
    }
}

/// X v0 on the second half, which the file reads. A vector of another length stays.
fn turned(v0: &[i64]) -> Vec<i64> {
    let mut out = v0.to_vec();
    if v0.len() == DIM {
        out[N] = v0[DIM - 1].wrapping_neg();
        for i in N + 1..DIM {
            out[i] = v0[i - 1];
        }
    }
    out
}

/// The caller's test of a file.
trait Test {
    fn passes(&mut self, file: &[u8]) -> bool;
}

struct Caller<F>(F);

impl<F: FnMut(&[u8]) -> bool> Test for Caller<F> {
    fn passes(&mut self, file: &[u8]) -> bool {
        (self.0)(file)
    }
}

/// The file on v0, if v0 has its length and the test accepts the file.
fn tested<T: Test>(head: &[u8], v0: &[i64], test: &mut T) -> Option<Vec<u8>> {
    if v0.len() != DIM {
        return None;
    }
    let file = encode(head, v0);
    if test.passes(&file) { Some(file) } else { None }
}

/// A reduced basis for one seed of A.
pub struct Basis {
    rows: Int,
    factor: Factor,
    tried: Int,
}

impl Basis {
    /// Reduces the lattice of this key's matrix until (T1) to (T3) hold; None if four more stages do not reach them.
    /// It takes no coins, so a second call of one build on one machine and key ends alike, and `begin` starts anew.
    pub fn make(public: &Public, workers: &dyn Workers) -> Option<Basis> {
        Basis::reduced(public, &Hands(workers))
    }

    fn reduced<W: Work>(public: &Public, work: &W) -> Option<Basis> {
        let mut basis = Basis::staged(start(public), work);
        let (mut found, mut more) = (basis.fit(work), 0);
        while !found && more < 4 {
            found = basis.further(work);
            more += 1;
        }
        if found { Some(basis) } else { None }
    }

    /// The four stages of Make, from the first rows in an order that the seed gives, so that another seed leads to
    /// another basis. The basis comes back whether or not (T1) to (T3) hold: `serves` tells, and `more` goes on.
    pub fn begin(public: &Public, seed: &[u8; 32], workers: &dyn Workers) -> Basis {
        Basis::begun(public, seed, &Hands(workers))
    }

    fn begun<W: Work>(public: &Public, seed: &[u8; 32], work: &W) -> Basis {
        Basis::staged(reordered(start(public), seed), work)
    }

    fn staged<W: Work>(mut rows: Int, work: &W) -> Basis {
        work.stage(&mut rows, 2, 2000);
        work.stage(&mut rows, 10, 300);
        work.stage(&mut rows, 20, 300);
        let factor = work.stage(&mut rows, 20, 100);
        Basis { rows, factor, tried: Vec::new() }
    }

    /// Whether (T1) to (T3) hold.
    pub fn serves(&self) -> bool {
        self.fit(&Hands(&Alone))
    }

    fn fit<W: Work>(&self, work: &W) -> bool {
        serves(work, &self.factor, &self.rows)
    }

    /// One more stage, after a miss of (T1) to (T4). It says whether (T1) to (T3) hold now.
    pub fn more(&mut self, workers: &dyn Workers) -> bool {
        self.further(&Hands(workers))
    }

    fn further<W: Work>(&mut self, work: &W) -> bool {
        self.factor = work.stage(&mut self.rows, 20, 100);
        self.fit(work)
    }

    /// The vectors that `file` offers no more, each as the sorted sizes of its second half.
    pub fn offered(&self) -> &[Vec<i64>] {
        &self.tried
    }

    /// Takes what `offered` gave on another basis for the same key, so that this one offers other vectors.
    pub fn remember(&mut self, offered: &[Vec<i64>]) {
        self.tried.extend_from_slice(offered);
    }

    /// A file that the caller's test (T4) accepts. At a miss it turns v0 into X v0, which draws new trials, and after
    /// two turns it takes a new v0. None after four vectors, or if (T2) fails; it does not test (T1) and (T3). The basis
    /// keeps the vectors that it offered, so a further call on it offers others. A new basis on the same rows first
    /// offers much the same vectors, up to sign, under any seed, unless `remember` gives it the old ones.
    pub fn file(
        &mut self,
        seed: &[u8; 32],
        workers: &dyn Workers,
        passes: impl FnMut(&[u8]) -> bool,
    ) -> Option<Vec<u8>> {
        self.offer(seed, &Hands(workers), &mut Caller(passes))
    }

    fn offer<W: Work, T: Test>(&mut self, seed: &[u8; 32], work: &W, test: &mut T) -> Option<Vec<u8>> {
        let head = head(&work.mu(&self.factor), &self.rows)?;
        let (mut coins, mut v0) = (Draw::new("glaze/maker", &[seed]), Vec::new());
        let (mut file, mut offers) = (None, 0);
        while file.is_none() && offers < 12 {
            v0 = self.next(offers, &v0, &mut coins, work);
            file = tested(&head, &v0, test);
            offers += 1;
        }
        file
    }

    /// A new vector for each third offer, and a turn for the others.
    fn next<W: Work>(&mut self, offer: usize, v0: &[i64], coins: &mut Draw, work: &W) -> Vec<i64> {
        match offer % 3 {
            0 => work.short(&self.factor, &self.rows, &mut self.tried, coins),
            _ => turned(v0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn public() -> Public {
        Public::from_parts(glaze::params::Format::MlDsa65, [7; 32], &[[0; 256]; 6], &[[0; 256]; 6])
    }

    #[test]
    fn the_dual_inverts_the_basis_or_there_is_none() {
        let b = start(&public());
        let d = reduce::dual(&b, LAMBDA).expect("q is odd");
        let entry = |j: usize, c: usize| (if c < N { b[j][c] } else { b[j][c] / LAMBDA }) as u8;
        for (i, c) in (0..DIM).step_by(37).flat_map(|i| (0..DIM).map(move |c| (i, c))) {
            let sum = (0..DIM).fold(0u8, |s, j| s.wrapping_add(d[i][DIM + j].wrapping_mul(entry(j, c))));
            assert_eq!((sum, d[i][c]), ((i == c) as u8, (i == c) as u8));
        }
        // A swap of rows is undone, and an even row at any place leaves no dual.
        for at in [0, 200, DIM - 1] {
            let (mut swapped, mut even) = (b.clone(), b.clone());
            swapped.swap(at, 300);
            assert!(reduce::dual(&swapped, LAMBDA).is_some());
            even[at].iter_mut().for_each(|x| *x *= 2);
            assert!(reduce::dual(&even, LAMBDA).is_none());
        }
    }

    #[test]
    fn a_file_needs_parts_that_fit_at_each_place() {
        let (b, mu) = (start(&public()), vec![-(1 << 15); MU]);
        let file = encode(&head(&mu, &b).expect("a head"), &b[300]);
        assert_eq!(file.len(), glaze::centred::FILE_BYTES);
        assert_eq!(File::read(&file).expect("a file").v0()[300 - N], 1);
        assert!(head(&mu[1..], &b).is_none() && head(&mu, &b[1..].to_vec()).is_none());
        for (at, wide) in [0, 5, MU - 1].into_iter().flat_map(|at| [(at, 1 << 15), (at, -(1 << 15) - 1)]) {
            let (mut mu, mut b) = (mu.clone(), b.clone());
            mu[at] = wide;
            assert!(head(&mu, &b).is_none());
            b[at % DIM].pop();
            assert!(head(&[0; MU], &b).is_none());
        }
        let mut first = vec![0; MU];
        first[..DIM - 1].fill(-(1 << 15));
        assert!(
            !small(&encode(&head(&first, &b).unwrap(), &[0; DIM])),
            "large entries at the first plane alone"
        );
        // With no planes g stays in [-8, 8), and large entries of Mu leave the bound.
        assert!(
            small(&encode(&head(&[0; MU], &b).unwrap(), &[0; DIM])) && !small(&file) && !small(&file[1..])
        );
    }

    /// Steps that keep the rows and count the stages. (T1) holds from this many stages on.
    struct Counted(core::cell::Cell<usize>, usize);

    impl Work for Counted {
        fn stage(&self, _: &mut Int, _: usize, _: u32) -> Factor {
            self.0.set(self.0.get() + 1);
            Factor(vec![vec![self.0.get() as f64]])
        }

        fn low(&self, l: &Factor) -> bool {
            l.0[0][0] >= self.1 as f64
        }

        fn mu(&self, _: &Factor) -> Vec<i64> {
            vec![0; MU]
        }

        fn short(&self, _: &Factor, _: &Int, _: &mut Int, _: &mut Draw) -> Vec<i64> {
            Vec::new()
        }
    }

    #[test]
    fn a_seed_gives_the_first_rows_another_order() {
        let (first, work) = (start(&public()), Counted(0.into(), 0));
        let rows = |seed| Basis::begun(&public(), &[seed; 32], &work).rows;
        let (one, two) = (rows(1), rows(2));
        assert!(one == rows(1) && Basis::reduced(&public(), &work).expect("a basis").rows == first);
        for half in [0..N, N..DIM] {
            let sorted = |b: &Int| b[half.clone()].iter().cloned().collect::<std::collections::BTreeSet<_>>();
            assert!(sorted(&one) == sorted(&first) && sorted(&two) == sorted(&first));
            let moved = |a: &Int, b: &Int| half.clone().filter(|&j| a[j] != b[j]).count();
            assert!(moved(&one, &first) > 240 && moved(&one, &two) > 240);
        }
    }

    #[test]
    fn a_basis_that_misses_goes_on() {
        // make gives up after eight stages.
        assert!(Basis::reduced(&public(), &Counted(0.into(), 8)).is_some());
        assert!(Basis::reduced(&public(), &Counted(0.into(), 9)).is_none());
        let work = Counted(0.into(), 12);
        let mut basis = Basis::begun(&public(), &[1; 32], &work);
        basis.remember(&[vec![1]]);
        basis.remember(&[vec![2]]);
        assert!(work.0.get() == 4 && !basis.fit(&work));
        assert_eq!((0..20).take_while(|_| !basis.further(&work)).count(), 7);
        assert!(work.0.get() == 12 && basis.fit(&work) && basis.offered() == [[1], [2]]);
    }

    /// Runs each job on a thread of its own, and names this count of parts.
    struct Threads(usize);

    impl Workers for Threads {
        fn count(&self) -> usize {
            self.0
        }

        fn run(&self, jobs: Vec<Job<'_>>) {
            std::thread::scope(|s| jobs.into_iter().for_each(|job| drop(s.spawn(job))));
        }
    }

    /// The first rows miss (T1). The search runs on their second half, with odd factors that tell the rows apart.
    #[test]
    fn a_new_basis_with_the_old_offers_gives_another_vector() {
        let mut rows = start(&public());
        let basis = |rows: &Int| Basis {
            factor: Factor(reduce::factor(rows, &Threads(0))),
            rows: rows.clone(),
            tried: Vec::new(),
        };
        let first = basis(&rows);
        assert!(!Hands(&Alone).low(&first.factor) && !first.serves());
        rows.rotate_left(N);
        (0..N).for_each(|j| rows[j][N + j] *= 2 * j as i64 + 1);
        let file = |b: &mut Basis| b.file(&[1; 32], &Threads(8), |_| true).expect("a file");
        let (mut old, mut again, mut new) = (basis(&rows), basis(&rows), basis(&rows));
        let made = file(&mut old);
        new.remember(old.offered());
        assert!(file(&mut again) == made && file(&mut new) != made);
        assert!(new.offered().len() == 2 && new.offered()[0] != new.offered()[1]);
    }

    /// After one stage of real sweeps (T1) alone misses, and further stages reach it.
    #[test]
    fn a_miss_after_real_sweeps_goes_on() {
        let (mut rows, work) = (start(&public()), Hands(&Threads(8)));
        let factor = work.stage(&mut rows, 2, 2000);
        let mut basis = Basis { rows, factor, tried: Vec::new() };
        let head = head(&work.mu(&basis.factor), &basis.rows).expect("(T2) holds");
        assert!(small(&encode(&head, &[0; DIM])) && !basis.serves());
        assert!((0..8).any(|_| basis.more(work.0)) && basis.serves());
    }

    #[test]
    fn a_turn_multiplies_by_x() {
        let v = turned(&(0..DIM as i64).collect::<Vec<_>>());
        assert_eq!((v[N - 1], v[N], v[N + 1], v[DIM - 1]), (255, -511, 256, 510));
    }

    #[test]
    fn the_tail_meets_known_values() {
        for (x, p) in [(0.0, 0.5), (1.0, 0.158_655_25), (-2.0, 0.977_249_87), (3.0, 0.001_349_90)] {
            assert!((tail(x) - p).abs() < 1e-6, "{x}");
        }
    }
}
