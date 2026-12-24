//! Faults in a loaded share of glaze-lasting, at 5 of 5 and the form for use, under all rules of the crate.
//!
//! Party 0 is honest. The coordinator and the four other signers follow the steps until party 0 has sent its products,
//! and read what they hold. A load keeps the share at the 256 roots. One changed word of its part on sk moves the
//! samples of party 0 by a ring element e that is zero at all roots but one. Its own tests pass, and the top three bits
//! of its product share show -e (e + 2 <a, sk>), which are 256 known multiples of one residue. A lattice gives this
//! residue for each sample. The opening of party 0 in the early test reads the true rows, so it gives the size of the
//! fault. Then 33 samples, in one pool or in several on the same load, fix the 32 values of the engine key at this root.
//! The cheaters know neither place nor size, and this reader gets no more from one fault. Each fault below has a load
//! and a pool of two blocks and 35 groups to itself, and a second lattice gives the key from 15 roots. The part on sk
//! holds 8,192 of the 143,360 words. A partner that follows the steps refuses at the early test, so these pools do not
//! get ready. A change on disk moves the rows too, so the early test shows no gap for it.
#[allow(dead_code)]
#[path = "lasting_pool/desk.rs"]
mod desk;
#[path = "lasting_fault/lattice.rs"]
mod lattice;

use desk::{Run, Seat, World};
use glaze_lasting::matrix::Matrix;
use glaze_lasting::params::{CUT, DEGREE as N, Form, MASKS, OPENED, SAMPLE_BITS, product_bits};
use glaze_lasting::ring::{Vectors, backward, forward};
use glaze_lasting::zq::{self, Q, Zq};
use glaze_lasting::{code, store};
use lattice::{Lattice, real};
use moulin_core::field::P;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::Vector;
use std::sync::OnceLock;

const SET: [usize; 5] = [0, 1, 2, 3, 4];
const RANK: usize = 32;
/// Blocks and groups of a pool with 33 samples, and of one with four.
const LARGE: [usize; 2] = [2, 35];
const SMALL: [usize; 2] = [5, 2];
/// Multiples of a residue that the first lattice reads.
const WINDOW: usize = 96;

/// The powers of 1 / psi.
static POWERS: OnceLock<Vec<Zq>> = OnceLock::new();

/// The root of value i, to the power e.
fn root(i: usize, e: i64) -> Zq {
    let odd = 2 * (i as u8).reverse_bits() as i64 + 1;
    Zq::from_u64(5).pow(Q.sub(I192::ONE).shr(9)).pow(I192::from_i64((odd * e).rem_euclid(512)))
}

/// The vectors (z / psi^k modulo Q, k < WINDOW), over Q.
fn multiples() -> Lattice {
    let mut rows = vec![vec![I192::ZERO; WINDOW]; WINDOW];
    for k in 0..WINDOW {
        rows[k][(k + 1) % WINDOW] = Q;
    }
    rows[WINDOW - 1] = (0..WINDOW).map(|k| root(0, -(k as i64)).centred()).collect();
    Lattice::reduced(rows, |bits, c| 2f64.powi(if c == 0 { bits } else { 0 }) / real(Q), 24)
}

/// The value at root i of an element that is zero at the other roots, from its coefficients over Q within an eighth.
fn residue(lattice: &Lattice, seen: &[f64], i: usize, tries: usize) -> Option<Zq> {
    let (odd, mut turned) = (2 * (i as u8).reverse_bits() as usize + 1, [0.0; 2 * N]);
    for (c, &x) in seen.iter().enumerate() {
        (turned[c * odd % 512], turned[(c * odd + N) % 512]) = (x, -x);
    }
    let powers = POWERS.get_or_init(|| Vec::from_iter((0..512).map(|k| root(0, -k))));
    (0..tries).map(|t| 37 * t % N).find_map(|from| {
        let times = lattice.nearest(&turned[from..from + WINDOW]);
        let sum = |z, (row, &x): (&Vec<I192>, &f64)| z + Zq::from_big(row[0]) * Zq::from_i64(x as i64);
        let z = lattice.rows.iter().zip(&times).fold(Zq::ZERO, sum) * powers[(512 - from) % 512];
        let off = |k: usize| turned[k] - real((z * powers[k]).centred()) / real(Q);
        let spread = (0..N).map(|k| (off(k) - off(k).round()).powi(2)).sum::<f64>() / N as f64;
        (spread < 0.01).then(|| z * Zq::from_u64(N as u64))
    })
}

/// The solution of equations whose last entry is the right side, if the spare rows agree.
fn solve(mut rows: Vec<Vec<Zq>>) -> Option<Vec<Zq>> {
    let count = rows[0].len() - 1;
    for c in 0..count {
        let over = rows[c][c].inverse();
        let top = Vec::from_iter(rows[c].iter().map(|&x| x * over));
        for row in rows.iter_mut() {
            let by = row[c];
            row.iter_mut().zip(&top).for_each(|(x, &y)| *x -= by * y);
        }
        rows[c] = top;
    }
    rows[count..]
        .iter()
        .all(|r| r[count] == Zq::ZERO)
        .then(|| rows[..count].iter().map(|r| r[count]).collect())
}

/// What the cheaters hold after a session up to the products of party 0.
struct Seen {
    vectors: Vectors,
    /// By coefficient: the product share less all known terms, over Q.
    rest: Vec<f64>,
    /// G^T chi at the roots with X turned into 1/X, and the gap of the early test on party 0.
    weights: Vec<Zq>,
    gap: Zq,
    /// What party 1 does on its reply, with its marks.
    partner: String,
}

/// A session in which nobody lies. The parties in known give their stores and pair keys to the reader.
fn session(w: &World, seats: &mut [Seat], count: u64, [blocks, groups]: [usize; 2], known: &[usize]) -> Seen {
    let request = w.request(&seats[1], blocks, groups);
    let mut run = Run::start(seats, &request, |p| (count, (1 + (5 * count + p as u64) % 255) as u8));
    run.upto(seats, 5).expect("five rounds");
    let (sid, digest) = (run.hub.public().sid, seats[1].signer.seen().1);
    run.close();
    run.deliver(&mut seats[..1]).expect("party 0 sends its products");
    let partner =
        seats[1].round(&run.replies[5][1]).map_or_else(|why| format!("{why:?}"), |_| "products".into());
    let partner = format!("{partner}, {} marks", seats[1].loaded.marked().expect("a list").len());
    let (bits, at) = (product_bits(5), 256 + 48 * blocks + 64);
    let n = run.sent[6][0].len() * 8 / bits as usize;
    let pad = |label: &str, context: &[u8], count| {
        let mut sum = vec![Zq::ZERO; count];
        known.iter().for_each(|&j| w.pairs(j).add_zero_q(label, &[context], &mut sum));
        sum
    };
    let sample = |p: usize| {
        let sent = Vector::integers(n, SAMPLE_BITS).read_wide(&run.sent[1][p][at..at + n * 75 / 8]);
        Vec::from_iter(sent.iter().map(|&x| Zq::from_big(I192::from_i128(2 * x as i128 + 1).shl(CUT - 1))))
    };
    let mut ct = SET
        .map(sample)
        .iter()
        .fold(vec![Zq::ZERO; n], |sum, x| sum.iter().zip(x).map(|(&a, &b)| a + b).collect());
    let mut joint = vec![Zq::ZERO; Form::LATE.dealt()];
    for &j in known {
        let weight = zq::lagrange(&SET, j, 0);
        joint.iter_mut().zip(seats[j].loaded.store().share()).for_each(|(x, &mut y)| *x += weight * y);
    }
    (forward(&mut ct), forward(&mut joint));
    let vectors = Vectors::new(seats[1].loaded.name(), &sid, n / N, RANK);
    let (linear, square) = (vectors.inner(&joint[..RANK * N]), vectors.quadratic(&joint[RANK * N..]));
    let mut terms = Vec::from_iter((0..n).map(|i| (ct[i] + ct[i]) * linear[i] - square[i]));
    backward(&mut terms);
    let (zero, sent) =
        (pad("glaze-lasting/product", &digest, n), Vector { count: n, bits, modulus: 1 << bits });
    let top = |x: u64| (P as u128 * x as u128 % (1 << bits)) as f64 / 2f64.powi(bits as i32);
    let rest = sent.read_words(&run.sent[6][0]).into_iter().enumerate();
    let rest =
        rest.map(|(i, x)| top(x) - real((terms[i] - zero[i]).centred()) / real(Q)).map(|x| x - x.round());
    let seed = run.toss(2).stream(0, 0).bytes::<64>();
    let mut stream = mldsa::keccak::Xof::labelled(b"glaze-lasting/early").with(&seed).finish();
    let chi = Vec::from_iter((0..MASKS).map(|_| Zq::draw(&mut stream)));
    let back = Matrix::read(&run.toss(1), n).back(&chi);
    let z = Vector::integers(MASKS, 73).read_wide(&run.sent[3][0]);
    let z = Vec::from_iter(z.iter().map(|&x| Zq::from_i128(x as i128 - (1 << 72))));
    let bare =
        Vec::from_iter(sample(0).iter().zip(pad("glaze-lasting/sample", &sid, n)).map(|(&x, y)| x + y));
    let opened = code::total(&zq::unpack(&run.sent[5][0][..zq::bytes(OPENED)], OPENED).expect("an opening"));
    let toward = pad("glaze-lasting/toward", &sid, 5 * (1 + 10 * groups))[1 + 10 * groups];
    let gap = opened + toward - zq::dot(&chi, &z) + zq::dot(&back, &bare);
    let mut weights =
        Vec::from_iter((0..n).map(|i| if i % N == 0 { back[i] } else { -back[i + N - 2 * (i % N)] }));
    forward(&mut weights);
    Seen { vectors, rest: rest.collect(), weights, gap, partner }
}

/// The place of the fault and the values of the engine key at its root, from pools on one load, or the step that fails.
fn read(lattice: &Lattice, pools: &[Seen]) -> Result<(usize, Vec<Zq>), &'static str> {
    let first = &pools[0];
    let fits = |i, tries| residue(lattice, &first.rest[..N], i, tries).is_some_and(|v| v != Zq::ZERO);
    let found = |tries| (0..N).find(|&i| fits(i, tries));
    let i = found(3).or_else(|| found(24)).ok_or("no root fits")?;
    (first.gap != Zq::ZERO).then_some(()).ok_or("a root fits, and the early test shows no gap")?;
    let samples = pools.iter().flat_map(|x| x.rest.chunks(N));
    let values = samples.map(|x| residue(lattice, x, i, 64)).collect::<Option<Vec<_>>>();
    let (values, half) = (values.ok_or("a residue is missing")?, Zq::from_u64(2).inverse());
    assert!(values.len() > RANK, "a spare sample");
    let entry = |u: usize| {
        let unit = Vec::from_iter((0..RANK * N).map(|x| Zq::from_u64((x / N == u) as u64)));
        let at_root = |x: &Seen| Vec::from_iter(x.vectors.inner(&unit).iter().skip(i).step_by(N).copied());
        Vec::from_iter(pools.iter().flat_map(at_root))
    };
    let a = Vec::from_iter((0..RANK).map(entry));
    let key = |u: usize| {
        let weight =
            (0..first.rest.len() / N).fold(Zq::ZERO, |sum, j| sum + a[u][j] * first.weights[N * j + i]);
        let size = first.gap * Zq::from_u64(N as u64) * weight.inverse();
        let right = |j: usize| -(values[j] * (size * a[u][j]).inverse() + size * a[u][j]) * half;
        let rows = (0..values.len()).map(|j| (0..RANK).map(|w| a[w][j]).chain([right(j)]).collect());
        solve(rows.collect()).map(|x| (N * u + i, x))
    };
    (0..RANK).find_map(key).ok_or("no entry fits")
}

/// The short elements with these values at these roots.
fn key_from(known: &[(usize, Vec<Zq>)]) -> Vec<i64> {
    let k = known.len();
    let row = |(at, values): &(usize, Vec<Zq>)| {
        (0..N).map(|c| root(at % N, c as i64)).chain(values.clone()).collect()
    };
    let mut m: Vec<Vec<Zq>> = known.iter().map(row).collect();
    for c in 0..k {
        let over = m[c][c].inverse();
        let top = Vec::from_iter(m[c].iter().map(|&x| x * over));
        for row in m.iter_mut() {
            let by = row[c];
            row.iter_mut().zip(&top).for_each(|(x, &y)| *x -= by * y);
        }
        m[c] = top;
    }
    let mut rows = vec![vec![I192::ZERO; N]; N];
    for i in 0..N {
        (0..k).filter(|_| i >= k).for_each(|c| rows[i][c] = (-m[c][i]).centred());
        rows[i][i] = if i < k { Q } else { I192::ONE };
    }
    let lattice = Lattice::reduced(rows, |bits, c| 2f64.powi(if c < k { -bits } else { 0 }), 8);
    let point = |u: usize| (0..N).map(|c| if c < k { m[c][N + u].centred() } else { I192::ZERO }).collect();
    (0..RANK).flat_map(|u| lattice.rest(point(u))).map(|x| x.low_i64()).collect()
}

fn agree<T: PartialEq>(a: &[T], b: &[T]) -> String {
    format!("{} of {}", a.iter().zip(b).filter(|(x, y)| x == y).count(), b.len())
}

/// The word and the bit of fault number x.
fn fault(x: u64, from: usize, to: usize) -> (usize, usize) {
    let b = harness::seed::Seeds::Fixed("attacks-glaze/fault").get::<4>("fault", 0, x).map(usize::from);
    (from + (b[0] | b[1] << 8 | b[2] << 16) % (to - from), b[3] % 132)
}

fn flip(word: &mut Zq, bit: usize) {
    let mut x = word.value();
    x.0[bit / 64] ^= 1 << (bit % 64);
    *word = Zq::from_big(x);
}

#[test]
fn faults_at_the_roots_give_the_engine_key() {
    let (mut w, lattice, keyed) = (World::new(Form::LATE), multiples(), Form::LATE.keyed());
    let (mut seats, mut count) = (w.seats(), 0);
    let mut truth = Vec::from_iter(w.engine_key.iter().map(|&x| Zq::from_i64(x)));
    forward(&mut truth);
    let mut play = |w: &World, change: Option<(usize, usize)>, shapes: &[[usize; 2]], known: &[usize]| {
        seats[0] = w.seat(0);
        change.into_iter().for_each(|(at, bit)| flip(&mut seats[0].loaded.hat()[at], bit));
        let mut next = |&shape| {
            count += 1;
            session(w, &mut seats, count, shape, known)
        };
        let pools = Vec::from_iter(shapes.iter().map(&mut next));
        (read(&lattice, &pools), pools[0].partner.clone())
    };
    let holds = |at: usize, got: &(usize, Vec<Zq>)| {
        got.0 == at && (0..RANK).all(|u| got.1[u] == truth[N * u + at % N])
    };
    let (mut roots, mut faults, mut right, mut refused): (Vec<(usize, Vec<Zq>)>, _, _, _) =
        (Vec::new(), 0, 0, 0);
    for size in [1, 10, 13, 15] {
        while roots.len() < size {
            let change = fault(faults, 0, keyed);
            let (got, partner) = play(&w, Some(change), &[LARGE], &SET[1..]);
            let got = got.expect("the fault shows");
            (right, refused) =
                (right + holds(change.0, &got) as u64, refused + (partner == "Early, 0 marks") as u64);
            faults += 1;
            if roots.iter().all(|x| x.0 % N != got.0 % N) {
                roots.push(got);
            }
        }
        let whole = |x: &[i64]| x.chunks(N).map(<[i64]>::to_vec).collect::<Vec<_>>();
        let key = agree(&whole(&key_from(&roots)), &whole(&w.engine_key));
        let text = format!("its place and the 32 values of the key at its root in {right} of {faults}");
        println!(
            "play: one flipped bit on sk at each load: {text}; party 1 refuses with no mark in {refused}"
        );
        println!("play: nearest planes on {size} of 256 roots: {key} elements of the key");
    }
    let (got, _) = play(&w, Some(fault(0, 0, keyed)), &[SMALL; 9], &SET[1..]);
    let got = got.is_ok_and(|x| holds(fault(0, 0, keyed).0, &x));
    println!("play: nine pools of four samples on one load: place and values {got}");
    let mut control = |text: &str, w: &World, change, known: &[usize]| {
        let (got, partner) = play(w, change, &[LARGE], known);
        println!("play: {text}: {}; party 1: {partner}", got.err().unwrap_or("values"));
    };
    control("control, no fault", &w, None, &SET[1..]);
    control("control, party 1 is honest too", &w, Some(fault(0, 0, keyed)), &SET[2..]);
    control("control, a fault in the part on tr", &w, Some(fault(0, keyed, Form::LATE.dealt())), &SET[1..]);
    // The share follows a head of 198 bytes. Party 1 marks party 0 in this run, so it comes last.
    w.disks[0][0][198] ^= 1;
    let member = w.member(0);
    store::lab::retag(&member, &mut w.disks[0][0]);
    control("no way found, a changed coefficient on disk under a true tag", &w, None, &SET[1..]);
}
