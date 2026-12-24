//! Times one party's product of the lock's matrices with its shares, for matrices over the ring as specified and for
//! unstructured ones (security/generator-lock.md, section 1). The rest of an attempt is the same in both forms.
//!
//! Usage: cargo run --release -p graupel --example lock_matrices [-- RUNS]. Each line gives the median of RUNS runs
//! (default 7) on one thread. An unstructured row holds one value below 769 for each value of a lock key, and meets
//! the six residues of a share. Each row has a stream of cSHAKE256 of its own, read in three ways: by the crate's
//! reader, which takes two bytes for a try; by the same tries from whole blocks; and by four tries in five bytes.
//! The counts of coordinates are those of calc/security/generator-lock-budget.out. Shares are random residues.
use graupel::gate::{P, POWERS};
use graupel::hash;
use graupel::lock::{self, Context, Layout};
use graupel_fhe::lock::LOCK_KEYS;
use graupel_fhe::opening::{COLUMN, Fractions, LIMBS, LOCK_KEY_LEN, PRIMES, ROW, Ring, Words, reduce};
use mldsa::{Stream, Xof};
use std::hint::black_box;
use std::time::Instant;
use zeroize::Zeroizing;

const CONTEXT: Context = Context { batch: [1; 64], attempt: 2, c_tilde: [3; 48], v: 123_456_789 };

fn stream(k: usize, row: usize) -> Stream {
    let place = [(k as u16).to_le_bytes(), (row as u16).to_le_bytes()].concat();
    Xof::labelled(b"example/lock-row").with(&CONTEXT.batch).with(&CONTEXT.c_tilde).with(&place).finish()
}

fn by_calls(k: usize, row: usize, out: &mut [u32]) {
    let values = hash::below(stream(k, row), out.len(), P);
    for (x, value) in out.iter_mut().zip(values.iter()) {
        *x = *value as u32;
    }
}

/// Keeps the tries below 769. The matrices are public, so the time may show them.
fn keep(out: &mut [u32], mut at: usize, tries: impl Iterator<Item = u32>) -> usize {
    for x in tries {
        if at < out.len() {
            out[at] = x;
            at += usize::from(x < P as u32);
        }
    }
    at
}

fn by_blocks(k: usize, row: usize, out: &mut [u32]) {
    let (mut stream, mut block, mut at) = (stream(k, row), [0u8; 136], 0);
    while at < out.len() {
        stream.squeeze(&mut block);
        at = keep(out, at, block.as_chunks::<2>().0.iter().map(|&b| u32::from(u16::from_le_bytes(b)) & 1023));
    }
}

fn by_tens(k: usize, row: usize, out: &mut [u32]) {
    let (mut stream, mut block, mut at) = (stream(k, row), [0u8; 40], 0);
    while at < out.len() {
        stream.squeeze(&mut block);
        for b in block.as_chunks::<5>().0 {
            let word = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], 0, 0, 0]);
            at = keep(out, at, (0..4).map(|i| (word >> (10 * i)) as u32 & 1023));
        }
    }
}

/// The first n values of each share times the factor of its key, by key and limb, with 384 times their sum.
fn scaled(shares: &[Words], n: usize) -> (Vec<u32>, [u64; LIMBS]) {
    let (mut out, mut shift) = (Vec::with_capacity(LOCK_KEYS * LIMBS * n), [0; LIMBS]);
    for (k, share) in shares.iter().enumerate() {
        for (i, p) in PRIMES.iter().enumerate() {
            let values = &share[i * LOCK_KEY_LEN..i * LOCK_KEY_LEN + n];
            let wide = Vec::from_iter(values.iter().map(|&y| (u64::from(y) * POWERS[k % 4]) as i64));
            let at = out.len();
            out.resize(at + n, 0);
            reduce(&mut out[at..], &wide, *p);
            shift[i] += P / 2 * out[at..].iter().map(|&y| u64::from(y)).sum::<u64>();
        }
    }
    (out, shift)
}

/// The product with unstructured matrices, whose rows hold values plus 384. All sums stay below 2^51.
fn product(
    ring: &Ring,
    shares: &[Words],
    count: usize,
    n: usize,
    mut row: impl FnMut(usize, usize, &mut [u32]),
) -> Fractions {
    let ((y, shift), mut b, mut sums) = (scaled(shares, n), vec![0; n], vec![0i64; LIMBS * count]);
    for r in 0..count {
        for k in 0..LOCK_KEYS {
            row(k, r, &mut b);
            for i in 0..LIMBS {
                let values = &y[(k * LIMBS + i) * n..(k * LIMBS + i + 1) * n];
                let terms = b.iter().zip(values).map(|(&a, &x)| u64::from(a).wrapping_mul(u64::from(x)));
                sums[i * count + r] += terms.fold(0, u64::wrapping_add) as i64;
            }
        }
    }
    let mut out = Zeroizing::new(vec![0; LIMBS * count]);
    for (i, p) in PRIMES.iter().enumerate() {
        sums[i * count..(i + 1) * count].iter_mut().for_each(|s| *s -= shift[i] as i64);
        reduce(&mut out[i * count..(i + 1) * count], &sums[i * count..(i + 1) * count], *p);
    }
    ring.residue_fractions(&out)
}

fn over_ring(ring: &Ring, shares: &[Words], count: usize) -> Fractions {
    let multipliers = ring.multipliers(&lock::matrices(&CONTEXT, count.div_ceil(ROW)), &lock::scales());
    let mut out = ring.multiply_columns(&multipliers, shares);
    out.truncate(count);
    out
}

/// The product gives the crate's result on the ring's matrices written out, and another one if an entry moves.
fn check(ring: &Ring, shares: &[Words]) {
    let (count, lines) = (2 * ROW, lock::matrices(&CONTEXT, 2));
    let written = |moved: bool| {
        product(ring, shares, count, LOCK_KEY_LEN, |k, r, out| {
            for (j, x) in out.iter_mut().enumerate() {
                let (polynomial, i, place) = (&lines[r / ROW][4 * k + j / COLUMN], j % COLUMN, r % ROW);
                let entry = if place >= i { polynomial[place - i] } else { -polynomial[ROW + place - i] };
                *x = (entry + (P / 2) as i64) as u32;
            }
            out[7] ^= u32::from(moved && (k, r) == (4, 300));
        })
    };
    assert!(*written(false) == *over_ring(ring, shares, count));
    assert!(*written(true) != *over_ring(ring, shares, count));
    let mut rows = [[0; LOCK_KEY_LEN]; 3];
    by_calls(1, 5, &mut rows[0]);
    by_blocks(1, 5, &mut rows[1]);
    by_tens(1, 5, &mut rows[2]);
    assert!(rows[0] == rows[1] && rows[0] != rows[2] && rows[2].iter().all(|&x| u64::from(x) < P));
    assert!((280..360).contains(&rows[2].iter().filter(|&&x| x > 511).count()));
}

fn median(runs: usize, mut call: impl FnMut() -> Fractions) -> f64 {
    let mut times = Vec::from_iter((0..runs).map(|_| {
        let start = Instant::now();
        black_box(call());
        start.elapsed().as_secs_f64() * 1e3
    }));
    times.sort_by(f64::total_cmp);
    times[runs / 2]
}

fn main() {
    let runs = std::env::args().nth(1).map_or(7, |x| x.parse().expect("a count of runs"));
    let ring = Ring::new();
    let shares = Vec::from_iter((0..LOCK_KEYS).map(|k| {
        let limb = |i: usize| hash::below(stream(9 + k, i), LOCK_KEY_LEN, PRIMES[i]).to_vec();
        Zeroizing::new(Vec::from_iter((0..LIMBS).flat_map(limb).map(|x| x as u32)))
    }));
    check(&ring, &shares);
    println!(
        "form, signers, coordinates, millions of values | ms over the ring | ms unstructured: the crate's reader, whole blocks, four tries in five bytes; the products alone"
    );
    let cells = [
        ("keys of 960 values", 17, Layout::of(17).count, LOCK_KEY_LEN),
        ("the generator's problem", 17, 128 * 17, 767),
        ("keys of 960 values", 128, Layout::of(128).count, LOCK_KEY_LEN),
        ("the generator's problem", 128, 256 * 128, 767),
    ];
    for (form, signers, count, n) in cells {
        let over = median(runs, || over_ring(&ring, &shares, count));
        let [a, b, c] =
            [by_calls, by_blocks, by_tens].map(|f| median(runs, || product(&ring, &shares, count, n, f)));
        let alone = median(runs, || product(&ring, &shares, count, n, |_, r, out| out[r % n] = black_box(5)));
        let values = (count * n * LOCK_KEYS) as f64 / 1e6;
        println!("{form}, {signers}, {count}, {values:.1} | {over:.1} | {a:.0}, {b:.0}, {c:.0}; {alone:.0}");
    }
}
