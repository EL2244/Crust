//! Tools for plays against Frazil, Serac and their other forms: linear algebra modulo q, the test of a recovered key
//! under the stock verifiers, and the stored outcomes of the plays.
#![forbid(unsafe_code)]

use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use std::path::Path;

/// The message that no party approves.
pub const NEVER: &[u8] = b"never approved";

/// The inverse modulo q, or 0.
pub fn inverse(x: u32) -> u32 {
    let (mut base, mut e, mut out) = (x, Q - 2, 1);
    while e > 0 {
        if e & 1 == 1 {
            out = ring::mul(out, base);
        }
        (base, e) = (ring::mul(base, base), e >> 1);
    }
    out
}

/// Solves the first independent rows of m x = b modulo q. None if they do not fix x.
pub fn solve(mut m: Vec<Vec<u32>>, mut b: Vec<u32>) -> Option<Vec<u32>> {
    let (n, rows, q) = (m.first()?.len(), m.len(), Q as u64);
    for col in 0..n {
        let p = (col..rows).find(|&r| m[r][col] != 0)?;
        m.swap(col, p);
        b.swap(col, p);
        let (by, last) = (inverse(m[col][col]), (col..n).rfind(|&c| m[col][c] != 0)? + 1);
        m[col][col..last].iter_mut().for_each(|x| *x = ring::mul(*x, by));
        b[col] = ring::mul(b[col], by);
        let (top, rest) = m.split_at_mut(col + 1);
        for (k, row) in rest.iter_mut().enumerate().filter(|x| x.1[col] != 0) {
            let g = q - row[col] as u64;
            (col..last).for_each(|c| row[c] = ring::reduce(row[c] as u64 + g * top[col][c] as u64));
            b[col + 1 + k] = ring::reduce(b[col + 1 + k] as u64 + g * b[col] as u64);
        }
    }
    let mut x = vec![0; n];
    for r in (0..n).rev() {
        x[r] = (r + 1..n).fold(b[r], |s, c| ring::sub(s, ring::mul(m[r][c], x[c])));
    }
    Some(x)
}

/// The s with first - second = (c - d) s, polynomial by polynomial. None if c - d is no unit.
pub fn quotient(first: &[u32], second: &[u32], c: &Poly, d: &Poly) -> Option<Vec<u32>> {
    let mut by = *c;
    ring::sub_assign(&mut by, d);
    ring::ntt(&mut by);
    if by.contains(&0) {
        return None;
    }
    let part = |(x, y): (&Poly, &Poly)| {
        let mut gap = *x;
        ring::sub_assign(&mut gap, y);
        ring::ntt(&mut gap);
        ring::multiply_out(&gap, &by.map(inverse))
    };
    Some(first.as_chunks().0.iter().zip(second.as_chunks().0).flat_map(part).collect())
}

/// Whether these 1,280 coefficients of s_1, beside the public key and all of t, sign [NEVER] for the stock verifiers.
pub fn forges(pk: &[u8], t: &[Poly; 6], s: &[u32]) -> bool {
    if s.len() != 1280 {
        return false;
    }
    let (rho, s1): ([u8; 32], _) = (pk[..32].try_into().unwrap(), s.as_chunks::<256>().0);
    let (mut image, mut s2) = ([[0; 256]; 6], *t);
    mldsa::sample::expand_a(MlDsa65, &rho).times(s1, &mut image);
    (0..6).for_each(|i| ring::sub_assign(&mut s2[i], &image[i]));
    if s1.iter().chain(&s2).flatten().any(|&x| ring::centre(x).abs() > 4) {
        return false;
    }
    let (key, tr) = ([1; 32], mldsa::hash::tr(pk));
    let mut parts =
        mldsa::encode::SecretParts { rho, key, tr, s1: [[0; 256]; 7], s2: [[0; 256]; 8], t0: [[0; 256]; 8] };
    parts.s1[..5].copy_from_slice(s1);
    parts.s2[..6].copy_from_slice(&s2);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&t[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    mldsa::sign(MlDsa65, &sk, b"", NEVER, &[0; 32], &mut sig)
        && harness::stock::verifies(pk, b"", NEVER, &sig)
}

/// Prints the outcome of a play, and compares it with plays/NAME.out. Under PLAY_WRITE it stores the outcome, and under
/// PLAY_REPORT, which tools/variants.py sets, it only prints.
pub fn outcome(name: &str, lines: &[String]) {
    lines.iter().for_each(|x| println!("play: {x}"));
    let (file, text) =
        (Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("plays/{name}.out")), lines.join("\n") + "\n");
    if std::env::var_os("PLAY_REPORT").is_some() {
        return;
    }
    if std::env::var_os("PLAY_WRITE").is_some() {
        std::fs::write(&file, &text).unwrap();
    }
    assert_eq!(text, std::fs::read_to_string(&file).unwrap_or_default(), "{name}");
}

/// The values of a play on each item, in order, from at most four threads.
pub fn each<A: Sync, B: Send>(items: &[A], play: impl Fn(&A) -> B + Sync) -> Vec<B> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        let take =
            || Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).filter(|&i| i < items.len());
        std::iter::from_fn(take).map(|i| (i, play(&items[i]))).collect::<Vec<_>>()
    };
    let mut all: Vec<_> = std::thread::scope(|s| {
        let start = |_| std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, work).unwrap();
        (0..4).map(start).collect::<Vec<_>>().into_iter().flat_map(|x| x.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}
