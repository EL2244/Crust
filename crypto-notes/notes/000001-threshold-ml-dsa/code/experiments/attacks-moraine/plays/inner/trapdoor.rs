//! The judge's trapdoor. It programs the matrices before any list is registered, and reads the marked signature from
//! digest words. The module form is that of the crate aggregate-digest, and the ring form follows
//! two-layer-variants.md, section 1.
use aggregate_digest::{BOUND, Digest, Digits, KeyMatrix, LAMBDA, Trapdoor, matrix_of, stream, unpack};
use prove::lattice::set::shake256;
use std::sync::OnceLock;

const P: i64 = aggregate_digest::P as i64;
const D: usize = 4096;
/// The marked address of a key, and the marked slot of the table for unregistered keys.
static MARKED: OnceLock<[u64; 2]> = OnceLock::new();

fn module() -> Trapdoor {
    Trapdoor::from_coins(&shake256::<2048>(&[b"trapdoor"]))
}
fn matrix(at: u64) -> KeyMatrix {
    let mut g = matrix_of(&stream(&at.to_le_bytes())).unwrap();
    let marked = MARKED.get().unwrap().contains(&at);
    module().encrypt(&mut g, &shake256::<1536>(&[b"errors", &at.to_le_bytes()]), marked);
    g
}
/// A ring element whose coefficients are differences of eta coins.
fn small(eta: u32, seed: &[u8]) -> Vec<i64> {
    let (coins, ones) =
        (shake256::<{ 2 * D }>(&[b"small", seed]), |x: u8| i64::from((x % (1 << eta)).count_ones()));
    coins.chunks(2).map(|x| ones(x[0]) - ones(x[1])).collect()
}
/// a b modulo X^4096 + 1 and P.
fn times(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut o = vec![0i128; 2 * D];
    for (t, x) in b.iter().enumerate().filter(|x| *x.1 != 0) {
        o[t..].iter_mut().zip(a).for_each(|(o, a)| *o += i128::from(*x) * i128::from(*a))
    }
    (0..D).map(|i| (o[i] - o[D + i]).rem_euclid(P.into()) as i64).collect()
}
fn program(at: u64, values: &mut [u64]) {
    if values.len() != 2 * D {
        return values.copy_from_slice(matrix(at).entries().as_flattened());
    }
    let (a, b) = values.split_at_mut(D);
    let mut image = times(&a.iter().map(|x| *x as i64).collect::<Vec<_>>(), &small(1, b"v"));
    image[0] += if MARKED.get().unwrap().contains(&at) { LAMBDA as i64 } else { 0 };
    let sums = image.iter().zip(small(6, &at.to_le_bytes())).map(|(x, e)| (x + e).rem_euclid(P) as u64);
    b.iter_mut().zip(sums).for_each(|(b, x)| *b = x)
}
pub fn address(pk: &[u8]) -> u64 {
    u64::from_le_bytes(aggregate_digest::address(pk))
}
pub fn plant(pk: &[u8], slot: u64) {
    MARKED.get_or_init(|| [address(pk), slot]);
    let _ = aggregate_verify::prover::PROGRAM.set(program);
}

/// Decode on the module digest, under the matrices of these addresses.
pub fn of_module(addresses: &[u64], marked: usize, words: &[u64]) -> Digits {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let matrices: Vec<_> = addresses.iter().map(|at| matrix(*at)).collect();
    module().extract(&matrices, marked, &Digest::from_bytes(&bytes).unwrap()).unwrap()
}
/// Read and Decode on the ring digest, under the signers' pairs.
pub fn of_ring(pairs: &[u64], words: &[u64]) -> Digits {
    let half = |t: usize| if t < 11 { i64::from(BOUND[t] - BOUND[t] / 2) } else { 0 };
    let middle: Vec<i64> = (0..D).map(|i| half(i % 16)).collect();
    let (first, second) = words.split_at(16 * 128);
    let centred = |side: usize, words: &[u64], blocks: core::ops::Range<usize>, remainder: i64| {
        let sum = |i: usize| pairs.chunks(2 * D).map(|p| p[side * D + i] as i64).sum::<i64>() % P;
        let centre = times(&(0..D).map(sum).collect::<Vec<_>>(), &middle);
        let mut c: Vec<i64> = centre.iter().map(|x| remainder / 2 - x).collect();
        for (i, w) in words.iter().enumerate() {
            let (part, block, y) = (i / (16 * blocks.len()), blocks.start + i / 16 % blocks.len(), i % 16);
            for bit in (0..64).filter(|b| w >> b & 1 == 1) {
                let plane = 4 * block + bit % 4;
                let weight = if plane % 20 == 19 { 523_895 } else { 1 << (plane % 20) };
                let at = 16 * (16 * y + bit / 4) + part;
                c[at] = (c[at] + weight * if plane < 40 { 64 } else { 64 * 1_048_183 }) % P
            }
        }
        c
    };
    let mask = times(&centred(0, first, 7..15, 25_590), &small(1, b"v"));
    let (lower, step) = (centred(1, second, 20..25, 67_084_670), LAMBDA as i64);
    let digit = |t: usize, i: usize| (lower[i] - mask[i] + step * half(t) + step / 2).rem_euclid(P) / step;
    core::array::from_fn(|t| core::array::from_fn(|u| digit(t, 16 * u + t) as u16))
}
/// Whether the digits give a signature that the stock verifiers accept.
pub fn verdict(pk: &[u8], ctx: &[u8], formatted: &[u8], digits: &Digits) -> &'static str {
    let valid = |sig: [u8; 3309]| harness::stock::verifies(pk, ctx, &formatted[2 + ctx.len()..], &sig);
    match unpack(pk, formatted, digits).is_some_and(valid) {
        true => "the trapdoor reads a valid signature",
        false => "the trapdoor reads no valid signature",
    }
}
