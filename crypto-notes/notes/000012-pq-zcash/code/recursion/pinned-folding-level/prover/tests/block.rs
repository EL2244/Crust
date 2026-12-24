//! The blocks against the baseline's matrices, BLAKE3 itself, and the lemma on the layered block.
use pinned::block::*;
use pinned::dag::*;
use prover::block::{J_CUR, J_K, J_LF, J_M, J_OUT, J_T, J_X, J_Y};
use prover::field::*;
use prover::hash::*;

fn random_elements(seed: u64, n: usize) -> Vec<F> {
    prg(&[seed; 4], 0, 3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()
}

#[test]
fn full_block_is_the_baseline() {
    let (word, bit) = (random_elements(1, 256), random_elements(2, 64));
    let theirs = prover::block::apply(|y| word[y & 255] * bit[y >> 8], |a, b| *a + *b);
    assert!(right(Kind::Full, &[(&bit, &word)]) == theirs);
    // D1 adds 256 rows and changes no other
    let ours = right(Kind::FullWholeOutput, &[(&bit, &word)]);
    let changed: Vec<usize> = (0..ROWS).filter(|r| (0..3).any(|k| ours[k][*r] != theirs[k][*r])).collect();
    assert!(changed.len() == 256 && changed.iter().all(|r| (187..191).contains(&(r & 255))));
}
#[test]
fn left_is_the_transpose_of_right() {
    for kind in [Kind::Full, Kind::FullWholeOutput, Kind::Layered] {
        let (word, high, u, c) = (random_elements(1, 256), random_elements(2, 256), random_elements(3, ROWS), random_elements(4, 3));
        let m = right(kind, &[(&high, &word)]);
        let a = (0..3).fold(F::ZERO, |s, k| s + c[k] * prover::verify::dot(&u, &m[k]));
        let b =
            left(kind, [c[0], c[1], c[2]], 0, &u).iter().fold(F::ZERO, |s, e| s + e.1 * high[e.0 as usize >> 8] * word[e.0 as usize & 255]);
        assert!(a == b);
    }
}
#[test]
fn upper_output_is_extended_output() {
    let w = prg(&[5; 4], 0, 12);
    let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut reader = blake3::Hasher::new_keyed(bytes[..32].try_into().unwrap()).update(&bytes[32..]).finalize_xof();
    let mut out = [0; 64];
    reader.set_position(64 * 77);
    reader.fill(&mut out);
    let ours = upper_output(77, w[..4].try_into().unwrap(), w[4..].try_into().unwrap());
    assert!(ours.iter().flat_map(|x| x.to_le_bytes()).eq(out[32..].iter().copied()));
}

/// Part (i) and the counts of part (iii).
#[test]
fn depths_and_counts() {
    let d = matrices(Kind::Layered);
    let depth = d.forward(0, |c| c >> 14, usize::max);
    let rows = |k: usize, m: usize| (0..4096).map(move |g| d.rows[k][(m - 1) << 12 | g]);
    for m in 1..=4 {
        assert!(rows(0, m).chain(rows(1, m)).all(|n| depth[n as usize] < m));
        assert!(
            m == 4 || rows(0, m).zip(rows(1, m)).filter(|x| *x != (0, 0)).count() <= 2688 && rows(2, m).chain(rows(3, m)).all(|n| n == 0)
        );
    }
    let inputs = |part: usize| d.nodes.iter().filter(move |n| n.0 == INPUT && n.1 as usize >> 14 == part);
    assert!((1..4).all(|p| inputs(p).count() == 2688));
    assert_eq!(inputs(0).filter(|n| n.1 as usize & 255 < ADVICE_WORDS).count(), 2768);
    let in_words = |k: usize, a: usize, b: usize| (0..4096).filter(|g| (a..b).contains(&(g & 63)) && d.rows[k][3 << 12 | g] != 0).count();
    assert_eq!((in_words(2, 0, WIRE_WORDS), in_words(3, 0, 7)), (2352, 416));
}

/// The wires that the matrices define on the committed bits z, and whether all constraints hold.
fn evaluate(z: &[u64]) -> ([[u64; 64]; 3], bool) {
    let (d, mut wires) = (matrices(Kind::Layered), [[0u64; 64]; 3]);
    for m in 1..=4 {
        let bit = |c: usize| (if c >> 14 == 0 { z[c & 255] } else { wires[(c >> 14) - 1][c & 255] } >> (c >> 8 & 63) & 1) as u8;
        let v = d.forward(0, bit, |a, b| a ^ b);
        let at = |k: usize, g: usize| v[d.rows[k][(m - 1) << 12 | g] as usize];
        if m == 4 {
            return (wires, (0..4096).all(|g| at(0, g) & at(1, g) == at(2, g) && at(3, g) == 0));
        }
        (0..4096).for_each(|g| wires[m - 1][g & 63] |= ((at(0, g) & at(1, g)) as u64) << (g >> 6));
    }
    unreachable!()
}
fn traced(seed: u64, control: u64) -> (Vec<u64>, [[u64; 64]; 4], [[u64; 64]; 4]) {
    let (mut z, r) = (vec![0; 128], prg(&[seed; 4], 0, 16));
    (0..12).for_each(|i| z[moved(J_M + i)] = r[i]);
    (z[moved(J_T)], z[moved(J_LF)], z[moved(J_X)], z[moved(J_Y)]) = (r[12] >> 6, LF | control << 56, r[13], r[14]);
    let part = |a: usize, n: usize| z[moved(a)..moved(a) + n].to_vec();
    let upper = upper_output(z[moved(J_T)], &part(J_K, 4).try_into().unwrap(), &part(J_M, 8).try_into().unwrap());
    z[moved(J_CUR)..moved(J_OUT)].copy_from_slice(&upper);
    let (mut a, mut b) = ([[0; 64]; 4], [[0; 64]; 4]);
    trace_layered(&mut z, a.each_mut().map(|x| &mut x[..]), b.each_mut().map(|x| &mut x[..]));
    (z, a, b)
}
/// Part (ii): the run satisfies the block, every wire is the prover's, and the outputs are BLAKE3's.
#[test]
fn every_derived_bit() {
    for seed in 0..20 {
        let (z, a, b) = traced(seed, 0x81);
        let (wires, ok) = evaluate(&z);
        assert!(ok && (0..3).all(|m| (0..64).all(|j| wires[m][j] == a[m][j] & b[m][j])));
        let out = h(z[moved(J_T)], z[moved(J_K)..][..4].try_into().unwrap(), z[moved(J_M)..][..8].try_into().unwrap());
        assert!(z[moved(J_OUT)..][..4] == out);
    }
}
/// Part (ii), the other way: a change to any advice bit, output bit or bit of the upper output breaks a constraint.
#[test]
fn every_flip_is_refused() {
    let z = traced(7, 0x81).0;
    for at in (0..2768).chain(64 * moved(J_CUR)..64 * moved(J_X)) {
        let mut y = z.clone();
        y[at / 64] ^= 1 << (at % 64);
        assert!(!evaluate(&y).1, "bit {at}");
    }
    // with control bit 63 clear, cur is free
    let mut y = traced(7, 0x01).0;
    y[moved(J_CUR)] ^= 1;
    assert!(evaluate(&y).1);
}
