//! The block's matrices, and the sponge built on it, against tiny-keccak.
use ladder::{block::*, format::*, hash::*};
use prover::{block::RW, circuit::*, field::*, hash::prg};

fn random(seed: u64, n: usize) -> Vec<u64> {
    prg(&[seed; 4], 0, n)
}
fn traced(seed: u64, q: usize) -> Vec<u64> {
    let mut z = random(seed, WORDS);
    z[CONTROL] = control(q);
    trace(&mut z, &mut [0; RW], &mut [0; RW]);
    z
}

#[test]
fn four_blocks_are_the_permutation() {
    for seed in 0..20 {
        let mut a: [u64; 25] = random(seed, 25).try_into().unwrap();
        let mut z = random(seed + 100, WORDS);
        z[OUT..OUT + 25].copy_from_slice(&a);
        for q in 0..4 {
            z.copy_within(OUT..OUT + 25, IN);
            z[CONTROL] = control(q);
            trace(&mut z, &mut [0; RW], &mut [0; RW]);
            assert!(check(&z));
        }
        let ours = permute(&a);
        tiny_keccak::keccakf(&mut a);
        assert_eq!(z[OUT..OUT + 25], a);
        assert_eq!(ours, a);
    }
}

/// Every bit is constrained, except the free words and the 22 control bits that no round reads.
/// The adder's two inputs are left out, since their sum is not stored.
#[test]
fn every_bit_matters() {
    let mut z = traced(1, 2);
    for j in (0..ADDER).chain(ADDER + 2..WORDS) {
        for i in 0..64 {
            z[j] ^= 1 << i;
            assert_eq!(check(&z), j >= FREE || j == CONTROL && i >= 42, "word {j} bit {i}");
            z[j] ^= 1 << i;
        }
    }
}

/// Each bit of a state after the first occurs in C in its own row, and otherwise only in the next round's rows.
/// So the first state and the control word determine the others.
#[test]
fn inputs_determine_the_rest() {
    let m = mats();
    for i in 0..ROUNDS {
        for r in (0..25).flat_map(|l| (0..64).map(move |b| (l, b))) {
            let at = prover::block::ix(25 * i + r.0, r.1);
            let cols = |k: usize| &m.col[k][m.ptr[k][at] as usize..m.ptr[k][at + 1] as usize];
            let known = |y: &u16| (state(i)..state(i) + 25).contains(&(*y as usize & 255)) || *y as usize & 255 == CONTROL;
            assert!(cols(0).iter().chain(cols(1)).all(known));
            let new: Vec<u16> = cols(2).iter().filter(|y| !known(y)).copied().collect();
            assert_eq!(new, [prover::block::ix(state(i + 1) + r.0, r.1) as u16]);
        }
    }
}

#[test]
fn the_zero_block_satisfies_the_constraints() {
    assert!(check(&[0; WORDS]));
}

#[test]
fn the_adder_adds() {
    for (x, y, carry) in [(0, 0, 0), (!0, 0, 1), (!0, !0, 1), (1 << 63, 1 << 63, 0), (12345, 678, 1)] {
        let mut z = vec![0; WORDS];
        (z[ADDER], z[ADDER + 1], z[ADDER + 3]) = (x, y, carry << 1);
        trace(&mut z, &mut [0; RW], &mut [0; RW]);
        let s = x as u128 + y as u128 + carry as u128;
        assert!(check(&z) && x ^ y ^ z[ADDER + 2] == s as u64 && z[ADDER + 3] & 1 == (s >> 64) as u64);
    }
}

#[test]
fn fast_products_agree_with_the_matrices() {
    let r: Vec<F> = random(8, 3 * 643).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
    let (ej, eb, lo, ew, c) = (&r[..256], &r[256..320], &r[320..384], &r[384..640], [r[640], r[641], r[642]]);
    let (m, mut dense) = (mats(), vec![F::ZERO; 1 << 14]);
    let mut rows = vec![F::ZERO; 1 << 14];
    for k in 0..3 {
        for row in 0..1 << 14 {
            for &y in &m.col[k][m.ptr[k][row] as usize..m.ptr[k][row + 1] as usize] {
                dense[y as usize] += c[k] * lo[row >> 8] * ew[row & 255];
                rows[row] += c[k] * ej[y as usize & 255] * eb[y as usize >> 8];
            }
        }
    }
    assert!(left(c, lo, ew) == dense);
    let fast: Vec<F> = right(ej, eb, &c).iter().flat_map(|x| x.un()).collect();
    assert!((0..1 << 14).all(|i| rows[i] == *fast.get(64 * (i & 255) + (i >> 8)).unwrap_or(&F::ZERO)));
}

#[test]
fn the_sponge_is_shake256() {
    for n in [0, 4, 5, 8, 14, 16, 17, 33, 34, 128] {
        let x = random(n as u64, n);
        let mut c = Cx::native();
        let t = c.ck(tag("st", 0, n));
        let (m, o) = shake_in(&mut c, &t, x.iter().map(|v| In::New(*v)).collect());
        assert!(c.ok && c.n.hash == 4 * (n / 17 + 1));
        assert_eq!(m.iter().map(Kv::v).collect::<Vec<_>>(), x);
        assert_eq!(o.iter().map(Kv::v).collect::<Vec<_>>(), shake(tag("st", 0, n), &x, 17));
    }
}

/// The bytes that H_g hashes, written out.
#[test]
fn the_input_format() {
    use tiny_keccak::Hasher;
    let mut m = vec![7, 0, 0, 0, 0, 0, 0, 0];
    m.resize(128, 0);
    m.extend([0x74, b'l', b'e', b'a', b'f', 8, 0]);
    let (mut s, mut o) = (tiny_keccak::Shake::v256(), [0; 32]);
    s.update(&m);
    s.finalize(&mut o);
    assert_eq!(base::bytes(&h("leaf", &[7])), o);
}

/// L1: a table of Keccak blocks has no place for a compression.
#[test]
#[should_panic(expected = "not this table's block")]
fn no_round_of_the_oracle_in_the_table() {
    Cx::new(Mode::Setup, &keccak_shape(shape("PK"))).hw(0, &[]);
}
