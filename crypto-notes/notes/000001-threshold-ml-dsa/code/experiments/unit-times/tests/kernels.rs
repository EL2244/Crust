//! Each kernel against a library or a plain program.
use num_bigint::BigUint;
use shake::{ExtendableOutput, Shake256, Update, XofReader};
use unit_times::keccak::{self, RATE};
use unit_times::prime;
use unit_times::small::{self, GF32, GF256};

fn shake(input: &[u8], len: usize) -> Vec<u8> {
    let (mut h, mut out) = (Shake256::default(), vec![0; len]);
    h.update(input);
    h.finalize_xof().read(&mut out);
    out
}

fn words(input: &[u8], count: usize) -> Vec<u64> {
    shake(input, 8 * count).as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w)).collect()
}

/// The state of SHAKE256 on eight bytes, before its first permutation.
fn padded(input: u64) -> [u64; 25] {
    let mut state = [0; 25];
    (state[0], state[1], state[RATE - 1]) = (input, 0x1f, 0x80 << 56);
    state
}

#[test]
fn one_state_gives_shake256_and_turboshake256() {
    let mut out = [[0; RATE]; 3];
    keccak::one::<24>(&mut padded(7), &mut out);
    assert_eq!(out.as_flattened(), words(&7u64.to_le_bytes(), 3 * RATE));
    // RFC 9861, section 5: TurboSHAKE256 on the empty message with the byte 1F starts with 36 7A 32 9D AF EA 87 1C.
    let mut empty = [0; 25];
    (empty[0], empty[RATE - 1]) = (0x1f, 0x80 << 56);
    keccak::one::<12>(&mut empty, &mut out);
    assert_eq!(out[0][0].to_le_bytes(), [0x36, 0x7a, 0x32, 0x9d, 0xaf, 0xea, 0x87, 0x1c]);
}

#[test]
fn small_fields_have_no_zero_divisors_and_the_example_of_fips_197() {
    assert_eq!(small::times(GF256, 0x57, 0x83), 0xc1);
    assert!((1..32).all(|a| (1..32).filter(|&b| small::times(GF32, a, b) == 1).count() == 1));
    // Control: x^5 + x + 1 has the factor x^2 + x + 1.
    assert!((1..32).any(|b| small::times((5, 0x23), 7, b) == 0));
}

fn big(x: &[u64]) -> BigUint {
    x.iter().rev().fold(BigUint::ZERO, |s, w| (s << 64u32) + *w)
}

/// Values under m, with both ends.
fn under<const N: usize>(m: &[u64; N], name: &[u8]) -> Vec<[u64; N]> {
    let fit = |x: BigUint| core::array::from_fn(|i| x.to_u64_digits().get(i).copied().unwrap_or(0));
    let mut out: Vec<[u64; N]> = words(name, 200 * N).chunks(N).map(|x| fit(big(x) % big(m))).collect();
    (out[0], out[1], out[2]) = ([0; N], fit(big(m) - 1u32), fit(big(m) - 1u32));
    out
}

fn sum<const N: usize>(a: &[[u64; N]], b: &[[u64; N]]) -> BigUint {
    a.iter().zip(b).map(|(x, y)| big(x) * big(y)).sum()
}

#[test]
fn sums_of_products_agree_with_long_arithmetic() {
    let (a, b) = (under(&prime::P, b"a"), under(&prime::P, b"b"));
    assert_eq!(big(&prime::dot_p(&a, &b)), sum(&a, &b) % big(&prime::P));
    assert_ne!(big(&prime::dot_p(&a[..199], &b)), sum(&a, &b) % big(&prime::P));
    assert_eq!(prime::dot_words(&[i64::MIN, -3], &[i64::MIN, 5]), (1 << 126) - 15);
}

#[cfg(target_arch = "x86_64")]
mod wide {
    use super::*;
    use aes::cipher::{BlockCipherEncrypt, KeyInit};
    use unit_times::wide::*;

    #[test]
    fn lanes_give_the_streams_of_single_states() {
        let single = |l: usize, twelve: bool| {
            let mut out = [[0; RATE]; 2];
            (if twelve { keccak::one::<12> } else { keccak::one::<24> })(&mut padded(l as u64), &mut out);
            out
        };
        for twelve in [false, true] {
            let mut state = core::array::from_fn(|w| Lanes4(core::array::from_fn(|l| padded(l as u64)[w])));
            let mut out = [[Lanes4([0; 4]); RATE]; 2];
            if if twelve { four::<12> } else { four::<24> }(&mut state, &mut out) {
                assert!((0..4).all(|l| out.map(|b| b.map(|w| w.0[l])) == single(l, twelve)));
            }
            let mut state = core::array::from_fn(|w| Lanes8(core::array::from_fn(|l| padded(l as u64)[w])));
            let mut out = [[Lanes8([0; 8]); RATE]; 2];
            if if twelve { eight::<12> } else { eight::<24> }(&mut state, &mut out) {
                assert!((0..8).all(|l| out.map(|b| b.map(|w| w.0[l])) == single(l, twelve)));
            }
        }
    }

    #[test]
    fn streams_are_aes_in_counter_mode_and_reach_the_planes_of_their_weight() {
        let key: [u8; 32] = shake(b"key", 32).try_into().unwrap();
        let Some(schedule) = Schedule::new(&key) else { return };
        let mut blocks: Vec<aes::Block> = (0..64u128).map(|i| i.to_le_bytes().into()).collect();
        aes::Aes256::new(&key.into()).encrypt_blocks(&mut blocks);
        let stream: Vec<u8> = blocks.iter().flatten().copied().collect();
        for pour in [pour128, pour512] {
            for weight in [0, 1, 0b10110, 31] {
                let before = shake(b"room", PLANES * 1024);
                let mut room = before.clone();
                if pour(&schedule, weight, &mut room) {
                    for (i, x) in room.iter().enumerate() {
                        let (plane, s) = (i / 1024, stream[i % 1024]);
                        let added = before[i] ^ (s * ((weight >> plane) & 1));
                        assert_eq!(*x, if weight == 0 && plane == 0 { s } else { added });
                    }
                }
            }
        }
    }

    #[test]
    fn rows_are_added_times_their_factors() {
        for (field, mask) in [(GF32, 31), (GF256, 255)] {
            let row = |name: u8| -> Row { core::array::from_fn(|i| shake(&[name], ROW)[i] & mask) };
            let (rows, constants) = ([row(0), row(1), row(2)], [1, 0x53 & mask, mask]);
            let factors = constants.map(|c| small::Factor::new(field, c));
            let terms: Vec<_> = rows.iter().zip(&factors).collect();
            let want: Row = core::array::from_fn(|i| {
                (0..3).fold(rows[0][i], |s, k| s ^ small::times(field, constants[k], rows[k][i]))
            });
            for add in [add_by_matrices, add_by_tables] {
                let mut out = rows[0];
                assert!(!add(&mut out, &terms) || out == want);
            }
        }
    }
}
