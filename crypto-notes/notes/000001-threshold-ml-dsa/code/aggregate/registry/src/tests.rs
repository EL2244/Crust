use crate::code::{G0, G1, POINTS, Q0, Q1, coset, push_columns, push_powers};
use crate::{KEY_BYTES, commitment, hash};

const KNOWN: [u64; 7] = [
    0xde407814d6498603,
    0x3d4207caf66d045e,
    0xa3d313f7dec8b2e3,
    0xf4aafa1284d6f24b,
    0xac645a7df55941db,
    0xac60a93ba38573b6,
    0x11c2fe48b5de30a4,
];

fn power(a: u64, e: u64, q: u64) -> u64 {
    (0..64).rev().fold(1, |x, i| if e >> i & 1 == 1 { x * x % q * a % q } else { x * x % q })
}

fn columns_are_values<const Q: u64>(g: u32) {
    let rows: Vec<[u32; 256]> = (0..2 * 256u64)
        .map(|i| core::array::from_fn(|u| ((i * 7919 + 1) * (u as u64 * 104729 + 3) % Q) as u32))
        .collect();
    let mut out = Vec::new();
    push_columns::<Q>(&mut out, &coset::<Q>(g, 77), &rows, 2, 2);
    push_powers::<Q>(&mut out, &coset::<Q>(g, 77), 8);
    assert_eq!(out.len(), 8 + 14 + 30);
    for y in [0, 1, 4097, POINTS - 1] {
        let reversed = (y as u64).reverse_bits() >> 51;
        let z = power(g.into(), 77 + reversed * ((Q - 1) / 8192), Q);
        for c in 0..8 {
            let value = (0..64 * 256)
                .rev()
                .fold(0, |x, j| (x * z + u64::from(rows[j / 64 * 2 + c / 4][64 * (c % 4) + j % 64])) % Q);
            assert_eq!(u64::from(out[c][y]), value);
        }
        for (c, e) in [(8, 1), (14, 7), (15, 8), (21, 56), (22, 64), (36, 960), (37, 1024), (51, 15 * 1024)] {
            assert_eq!(u64::from(out[c][y]), power(z, e, Q));
        }
    }
}

#[test]
fn columns_are_values_of_polynomials() {
    columns_are_values::<Q0>(G0);
    columns_are_values::<Q1>(G1);
}

#[test]
fn the_hash_reads_each_argument() {
    let (words, salt) = ([1; 33], [2; 7]);
    let base = hash(&words, 3, 1, &salt);
    assert_ne!(base, hash(&words[..32], 3, 1, &salt));
    assert_ne!(base, hash(&words, 4, 1, &salt));
    assert_ne!(base, hash(&words, 3, 0, &salt));
    for i in 0..7 {
        let mut other = salt;
        other[i] += 1;
        assert_ne!(base, hash(&words, 3, 1, &other));
    }
}

#[test]
fn known_hash() {
    let words: Vec<u64> = (0..33).collect();
    assert_eq!(hash(&words, 3, 1, &[1, 2, 3, 4, 5, 32, 7]), KNOWN);
}

#[test]
fn other_sizes_are_refused() {
    let keys = vec![[0; KEY_BYTES]; 257];
    for (log_size, cap_log, count) in
        [(8, 4, 257), (8, 5, 1), (6, 4, 1), (10, 4, 1), (12, 4, 1), (64, 5, 1), (8, 8, 1)]
    {
        assert_eq!(commitment(log_size, cap_log, &[0; 7], &keys[..count]), Err(count));
    }
}

/// Tag, domain and count share one word, and stay apart within their bounds alone.
#[test]
fn tag_domain_and_count_meet_past_their_bounds() {
    let at = |words: usize, domain, tag| hash(&[0; 2][..words], domain, tag, &[0; 7]);
    assert_eq!(at(1, 10, 1 + (1 << 16)), at(1, 11, 1));
    assert_eq!(at(1, 10 + (1 << 24), 1), at(2, 10, 1));
    assert!(at(1, 10, (1 << 16) - 1) != at(1, 11, 0) && at(1, (1 << 24) - 1, 0) != at(2, 0, 0));
}

fn cleared(bytes: [u8; 56]) -> [u64; 7] {
    let mut salt: [u64; 7] =
        core::array::from_fn(|i| u64::from_le_bytes(core::array::from_fn(|b| bytes[8 * i + b])));
    salt[5] &= !31;
    salt
}

/// The known answer on three keys in the specification, section 12.
#[test]
fn three_keys() {
    let keys = [0, 1, 2].map(|seed| {
        let (mut key, mut secret) = ([0; KEY_BYTES], [0; 4032]);
        assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[seed; 32], &mut key, &mut secret));
        key
    });
    let salt = cleared(core::array::from_fn(|i| i as u8));
    let mut described = vec![8, 3, 8, 512, 25, 19, 4, 2, 1];
    described.extend(commitment(8, 4, &salt, &keys).unwrap());
    assert_eq!(hash(&described, 0x1d, 0, &salt)[0].swap_bytes(), 0x6a4160d19d490aff);
}

/// The top of a list of 257 keys, as the form in lanes of aggregate-verify and the provers give it.
#[test]
#[ignore = "takes three minutes"]
fn a_shard_of_1024_offsets() {
    let key = |x: u64| core::array::from_fn(|i| if i < 1944 { i as u8 } else { x.to_le_bytes()[i - 1944] });
    let (keys, salt): (Vec<_>, _) = ((0..257).map(key).collect(), cleared(core::array::from_fn(|i| i as u8)));
    let mut described = vec![10, 3, 10, 512, 34, 17, 5, 2, 1];
    described.extend(commitment(10, 5, &salt, &keys).unwrap());
    assert_eq!(hash(&described, 0x1d, 0, &salt)[0], 0xe262f6374a2f6470);
}

/// The second shard of the known answer on K(0), ..., K(4032) in the specification, section 12.
#[test]
#[ignore = "takes six minutes"]
fn one_key_in_a_large_shard() {
    use sha2::{Digest, Sha512};
    let key = |x: u64| -> [u8; KEY_BYTES] {
        core::array::from_fn(|i| if i < 1944 { i as u8 } else { x.to_le_bytes()[i - 1944] })
    };
    let mut frame = b"aggregate/salt".to_vec();
    frame.resize(128, 0);
    frame.extend((8 * 4033u32).to_le_bytes());
    frame.extend([0, 0, 0x7d, 0]);
    frame.extend((0..4033).flat_map(|x| mldsa::hash::tr(&key(x))));
    let salt = cleared(Sha512::digest(&frame)[..56].try_into().unwrap());
    assert_eq!(salt[0].swap_bytes(), 0xb56faef8768847b3);
    let mut described = vec![12, 3, 12, 512, 50, 19, 5, 2, 1];
    described.extend(commitment(12, 5, &salt, &[key(4032)]).unwrap());
    assert_eq!(hash(&described, 0x1d, 0, &salt)[0].swap_bytes(), 0x0eda8a82fee272e9);
}
