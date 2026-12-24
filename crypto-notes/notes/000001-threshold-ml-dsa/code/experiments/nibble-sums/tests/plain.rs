//! The kernels against plain sums.
use aes::Aes256Enc;
use aes::cipher::{BlockCipherEncrypt, KeyInit};
use nibble_sums::{GROUP, Key, Q, Sums, add_bits};

fn stream(key: &Key, bytes: usize) -> Vec<u8> {
    let block = |i: usize| {
        let mut b = (i as u128).to_le_bytes().into();
        Aes256Enc::new(key.into()).encrypt_block(&mut b);
        <[u8; 16]>::from(b)
    };
    (0..bytes / 16).flat_map(block).collect()
}

fn numbers(key: u8, count: usize) -> Vec<u32> {
    stream(&[key; 32], 16 * count)
        .as_chunks::<16>()
        .0
        .iter()
        .map(|b| u128::from_le_bytes(*b) as u32)
        .collect()
}

/// The count of sums that differ from the plain ones, where the plain sums may take one other weight of each kind.
fn wrong(seeds: usize, values: usize, slots: usize, largest: bool, change: u32) -> [usize; 2] {
    let keys: Vec<Key> = (0..seeds).map(|i| [i as u8; 32]).collect();
    let mut weights = if largest { vec![u32::MAX; seeds * slots] } else { numbers(250, seeds * slots) };
    let mut over_q: Vec<u32> =
        numbers(251, seeds).iter().map(|x| if largest { Q - 1 } else { x % Q }).collect();
    let mut sums = Sums::new(values, slots, true);
    for at in (0..seeds).step_by(GROUP) {
        sums.add(&keys[at..seeds.min(at + GROUP)], &weights[at * slots..], &over_q[at..]);
    }
    (weights[slots - 1], over_q[seeds - 1]) = (weights[slots - 1] ^ change, over_q[seeds - 1] ^ change);
    let streams: Vec<_> = keys.iter().map(|k| stream(k, values / 2)).collect();
    let plain = |n: usize, w: &dyn Fn(usize) -> u32| -> u64 {
        (0..seeds).map(|g| ((streams[g][n / 2] >> (4 * (n % 2))) & 15) as u64 * w(g) as u64).sum()
    };
    let mut out = [0; 2];
    for n in 0..values {
        for at in 0..8 * slots {
            let want = plain(n, &|g| (weights[g * slots + at / 8] >> (4 * (at % 8))) & 15) % 16;
            out[0] += (sums.ring(at / 8, at % 8, n) as u64 != want) as usize;
        }
        out[1] += (sums.residue(n) as u64 != plain(n, &|g| over_q[g]) % Q as u64) as usize;
    }
    out
}

#[test]
fn values_meet_plain_sums() {
    for (seeds, values, slots) in [(1, 128, 1), (37, 2304, 1), (64, 640, 9)] {
        assert_eq!(wrong(seeds, values, slots, false, 0), [0, 0]);
        assert_eq!(wrong(seeds, values, slots, true, 0), [0, 0]);
        assert!(wrong(seeds, values, slots, false, 1).iter().all(|&x| x > values / 2));
    }
}

#[test]
fn bits_meet_plain_sums() {
    let (mut sum, mut want) = (vec![0u64; 330], vec![0u8; 2640]);
    for i in 0..5 {
        add_bits(&mut sum, &[i; 32]);
        want.iter_mut().zip(stream(&[i; 32], 2640)).for_each(|(w, x)| *w ^= x);
    }
    assert_eq!(sum.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>(), want);
}
