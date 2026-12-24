//! The permutations against FIPS 202, and each path against one state at a time.
extern crate std;
use super::*;
use crate::field::tests::Draws;
use crate::shake::RHO;
use alloc::vec::Vec;

/// Runs f at each path from the widest that the processor has down to the portable one.
pub(crate) fn at_each_path(mut f: impl FnMut(u8)) {
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _one = ONE.lock().unwrap_or_else(|e| e.into_inner());
    #[cfg(feature = "vector")]
    let top = detect();
    #[cfg(not(feature = "vector"))]
    let top = path();
    for level in (1..=top).rev() {
        set(level);
        f(level)
    }
    set(top)
}
/// Lowers the path, and the level of the other kernels with it.
fn set(_level: u8) {
    #[cfg(feature = "vector")]
    LEVEL.store(_level, Relaxed);
    #[cfg(all(target_arch = "x86_64", feature = "vector"))]
    crate::cpu::LEVEL.store(crate::cpu::detect().min(_level), Relaxed);
}
/// The last n rounds by the steps of section 3.2, with the constants from the shift register of Algorithm 5.
fn by_steps(a: &mut [u64; 25], n: usize) {
    let (mut register, mut bits) = (1u8, Vec::new());
    for _ in 0..7 * 24 {
        bits.push(u64::from(register & 1));
        register = register << 1 ^ (0x71 * (register >> 7))
    }
    for round in 24 - n..24 {
        let c: [u64; 5] = core::array::from_fn(|x| (0..5).fold(0, |s, y| s ^ a[x + 5 * y]));
        let mut b = [0; 25];
        for l in 0..25 {
            let (x, y) = (l % 5, l / 5);
            let t = a[l] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            b[y + 5 * ((2 * x + 3 * y) % 5)] = t.rotate_left(RHO[l])
        }
        for l in 0..25 {
            a[l] = b[l] ^ !b[l / 5 * 5 + (l + 1) % 5] & b[l / 5 * 5 + (l + 2) % 5]
        }
        a[0] ^= (0..7).fold(0, |s, j| s | bits[7 * round + j] << ((1 << j) - 1))
    }
}
fn state(s: &Wide, k: usize) -> [u64; 25] {
    s.map(|w| w[k])
}

#[test]
fn each_path_is_keccak_p() {
    let mut r = Draws(1);
    at_each_path(|level| {
        for n in [1, 12, 24] {
            let start: Wide = core::array::from_fn(|_| r.words());
            let blocks: [[u64; 16]; 8] = core::array::from_fn(|_| r.words());
            let text: [[u8; 136]; 8] = core::array::from_fn(|_| core::array::from_fn(|_| r.next() as u8));
            let [mut wide, mut four, mut over4, mut over8, mut added] = [start; 5];
            permute_wide(&mut wide, 0xff, n);
            permute_four(&mut four, 0x0f, n);
            overwrite_four(&mut over4, core::array::from_fn(|k| &blocks[k]), 0x0f, n);
            overwrite_eight(&mut over8, blocks.each_ref(), 0xff, n);
            add_eight(&mut added, text.each_ref());
            for k in 0..8 {
                let [mut want, mut plain, mut one, mut over, mut sum] = [state(&start, k); 5];
                by_steps(&mut want, n);
                permute(&mut plain, n);
                permute_one(&mut one, n);
                assert_eq!([plain, one, state(&wide, k)], [want; 3], "path {level}");
                over[..16].copy_from_slice(&blocks[k]);
                over[16] = 0;
                by_steps(&mut over, n);
                assert_eq!(state(&over8, k), over, "path {level}");
                assert!(k >= 4 || (state(&four, k), state(&over4, k)) == (want, over), "path {level}");
                (0..17).for_each(|i| sum[i] ^= u64::from_le_bytes(text[k].as_chunks().0[i]));
                assert_eq!(state(&added, k), sum, "path {level}");
            }
        }
    })
}

#[test]
fn shake_agrees_with_a_public_crate() {
    let mut r = Draws(2);
    let all: Vec<u8> = (0..420).map(|_| r.next() as u8).collect();
    let bytes = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    at_each_path(|level| {
        let mut out = alloc::vec![0; 4 * all.len()];
        crate::shake::shake256_many(all.len(), 4, |n| [&all[..n * 5 / 11], &all[n * 5 / 11..n]], &mut out);
        for n in 0..all.len() {
            let mut one = [0; 4];
            crate::shake::shake256_of(&all[..n], &mut one);
            let want = harness::vectors::digest(&all[..n]);
            assert!(bytes(&out[4 * n..][..4]) == want && bytes(&one) == want, "path {level}, {n} bytes");
        }
    })
}

#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[test]
fn a_missing_feature_lowers_the_path() {
    use crate::cpu;
    assert_eq!((decide(!0, !0, !0), cpu::decide(7, !0, !0, !0, !0)), (3, 3));
    for bit in [0, 9, 19, 20, 27, 28] {
        assert_eq!((decide(!(1 << bit), !0, !0), cpu::decide(7, !(1 << bit), !0, !0, !0)), (1, 1));
    }
    for bit in [12, 29] {
        assert_eq!((decide(!(1 << bit), !0, !0), cpu::decide(7, !(1 << bit), !0, !0, !0)), (2, 2));
    }
    assert_eq!([decide(!0, !(1 << 16), !0), decide(!0, !0, 6), decide(!0, !(1 << 5), !0)], [2, 2, 1]);
    assert_eq!([16, 30, 31].map(|bit| cpu::decide(7, !0, !(1 << bit), !0, !0)), [2; 3]);
    assert_eq!([cpu::decide(6, !0, !0, !0, !0), cpu::decide(7, !0, !0, !(1 << 10), !0)], [1, 1]);
    assert_eq!([cpu::decide(7, !2, !0, !0, !0), cpu::decide(7, !0, !0, !0, 2)], [1, 1]);
    assert_eq!([!0, !2, !(1 << 8)].map(cpu::decide_bytes), [true, false, false]);
}
