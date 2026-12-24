//! Xoofff on Xoodoo[6], on bits and as constraints. A state is 384 field elements, at index 32 * lane + z.
use crate::{field::*, keccak_rounds::State, proof::Batch};
const ROUND_CONSTANTS: [u32; 6] = [0x60, 0x2c, 0x380, 0xf0, 0x1a0, 0x12];
fn shift_plane(a: &[u128], t: usize, v: usize) -> Vec<u128> {
    (0..128).map(|i| a[((i / 32 + 64 - t) & 3) * 32 + ((i + 512 - v) & 31)]).collect()
}
fn shift_planes(a: &mut [u128], s: [usize; 4]) {
    let (x, y) = (shift_plane(&a[128..256], s[0], s[1]), shift_plane(&a[256..], s[2], s[3]));
    a[128..256].copy_from_slice(&x);
    a[256..].copy_from_slice(&y);
}
fn theta(a: &mut [u128], pw: &[usize]) {
    let p0: Vec<u128> = (0..128).map(|i| a[i] ^ a[i + 128] ^ a[i + 256]).collect();
    let mut p = p0.clone();
    for &s in pw {
        let (x, y) = (shift_plane(&p, s, 5 * s), shift_plane(&p, s, 14 * s));
        for i in 0..128 {
            p[i] ^= x[i] ^ y[i]
        }
    }
    for i in 0..384 {
        a[i] ^= p[i & 127] ^ p0[i & 127]
    }
}
fn chi(a: &mut [u128]) {
    for i in 0..128 {
        let (x, y, z) = (a[i], a[i + 128], a[i + 256]);
        a[i] ^= mul(y ^ 1, z);
        a[i + 128] ^= mul(z ^ 1, x);
        a[i + 256] ^= mul(x ^ 1, y);
    }
}
fn iota(a: &mut [u128], r: usize) {
    for z in 0..10 {
        a[z] ^= (ROUND_CONSTANTS[r] >> z & 1) as u128
    }
}

/// The first n rounds.
fn forward(a: &[u128], n: usize) -> State {
    let mut a = a.to_vec();
    for r in 0..n {
        theta(&mut a, &[1]);
        shift_planes(&mut a, [1, 0, 0, 11]);
        iota(&mut a, r);
        chi(&mut a);
        shift_planes(&mut a, [0, 1, 2, 8]);
    }
    a
}

/// Three rounds forward from a against three backward from o, of degree 8.
fn check_permutation(a: &[u128], o: &[u128], bt: &mut Batch) {
    let x = forward(a, 3);
    let mut y = o.to_vec();
    for r in [5, 4, 3] {
        shift_planes(&mut y, [0, 31, 2, 24]);
        chi(&mut y);
        iota(&mut y, r);
        shift_planes(&mut y, [3, 0, 0, 21]);
        theta(&mut y, &[1, 2, 4, 8, 16]);
    }
    for i in 0..384 {
        bt.push(x[i] ^ y[i])
    }
}
fn roll(a: &[u128], n: &[u128]) -> State {
    [&a[128..], &a[32..128], n].concat()
}

/// The rolling function of the compression layer.
fn roll_c(a: &[u128]) -> State {
    let n: State = (0..32).map(|z| a[z] ^ if z >= 13 { a[z - 13] } else { 0 } ^ a[128 + ((z + 29) & 31)]).collect();
    roll(a, &n)
}

/// The new lane of the rolling function of the expansion layer, of degree 2.
fn roll_e_lane(a: &[u128]) -> State {
    (0..32)
        .map(|z| mul(a[128 + z], a[256 + z]) ^ a[(z + 27) & 31] ^ a[128 + ((z + 19) & 31)] ^ (z < 3) as u128)
        .collect()
}
fn padded(key: &[u128]) -> State {
    let mut a = key.to_vec();
    a.push(1);
    a.resize(384, 0);
    a
}
fn masked_label(lab: &[u8], k: &[u128]) -> State {
    padded(&(0..256).map(|i| bit(lab, i) as u128).collect::<State>()).iter().zip(k).map(|(a, b)| a ^ b).collect()
}

/// nb blocks of Xoofff on a 32-byte label, and the committed states. For tests, the result of step number fault has a bit flipped.
pub fn xoofff(key: u128, lab: &[u8], nb: usize, fault: Option<usize>) -> (State, State) {
    if nb == 0 {
        return (vec![], vec![]);
    }
    let mut steps = 0;
    let mut step = |mut a: State| {
        a[0] ^= (fault == Some(steps)) as u128;
        steps += 1;
        a
    };
    let k = step(forward(&padded(&(0..128).map(|i| key >> i & 1).collect::<State>()), 6));
    let x = step(forward(&masked_label(lab, &k), 6));
    let mut y = step(forward(&x, 6));
    let kk = roll_c(&roll_c(&k));
    let mut tr = [&k[..], &x, &y].concat();
    let mut o = vec![];
    for j in 0..nb {
        if j > 0 {
            let n = step(roll_e_lane(&y));
            y = roll(&y, &n);
            tr.extend(n);
        }
        o.extend(step(forward(&y, 6)).iter().zip(&kk).map(|(a, b)| a ^ b));
    }
    (o, tr)
}

/// Constraints that o is the output, given the committed states w.
pub fn check_xoofff(key: &[u128], lab: &[u8], w: &[u128], o: &[u128], bt: &mut Batch) {
    if o.is_empty() {
        return;
    }
    let (k, x, mut y) = (&w[..384], &w[384..768], w[768..1152].to_vec());
    check_permutation(&padded(key), k, bt);
    check_permutation(&masked_label(lab, k), x, bt);
    check_permutation(x, &y, bt);
    let kk = roll_c(&roll_c(k));
    for (j, b) in o.chunks(384).enumerate() {
        if j > 0 {
            let n = &w[1120 + 32 * j..1152 + 32 * j];
            for (a, b) in roll_e_lane(&y).iter().zip(n) {
                bt.push(a ^ b)
            }
            y = roll(&y, n);
        }
        check_permutation(&y, &b.iter().zip(&kk).map(|(a, b)| a ^ b).collect::<State>(), bt);
    }
}
