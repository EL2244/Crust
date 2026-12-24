//! Constraints for Keccak rounds. A state is 1,600 field elements, at index 64 * lane + z.
use crate::{field::*, keccak::*, proof::Batch};
pub type State = Vec<u128>;

/// Column parities.
fn parity(a: &[u128]) -> Vec<u128> {
    (0..320).map(|i| a[i] ^ a[i + 320] ^ a[i + 640] ^ a[i + 960] ^ a[i + 1280]).collect()
}

/// theta, rho and pi.
fn linear(a: &[u128], b: &mut [u128]) {
    let c = parity(a);
    let dd: Vec<u128> = (0..320)
        .map(|i| {
            let (x, z) = (i / 64, i % 64);
            c[(x + 4) % 5 * 64 + z] ^ c[(x + 1) % 5 * 64 + (z + 63) % 64]
        })
        .collect();
    for l in 0..25 {
        let (t, r, x) = (64 * pi(l), RHO[l] as usize, l % 5);
        for z in 0..64 {
            b[t + ((z + r) & 63)] = a[64 * l + z] ^ dd[64 * x + z];
        }
    }
}

/// The inverse of linear. The inverse of theta is a product of its powers 2^j on the parity plane.
fn linear_inverse(b: &[u128], a: &mut [u128]) {
    for l in 0..25 {
        let (t, r) = (64 * pi(l), RHO[l] as usize);
        for z in 0..64 {
            a[64 * l + z] = b[t + ((z + r) & 63)];
        }
    }
    let c0 = parity(a);
    let mut c = c0.clone();
    for j in [0, 1, 2, 3, 4, 5, 7] {
        let s = 1usize << j;
        c = (0..320)
            .map(|i| {
                let (x, z) = (i / 64, i % 64);
                c[i] ^ c[(x + 4 * s) % 5 * 64 + z] ^ c[(x + s) % 5 * 64 + (z + 128 - s) % 64]
            })
            .collect();
    }
    for i in 0..1600 {
        a[i] ^= c0[i % 320] ^ c[i % 320];
    }
}
fn chi(b: &[u128], a: &mut [u128], r: usize) {
    for y in 0..5 {
        for x in 0..5 {
            let (i, j, k) = (320 * y + 64 * x, 320 * y + 64 * ((x + 1) % 5), 320 * y + 64 * ((x + 2) % 5));
            for z in 0..64 {
                a[i + z] = b[i + z] ^ mul(b[j + z] ^ 1, b[k + z]);
            }
        }
    }
    for z in 0..64 {
        a[z] ^= (RC[r] >> z & 1) as u128;
    }
}

/// iota and the inverse of chi, of degree 3.
fn chi_inverse(a: &mut [u128], b: &mut [u128], r: usize) {
    for z in 0..64 {
        a[z] ^= (RC[r] >> z & 1) as u128;
    }
    for t in 0..320 {
        let o = 320 * (t / 64) + t % 64;
        let v = [a[o], a[o + 64], a[o + 128], a[o + 192], a[o + 256]];
        for x in 0..5 {
            b[o + 64 * x] = v[x] ^ mul(v[(x + 1) % 5] ^ 1, v[(x + 2) % 5] ^ mul(v[(x + 3) % 5] ^ 1, v[(x + 4) % 5]));
        }
    }
}

/// Rounds r0..r0+f+b: f forward from a and b >= 1 backward from o, compared at the input of chi.
pub fn check_rounds(a: &[u128], o: &[u128], r0: usize, f: usize, b: usize, bt: &mut Batch) {
    let mut x = a.to_vec();
    let mut t = vec![0u128; 1600];
    for r in r0..r0 + f {
        linear(&x, &mut t);
        chi(&t, &mut x, r);
    }
    linear(&x, &mut t);
    x.copy_from_slice(o);
    let mut y = vec![0u128; 1600];
    for j in (0..b).rev() {
        chi_inverse(&mut x, &mut y, r0 + f + j);
        if j > 0 {
            linear_inverse(&y, &mut x);
        }
    }
    for r in 0..320 {
        let o = 320 * (r / 64) + r % 64;
        for x in 0..5 {
            bt.push(t[o + 64 * x] ^ y[o + 64 * x]);
        }
    }
}
