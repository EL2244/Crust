//! The adder of Lemma F4.
use crate::{field::*, proof::Batch};

/// Constraints that vanish exactly when the n <= 2^A words ad add up to tg modulo 2^width, of degree at most 2^A.
/// From the top column down, p holds the product P of the lemma, c the carry into this column and nx the carry out of it.
pub fn adder(ad: &[&[u128]], tg: &[u128], bt: &mut Batch) {
    let n = ad.len();
    let mut aa = 0;
    while 1 << aa < n {
        aa += 1
    }
    let m = 1usize << aa;
    let mut nx = vec![0u128; aa + 1];
    let top = tg.len() - 1;
    for i in (0..=top).rev() {
        let mut p = vec![0u128; m + 1];
        p[0] = 1;
        for (j, a) in ad.iter().enumerate() {
            for e in (2..=(j + 1).min(m)).rev() {
                p[e] ^= mul(p[e - 1], a[i]);
            }
            p[1] ^= a[i];
        }
        let mut c = vec![0u128; aa + 1];
        for a in 0..=aa {
            if i + a > top {
                break;
            }
            let s = 1 << a;
            c[a] = p[s] ^ if a == 0 { tg[i] } else { nx[a - 1] };
            if a == aa || i == 0 {
                bt.push(c[a]);
            }
            if a < aa {
                let mut e = m;
                while e > s {
                    if e % (2 * s) == 0 {
                        p[e] ^= mul(p[e - s], c[a]);
                    }
                    e -= s;
                }
            }
        }
        nx = c;
    }
}
