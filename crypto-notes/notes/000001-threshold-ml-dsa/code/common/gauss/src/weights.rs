//! The law of the table's part of a value, in exact integers. The variance is public, so this runs in variable time.
use crate::ext::Big;
use crate::ext::add;
use crate::ext::big;
use crate::ext::copy;
use crate::ext::mul;
use crate::ext::quotient;
use crate::ext::remainder;
use crate::ext::shl;
use crate::ext::shr;
use crate::ext::sign;
use crate::ext::sub;
use crate::ext::word;

/// The tangent numbers, which give the cumulants of a fair bit.
const TAN: [u64; 10] =
    [1, 2, 16, 272, 7936, 353_792, 22_368_256, 1_903_757_312, 209_865_342_976, 29_088_885_112_832];
/// The weights sum to 2^WB: 256 cells of the table, each holding 2^96.
const WB: usize = 104;
/// Fractional bits of the working values.
const F: usize = 256;

/// 1 as a working value.
fn unit() -> Big {
    shl(&big(1), F)
}
fn pow4(e: usize) -> Big {
    shl(&big(1), 2 * e)
}
/// The product of two working values.
fn product(a: &Big, b: &Big) -> Big {
    shr(&mul(a, b), F)
}
/// floor(a / b), from the quotient that rounds towards zero.
fn div_floor(a: &Big, b: &Big) -> Big {
    let below = sign(&remainder(a, b)) == -sign(b);
    sub(&quotient(a, b), &big(u64::from(below)))
}

/// The sum of the m[l] 4^(r l).
fn moment(m: &[u8], r: usize) -> Big {
    let mut sum = big(0);
    for l in 0..m.len() {
        sum = add(&sum, &mul(&big(u64::from(m[l])), &pow4(r * l)));
    }
    sum
}
/// One over the variance that is left to the table, in units of 4^-j.
fn inverse(num: u64, den: u64, m: &[u8]) -> Big {
    let above = mul(&mul(&unit(), &big(den)), &pow4(m.len() + 1));
    div_floor(&above, &sub(&mul(&big(4), &big(num)), &mul(&big(den), &moment(m, 1))))
}
/// The ladder's cumulants of order 2 r over (2 r)!, for r from 1 to 10, after a zero.
fn cumulants(m: &[u8]) -> Vec<Big> {
    let (mut c, mut fact) = (Vec::new(), big(1));
    c.push(big(0));
    for r in 1..11 {
        fact = mul(&fact, &mul(&big((2 * r - 1) as u64), &big((2 * r) as u64)));
        let above = mul(&mul(&unit(), &big(TAN[r - 1])), &moment(m, r));
        c.push(div_floor(&above, &mul(&fact, &pow4(r * (m.len() + 1)))));
    }
    c
}
/// The sum of the r c[r] d[n - r] for r from 2 to n.
fn convolve(c: &[Big], d: &[Big], n: usize) -> Big {
    let mut sum = big(0);
    for r in 2..n + 1 {
        sum = add(&sum, &mul(&big(r as u64), &product(&c[r], &d[n - r])));
    }
    sum
}
/// The coefficients d[0] to d[10] of the exponential of the cumulants from order 4 on.
fn series(c: &[Big]) -> Vec<Big> {
    let mut d = Vec::new();
    d.push(unit());
    d.push(big(0));
    for n in 2..11 {
        let next = div_floor(&convolve(c, &d, n), &big(n as u64));
        d.push(next);
    }
    d
}
/// exp(-w / 2). 80 terms of the series leave an error far below 2^-F at the arguments that arise.
fn decay(w: &Big) -> Big {
    let (mut q, mut t) = (unit(), unit());
    for i in 1..81u64 {
        t = div_floor(&sub(&big(0), &product(&t, w)), &big(2 * i));
        q = add(&q, &t);
    }
    q
}
/// s with term n of the Hermite series, where h is the polynomial of degree n + 1. Even n add nothing.
fn term(s: Big, d: &[Big], n: u64, h: &Big) -> Big {
    let k = (n / 2 + 1) as usize;
    if n % 4 == 1 {
        sub(&s, &product(&d[k], h))
    } else if n % 4 == 3 {
        add(&s, &product(&d[k], h))
    } else {
        s
    }
}
/// The correction at the size g. The series stops at degree 20; its ten cumulants match the ladder's to that order.
fn hermite(w: &Big, d: &[Big], g: u64) -> Big {
    let (mut h0, mut h1, mut s) = (unit(), mul(&big(g), w), unit());
    for n in 1..20u64 {
        let h2 = product(&sub(&mul(&big(g), &h1), &mul(&big(n), &h0)), w);
        s = term(s, d, n, &h2);
        h0 = h1;
        h1 = h2;
    }
    s
}
/// Whether g 2^j lies within twelve standard deviations. The ladder adds to this size.
fn inside(num: u64, den: u64, j: usize, g: u64) -> bool {
    u128::from(g) * u128::from(g) * (1u128 << (2 * j)) * u128::from(den) <= 144 * u128::from(num)
}
/// The masses of the sizes 0 to 255, before they are scaled. Sizes from the first one outside on get none.
fn masses(num: u64, den: u64, j: usize, w: &Big, d: &[Big]) -> Vec<Big> {
    let q = decay(w);
    let (mut e, mut a, b) = (unit(), copy(&q), product(&q, &q));
    let (mut p, mut live) = (Vec::new(), true);
    for g in 0..256u64 {
        live = live && inside(num, den, j, g);
        if live {
            p.push(mul(&product(&e, &hermite(w, d, g)), &big(2 - u64::from(g == 0))));
            e = product(&e, &a);
            a = product(&a, &b);
        } else {
            p.push(big(0));
        }
    }
    p
}
fn total(p: &[Big]) -> Big {
    let mut sum = big(0);
    for g in 0..p.len() {
        sum = add(&sum, &p[g]);
    }
    sum
}

/// The weight n[g] of the size g, for the variance num / den and the ladder m. The weights divide the ladder's law
/// out of the Gaussian by a series in Hermite polynomials, so that table and ladder together are nearly Gaussian.
pub(crate) fn weights(num: u64, den: u64, m: &[u8]) -> [u128; 256] {
    let p = masses(num, den, m.len(), &inverse(num, den, m), &series(&cumulants(m)));
    let sum = total(&p);
    let mut out = [0u128; 256];
    let mut rest: u128 = 0;
    for g in 1..256 {
        out[g] = word(&div_floor(&shl(&p[g], WB), &sum));
        rest += out[g];
    }
    out[0] = (1u128 << WB) - rest;
    out
}
