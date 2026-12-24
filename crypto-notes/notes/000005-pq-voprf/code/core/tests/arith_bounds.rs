//! Arithmetic at the widest moduli, longest transforms and largest sums that the modules allow.
use sylvanite_core::ext::Ext;
use sylvanite_core::fp::{Fp, FpCtx, csub, reduce_cols};
use sylvanite_core::fp_lanes::pow_all;
use sylvanite_core::ntt::{Ntt, roots};
use sylvanite_core::rs::{coset_tw, rs_encode};
use sylvanite_core::zq::{AccVec, Zq};

const SMALL: u64 = (1 << 32) - 5;
const BIG: u64 = 65485 << 32 | 1;

fn words(mut s: u64) -> impl Iterator<Item = u64> {
    std::iter::repeat_with(move || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        s ^ (s >> 29)
    })
}

fn mul(q: u64, a: u64, b: u64) -> u64 {
    (a as u128 * b as u128 % q as u128) as u64
}

fn psi(z: &Zq, logn: usize) -> u64 {
    (2..).map(|g| z.pow(g, (z.q - 1) >> (logn + 1))).find(|&p| z.pow(p, 1 << logn) == z.q - 1).unwrap()
}

#[test]
fn powers_are_reduced() {
    for q in [SMALL, BIG] {
        let z = Zq::new(q);
        let mut p = 1;
        for got in z.powers(q / 3, 4000) {
            assert_eq!(got, p);
            p = mul(q, p, q / 3);
        }
    }
}

#[test]
fn products_follow_the_first_length() {
    for q in [SMALL, BIG] {
        let (z, mut acc) = (Zq::new(q), AccVec::new(3));
        acc.mac(&z, &[2, 3], &[5, 7, 11]);
        assert_eq!(acc.finish(&z), [10, 21, 0]);
    }
}

/// The multiplier x is close to q and x * 2^24 sits slightly above a multiple of q, so that both halves of each sum reach their maximum.
#[test]
fn longest_sum_of_multiples() {
    let q = 65535 << 32 | 1;
    let z = Zq::new(q);
    let x = words(1).take(1 << 18).map(|w| q - 1 - (w >> 24)).max_by_key(|&x| x + z.mul_lazy(z.t24, x)).unwrap();
    assert!(x + z.mul_lazy(z.t24, x) > 2 * q + (1 << 36));
    let (a, mut acc) = (q - 2, AccVec::new(1));
    (0..1 << 15).for_each(|_| acc.axpy(&z, x, &[a]));
    assert_eq!(acc.finish(&z), [mul(q, mul(q, a, x), 1 << 15)]);
}

#[test]
fn extension_of_degree_eight() {
    for q in [SMALL, BIG] {
        let z = Zq::new(q);
        let (x, mut w) = (Ext::new(&z, 8, q / 3), words(q).map(|w| w % q));
        for _ in 0..200 {
            let [a, b]: [[u64; 8]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| w.next().unwrap()));
            let (c, m) = (x.kmul(&z, &a, &b), x.mulmat(&z, &b));
            for k in 0..8 {
                let row: Vec<u64> = (0..8).map(|i| if i <= k { b[k - i] } else { mul(q, q / 3, b[8 + k - i]) }).collect();
                assert_eq!(m[k][..], row);
                assert_eq!(c[k], (0..8).fold(0, |s, i| (s + mul(q, row[i], a[i])) % q));
            }
        }
    }
}

#[test]
fn longest_transform() {
    let z = Zq::new(BIG);
    let t = Ntt::new(&z, 15, psi(&z, 15));
    let top = vec![BIG - 1; 1 << 15];
    let mixed: Vec<u64> = words(2).take(1 << 15).map(|w| w % BIG).collect();
    // The sums of blocks of 32 values alternate between 0 and just above a multiple of q.
    let steps = (0..1 << 15).map(|i| [[0; 2], [BIG - 1, 2]][i >> 5 & 1].get(i & 31).copied().unwrap_or(0)).collect();
    for a in [top, mixed, steps] {
        let mut b = a.clone();
        t.inv(&z, &mut b);
        t.fwd(&z, &mut b);
        assert!(a == b);
    }
}

#[test]
fn long_cosets() {
    let z = Zq::new(BIG);
    let r = roots(&z, 13, psi(&z, 13));
    let row: Vec<u64> = words(3).take(700).map(|w| w % BIG).collect();
    let mut out = vec![[0u64; 4]; 1 << 10];
    rs_encode(&z, &coset_tw::<4>(&z, &r, 10, 4), &row, &mut out);
    for (x, l) in (0..1 << 10).map(|x| (x, x % 4)) {
        let i = ((4 + l) << 10) + x;
        let at = if i % 2 == 0 { r[(r.len() + i) / 2] } else { BIG - r[(r.len() + i) / 2] };
        assert_eq!(out[x][l], row.iter().rev().fold(0, |s, &c| (mul(BIG, s, at) + c) % BIG));
    }
}

/// An odd number of 21 bytes, the most that six limbs allow.
const P: [u64; 3] = [0x9e37_79b9_7f4a_7c15, 0xc2b2_ae3d_27d4_eb4f, 0xf3_a5c8_5e17];
type N = (u64, u128);

fn add(a: N, b: N) -> N {
    let p = (P[2], (P[1] as u128) << 64 | P[0] as u128);
    let (lo, c) = a.1.overflowing_add(b.1);
    let s = (a.0 + b.0 + c as u64, lo);
    if s < p { s } else { (s.0 - p.0 - (s.1 < p.1) as u64, s.1.wrapping_sub(p.1)) }
}

fn times(a: N, b: N) -> N {
    (0..168).rev().fold((0, 0), |r, i| if (if i < 128 { b.1 >> i } else { b.0 as u128 >> (i - 128) }) & 1 == 1 { add(add(r, r), a) } else { add(r, r) })
}

fn bytes(a: N) -> Vec<u8> {
    [&a.1.to_le_bytes()[..], &a.0.to_le_bytes()[..5]].concat()
}

#[test]
fn widest_modulus() {
    let f = FpCtx::<6>::new(&P, 21);
    let mut w = words(4);
    let mut next = || w.next().unwrap();
    let n: Vec<N> = (0..2001).map(|_| (next() % P[2], (next() as u128) << 64 | next() as u128)).collect();
    let x: Vec<_> = n.iter().map(|&a| f.from_bytes(&bytes(a)).unwrap()).collect();
    let cubes = pow_all(&f, &x, &[3]);
    for i in 0..2000 {
        let (a, b) = (n[i], n[i + 1]);
        let wide = f.from_wide(&[a.1 as u64, (a.1 >> 64) as u64, a.0]);
        let folded = f.fold(&x[i..i + 2]);
        for (got, want) in [(x[i], a), (wide, a), (f.mul(&x[i], &x[i + 1]), times(a, b)), (folded, times(a, times(b, b))), (cubes[i], times(a, times(a, a)))] {
            assert_eq!(csub(&f.p, &got.v), got.v, "below p");
            assert_eq!(f.to_bytes(&got), bytes(want));
        }
    }
}

/// An unreduced product that represents a small value is p too large.
#[test]
fn small_stored_values() {
    let f = FpCtx::<6>::new(&P, 21);
    for k in 0..20 {
        let x = Fp { v: [k, 0, 0, 0, 0, 0] };
        let b = f.to_bytes(&x);
        let w: Vec<u64> = b.chunks(8).map(|c| c.iter().rev().fold(0, |s, &x| s << 8 | x as u64)).collect();
        assert_eq!((f.from_bytes(&b).unwrap().v, f.from_wide(&w).v), (x.v, x.v));
    }
}

#[test]
fn largest_columns() {
    let f = FpCtx::<6>::new(&[u64::MAX - 64, (1 << 16) - 1], 10);
    let mut t = [0u64; 6];
    for (i, j) in (0..3).flat_map(|i| (0..3).map(move |j| (i, j))) {
        t[i + j] += ((1 << 29) - 1) * f.p[j] as u64;
    }
    assert_eq!(reduce_cols(&f, &t), [0; 6], "(2^87 - 1) p");
}
