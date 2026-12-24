//! Arithmetic, rounding and packing against their plain definitions.
mod common;
use common::{Coins, SETS};
use mldsa::{Poly, Q, encode, ring, round, sample};

const QI: i64 = Q as i64;

fn modpm(r: i64, m: i64) -> i64 {
    let x = r.rem_euclid(m);
    if x <= m / 2 { x } else { x - m }
}

fn schoolbook(a: &[i64; 256], b: &[i64; 256]) -> [i128; 256] {
    let mut c = [0i128; 256];
    for i in 0..256 {
        for j in 0..256 {
            let p = a[i] as i128 * b[j] as i128;
            if i + j < 256 { c[i + j] += p } else { c[i + j - 256] -= p }
        }
    }
    c
}

#[test]
fn scalars_agree_with_plain_remainders() {
    let mut coins = Coins::new("test/scalars");
    let edges = [0, 1, 2, 4190207, 4190208, 4190209, Q - 2, Q - 1];
    let mut pairs: Vec<(u32, u32)> = edges.iter().flat_map(|&a| edges.map(|b| (a, b))).collect();
    pairs.extend((0..200_000).map(|_| (coins.below(Q as u64) as u32, coins.below(Q as u64) as u32)));
    for (a, b) in pairs {
        assert_eq!(ring::add(a, b) as i64, (a as i64 + b as i64) % QI);
        assert_eq!(ring::sub(a, b) as i64, (a as i64 - b as i64).rem_euclid(QI));
        assert_eq!(ring::mul(a, b) as i64, a as i64 * b as i64 % QI);
        assert_eq!(ring::centre(a) as i64, modpm(a as i64, QI));
        assert_eq!(ring::from_signed(ring::centre(a)), a);
        assert_eq!(ring::larger(a, b), a.max(b));
    }
    for i in 0..400_000u64 {
        let k = coins.below((1 << 52) / Q as u64);
        for x in [k * Q as u64, (k * Q as u64).max(1) - 1, coins.below(1 << 52), (1 << 52) - 1 - i] {
            assert_eq!(ring::reduce(x) as u64, x % Q as u64);
        }
        let y = coins.below((1 << 51) - 1) as i64 - ((1 << 50) - 1);
        assert_eq!(ring::reduce_signed(y) as i64, y.rem_euclid(QI));
    }
    for x in [-(1i64 << 50) + 1, (1 << 50) - 1, -QI, -1, 0] {
        assert_eq!(ring::reduce_signed(x) as i64, x.rem_euclid(QI));
    }
    assert_eq!(
        (ring::size(i32::MAX), ring::size(-i32::MAX), ring::size(0)),
        (i32::MAX as u32, i32::MAX as u32, 0)
    );
}

#[test]
fn rounding_agrees_with_the_standard_at_every_value() {
    for set in SETS {
        let p = set.params();
        let (g, m) = (2 * p.gamma2 as i64, p.cells as i64);
        assert_eq!(m * g, QI - 1);
        for r in 0..Q {
            let r0 = modpm(r as i64, g);
            let want = if r as i64 - r0 == QI - 1 { (0, r0 - 1) } else { ((r as i64 - r0) / g, r0) };
            let (a, b) = round::decompose(set, r);
            assert_eq!((a as i64, b as i64), want);
            let moved = if want.1 > 0 { (want.0 + 1) % m } else { (want.0 - 1).rem_euclid(m) };
            assert_eq!(round::use_hint(set, true, r) as i64, moved);
            assert_eq!(round::use_hint(set, false, r), a);
        }
    }
    for r in 0..Q {
        let r0 = modpm(r as i64, 8192);
        let (a, b) = round::power2round(r);
        assert_eq!((a as i64, b as i64), ((r as i64 - r0) / 8192, r0));
    }
}

#[test]
fn a_hint_leads_to_the_high_bits_of_the_sum() {
    let mut coins = Coins::new("test/hints");
    for set in SETS {
        let g = set.params().gamma2 as u64;
        for _ in 0..200_000 {
            let r = coins.below(Q as u64) as u32;
            let z = ring::from_signed(coins.below(2 * g + 1) as i32 - g as i32);
            let h = round::make_hint(set, z, r);
            assert_eq!(round::use_hint(set, h, r), round::decompose(set, ring::add(r, z)).0);
        }
    }
}

#[test]
fn products_agree_with_the_schoolbook() {
    let mut coins = Coins::new("test/products");
    for _ in 0..20 {
        let (a, b) = (coins.poly(), coins.poly());
        let want = schoolbook(&a.map(i64::from), &b.map(i64::from)).map(|x| x.rem_euclid(Q as i128) as u32);
        assert_eq!(ring::multiply(&a, &b), want);
        let c = sample::sample_in_ball(&coins.array::<48>(), 49);
        assert_eq!(c.iter().filter(|&&x| x == 1 || x == Q - 1).count(), 49);
        assert_eq!(c.iter().filter(|&&x| x == 0).count(), 207);
        let s: [i32; 256] = core::array::from_fn(|_| coins.below(1 << 25) as i32 - (1 << 24));
        let want = schoolbook(&ring::centred(&c).map(i64::from), &s.map(i64::from)).map(|x| x as i32);
        assert_eq!(ring::challenge_times(&c, &s), want);
    }
    let top = [Q - 1; 256];
    let mut t = top;
    ring::ntt(&mut t);
    ring::intt(&mut t);
    assert_eq!(t, top);
}

#[test]
fn a_matrix_of_largest_entries_does_not_overflow() {
    let a = mldsa::Matrix { k: 8, l: 7, rows: [[[Q - 1; 256]; 7]; 8] };
    let mut out = [[0; 256]; 8];
    a.times_ntt(&[[Q - 1; 256]; 7], &mut out);
    assert_eq!(out, [[7; 256]; 8]);
}

#[test]
fn norms_find_the_largest_size_at_any_place() {
    for j in 0..256 {
        for x in [1, 4190208, 4190209, Q - 1] {
            let mut a: Poly = [0; 256];
            a[j] = x;
            assert_eq!(ring::norm(&a), x.min(Q - x));
            assert_eq!(ring::vector_norm(&[[0; 256], a], 2), x.min(Q - x));
            assert_eq!(ring::vector_norm(&[[0; 256], a], 1), 0);
        }
    }
}

#[test]
fn packing_round_trips_at_every_width() {
    let mut coins = Coins::new("test/pack");
    for bits in 1..=32u32 {
        let w: Poly = core::array::from_fn(|j| {
            if j == 7 { u32::MAX >> (32 - bits) } else { coins.below(1 << bits) as u32 }
        });
        let mut y = vec![0xa5; 32 * bits as usize + 5];
        encode::pack(&w, bits, &mut y, 3);
        assert_eq!((&y[..3], &y[y.len() - 2..]), (&[0xa5; 3][..], &[0xa5; 2][..]));
        for j in 0..256 * bits as usize {
            assert_eq!(
                (y[3 + j / 8] >> (j % 8)) as u32 & 1,
                (w[j / bits as usize] >> (j % bits as usize)) & 1
            );
        }
        assert_eq!(encode::unpack(&y, 3, bits), w);
    }
}
