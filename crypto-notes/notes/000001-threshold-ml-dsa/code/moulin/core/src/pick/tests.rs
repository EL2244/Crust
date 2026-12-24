use super::*;
use crate::field::Q;
use crate::fips::Challenge;
use crate::lift::phase;

#[test]
fn the_cost_is_the_square_of_the_reach_into_the_margin() {
    for (p, bias) in (0..=u16::MAX).flat_map(|p| [-512, -511, -390, -1, 0, 7, 15_871].map(|bias| (p, bias))) {
        let far = ((p as i32 + 512) % 1_024 - 512).abs();
        assert_eq!(cost(p, bias), (bias + far).max(0).pow(2) as u32);
    }
}

fn matrix(seed: u8) -> Matrix {
    Matrix::expand(&[seed; 32])
}

fn tilde(seed: u64) -> Vec<u16> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..LEN_K)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            (x >> 20) as u16 & MASK
        })
        .collect()
}

/// Column j's row i of A by coefficient, as residues in [0, q).
fn column(a: &Matrix, i: usize, j: usize) -> Vec<i64> {
    let mut entry: Vec<Fq> = (0..N).map(|c| a.entry(N * i + c, j)).collect();
    inverse_ntt(&mut entry);
    entry.iter().map(|x| x.value() as i64).collect()
}

/// Coefficient n of a X^e mod q, in [0, q), for e < 512, by the rule X^256 = -1 alone.
fn times_monomial(a: &[i64], e: usize, n: usize) -> i64 {
    let q = Q as i64;
    let (index, sign) = ((n + 512 - e) % 512, 1);
    let (index, sign) = if index < N { (index, sign) } else { (index - N, -sign) };
    (sign * a[index]).rem_euclid(q)
}

fn phases_by_definition(a: &Matrix, w: &[u16], k: usize) -> Vec<u16> {
    (0..ROWS)
        .flat_map(|i| {
            let (first, second) = (column(a, i, 0), column(a, i, 1));
            (0..N)
                .map(move |n| {
                    let rounded = |x: i64| phase(Fq::reduce(x as u64)) as u32;
                    let sum = w[N * i + n] as u32
                        + rounded(times_monomial(&first, k % 512, n))
                        + rounded(times_monomial(&second, k / 512, n));
                    (sum % (1 << 14)) as u16
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

fn score_by_definition(p: &[u16], margin: i32) -> u32 {
    p.iter()
        .map(|&p| {
            let off = (p as i32 + 512).rem_euclid(1_024) - 512;
            let past = (margin - 512 + off.abs()).max(0);
            (past * past) as u32
        })
        .sum()
}

#[test]
fn the_table_gives_the_specified_phases_and_scores() {
    let (a, w) = (matrix(3), tilde(4));
    let table = OffsetTable::new(&a);
    let scores = scores(&table, 122, &w);
    let ks = [0, 1, 255, 256, 257, 511, 512, 513, 4_095, 4_096, 8_191];
    for k in ks.into_iter().chain((0..40).map(|i| (i * 2_039 + 7) % OFFSETS)) {
        let p = phases_by_definition(&a, &w, k);
        assert_eq!(phases(&table, &w, k), p, "offset {k}");
        assert_eq!(scores[k], score_by_definition(&p, 122), "offset {k}");
    }
    // Control: the phase of the sum of the two products, in place of the sum of their phases, gives other phases.
    let (first, second) = (column(&a, 0, 0), column(&a, 0, 1));
    let summed: Vec<u16> = (0..N)
        .map(|n| {
            let x = (times_monomial(&first, 300, n) + times_monomial(&second, 9, n)) % Q as i64;
            (w[n] as u32 + phase(Fq::reduce(x as u64)) as u32) as u16 & MASK
        })
        .collect();
    assert_ne!(&phases(&table, &w, 9 * 512 + 300)[..N], &summed[..]);
    // Control: another margin gives other scores.
    assert_ne!(scores, super::scores(&table, 123, &w));
}

#[test]
fn ball_is_the_stock_challenge_by_coefficient() {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    for seed in 0..20u8 {
        let ctilde = [seed; 48];
        let c = ball(&ctilde);
        // Algorithm 29 as FIPS 204 writes it, on the SHAKE256 of another crate.
        let mut bytes = [0u8; 1_024];
        shake::Shake256::default().chain(ctilde).finalize_xof().read(&mut bytes);
        let (mut want, mut at) = ([0i64; N], 8);
        for i in 207..256 {
            while bytes[at] as usize > i {
                at += 1;
            }
            let (j, h) = (bytes[at] as usize, bytes[(i - 207) / 8] >> ((i - 207) % 8) & 1);
            at += 1;
            want[i] = want[j];
            want[j] = 1 - 2 * h as i64;
        }
        assert_eq!(c, want);
        assert_eq!((c.iter().filter(|&&x| x != 0).count(), c.iter().map(|x| x.abs()).max()), (49, Some(1)));
        let mut slots: Vec<Fq> = c.iter().map(|&x| Fq::from_i64(x)).collect();
        crate::fips::ntt(&mut slots);
        assert!(slots[..] == Challenge::sample(&ctilde).0[..]);
        assert_eq!(self_product(&c)[0], 49);
        // The sparse sum is the definition.
        let dense: [i64; N] = core::array::from_fn(|k| {
            (0..N).map(|j| if j + k < N { c[j + k] * c[j] } else { -c[j + k - N] * c[j] }).sum()
        });
        assert_eq!(self_product(&c), dense);
    }
    // Control: a product without the sign at the wrap differs.
    let c = ball(&[1; 48]);
    let unsigned: [i64; N] = core::array::from_fn(|k| (0..N).map(|j| c[(j + k) % N] * c[j]).sum());
    assert_ne!(self_product(&c), unsigned);
}

#[test]
fn pick_takes_the_first_challenge_that_passes_among_the_16_best_offsets() {
    let (a, mu) = (matrix(5), [7; 64]);
    let table = OffsetTable::new(&a);
    let (mut picks, mut firsts) = (0, 0);
    for seed in 0..12 {
        let w = tilde(100 + seed);
        let scores = scores(&table, 122, &w);
        let mut order: Vec<(u32, usize)> = scores.iter().copied().zip(0..).collect();
        order.sort();
        let want = order[..RANKED].iter().enumerate().find_map(|(place, &(_, k))| {
            let w1: Vec<u8> = phases_by_definition(&a, &w, k)
                .iter()
                .map(|&p| (((p as u32 + 512) % (1 << 14)) / 1_024) as u8)
                .collect();
            let ctilde = ctilde(&mu, &widened(&w1));
            let c = ball(&ctilde);
            let cc = self_product(&c);
            let sum: i64 = (1..128).map(|i| cc[i] * cc[i]).sum();
            (sum <= 1_250).then_some((place, Pick { offset: k, w1, ctilde, c, cc }))
        });
        let got = pick(&table, 122, &mu, &w);
        assert_eq!(got, want.clone().map(|(_, pick)| pick));
        picks += got.is_some() as usize;
        firsts += want.is_some_and(|(place, _)| place == 0) as usize;
    }
    assert!(picks >= 11 && firsts < picks, "{picks} picks, {firsts} at the best offset");
}

#[test]
fn the_offset_is_the_specified_monomials() {
    let pick = |offset| Pick { offset, w1: Vec::new(), ctilde: [0; 48], c: [0; N], cc: [0; N] };
    for (k, first, sign, second) in
        [(0, 0, 1, 256), (300, 44, -1, 256), (8_191, 255, -1, 271), (513, 1, 1, 257)]
    {
        let y = pick(k).offset();
        assert_eq!((y[first], y[second], y.iter().filter(|&&x| x != 0).count()), (sign, 1, 2), "offset {k}");
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn pick_meets_the_check_figures_of_another_program() {
    let a = Matrix::expand(&[0; 32]);
    assert_eq!(
        (column(&a, 0, 0)[0], column(&a, 0, 1)[0], column(&a, 5, 4)[255]),
        (5_561_378, 4_288_012, 5_919_002)
    );
    let w: Vec<u16> = (0..LEN_K as u64).map(|m| (m * 2_654_435_761 % (1 << 14)) as u16).collect();
    let table = OffsetTable::new(&a);
    let mut order: Vec<(u32, usize)> = scores(&table, 122, &w).into_iter().zip(0..).collect();
    order.sort();
    let top: Vec<usize> = order[..RANKED].iter().map(|&(_, k)| k).collect();
    assert_eq!(
        top,
        [2542, 5089, 2193, 3537, 6133, 7729, 1779, 7305, 6427, 5785, 614, 863, 5784, 229, 3931, 7128]
    );
    assert_eq!((order[0].0, order[RANKED - 1].0), (1_390_030, 1_494_523));
    let pick = pick(&table, 122, &[0; 64], &w).expect("a pick");
    assert_eq!((pick.offset, hex(&pick.ctilde[..4])), (2542, "c9d439ef".to_string()));
    let first: Vec<(i64, usize)> =
        (0..N).filter(|&i| pick.c[i] != 0).map(|i| (pick.c[i], i)).take(4).collect();
    assert_eq!(first, [(1, 1), (-1, 20), (-1, 45), (1, 50)]);
    assert_eq!(pick.cc[1..128].iter().map(|x| x * x).sum::<i64>(), 1_130);
    // 13 of the 16 pass the filter.
    let passed = order[..RANKED]
        .iter()
        .filter(|&&(_, k)| {
            let w1: Vec<i64> = phases(&table, &w, k).iter().map(|&p| bucket(p) as i64).collect();
            passes(&self_product(&ball(&ctilde(&[0; 64], &w1))))
        })
        .count();
    assert_eq!(passed, 13);
    // Control: margin 121 moves the scores.
    assert_ne!(scores(&table, 121, &w)[2542], order[0].0);
}

#[test]
fn pick_ranks_offsets_of_equal_score_by_k() {
    let scores = [5, 5, 5, 9];
    let (mut floor, mut shifts) = (0, Vec::new());
    for _ in 0..scores.len() {
        let rank = next_rank(&scores, floor);
        shifts.push(rank % OFFSETS as u64);
        floor = rank + 1;
    }
    assert_eq!(shifts, [0, 1, 2, 3]);
    // Control: a floor one past the rank of offset 0 gives offset 1, which shares its score.
    assert_eq!(next_rank(&scores, 5 * OFFSETS as u64 + 1), 5 * OFFSETS as u64 + 1);
}

#[test]
fn pick_ranks_the_first_and_the_last_offset() {
    for k in [0, OFFSETS - 1] {
        let mut scores = vec![5; OFFSETS];
        scores[k] = 1;
        assert_eq!(next_rank(&scores, 0), (OFFSETS + k) as u64, "offset {k}");
    }
    // Control: an offset between them, which a search that leaves out either end still finds.
    let mut scores = vec![5; OFFSETS];
    scores[1] = 1;
    assert_eq!(next_rank(&scores, 0), (OFFSETS + 1) as u64);
}

#[test]
fn the_filter_takes_1250_and_refuses_1251() {
    let mut cc = [0; N];
    (cc[0], cc[1], cc[127], cc[128]) = (49, 35, 5, 100);
    assert!(passes(&cc));
    cc[64] = 1;
    assert!(!passes(&cc));
}

/// The two messages were found by a search over 3 10^8 values.
#[test]
fn pick_tries_the_16th_best_offset_and_not_the_17th() {
    let table = OffsetTable::new(&Matrix::expand(&[0; 32]));
    let w = Vec::from_iter((0..LEN_K as u32).map(|i| ((i * i * 7 + 13 * i) & 0x3fff) as u16));
    let scores = scores(&table, 122, &w);
    let mut best = Vec::from_iter(0..OFFSETS);
    best.sort_by_key(|&k| scores[k]);
    let mu = |n: u64| core::array::from_fn(|i| if i < 8 { n.to_le_bytes()[i] } else { 0 });
    assert_eq!(pick(&table, 122, &mu(118_747_545), &w).map(|pick| pick.offset), Some(best[15]));
    assert!(pick(&table, 122, &mu(312_017_311), &w).is_none());
    // Control: the 17th offset would pass.
    assert!(pick_at(&table, &mu(312_017_311), &w, best[16]).is_some());
}
