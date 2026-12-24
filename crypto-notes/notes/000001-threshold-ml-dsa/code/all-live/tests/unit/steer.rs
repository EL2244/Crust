//! The bounds that speed up the search of offsets lie below the scores, and the search finds the offset that the plain
//! search over all 4,096 offsets finds. The filter is tested in tests/steer.rs.
use super::*;
use harness::seed::fixed;

/// Rows of bytes from a counter, or all equal to one value, which makes the sums of the bounds stop at 255.
fn rows<const N: usize>(count: usize, seed: u64, flat: Option<u8>) -> Vec<[u8; N]> {
    let mut x = seed;
    let mut next = move || {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        flat.unwrap_or((x >> 56) as u8)
    };
    (0..count).map(|_| std::array::from_fn(|_| next())).collect()
}

#[test]
fn the_bounds_lie_below_the_scores_and_close_to_them() {
    for (k, reach, flat) in [(6, 33, None), (8, 29, None), (6, 80, None), (6, 2, None), (8, 33, Some(0))] {
        let (base, column) = (rows::<256>(8 * k, 1, flat), rows::<768>(k, 2, flat));
        let floor = floors(&base, &column, reach);
        let (mut first, mut closer, mut exact) = (0u64, 0u64, 0u64);
        for p in 0..4096 {
            let (part, at) = (&base[k * (p / 512)..k * (p / 512 + 1)], start(p % 512));
            let s = shift_score(part, &column, at, reach, u32::MAX);
            let c = closer_floor(part, &column, at, reach);
            assert!(floor[p] <= s && c <= s);
            (first, closer, exact) = (first + floor[p] as u64, closer + c as u64, exact + s as u64);
        }
        if (29..=33).contains(&reach) && flat.is_none() {
            assert!(100 * first > 85 * exact && 100 * closer > 93 * exact);
        }
    }
}

/// The first offset of least score, from the scores of all offsets in full.
fn plain_offset(t: &Table, hidden: u64, w: &[[u16; 256]]) -> u32 {
    let total = root(hidden * hidden + TAU as u64 * (1 << 26) / 12);
    let reach = ((total * 24 / 10 * 4096 + Q / 2) / Q) as u8;
    let (base, k) = (bases(t, w), w.len());
    let score = |p: usize| {
        shift_score(&base[k * (p / 512)..k * (p / 512 + 1)], &t.coarse, start(p % 512), reach, u32::MAX)
    };
    let scores: Vec<u32> = (0..4096).map(score).collect();
    lowest(&scores) as u32
}

/// The table of a dealt key, and the deviation that steering reads at its row.
fn table_of(kind: crate::Pieces, t: u16, n: u16) -> (Table, u64, mldsa::Matrix) {
    let row = crate::Row::find(kind, t, n).unwrap();
    let keys: Vec<Vec<u8>> = (0..n).map(|i| crate::enrol(&fixed("party", i.into()))).collect();
    let (record, _) = crate::dealer::deal(&row, &keys, &fixed("dealer", 0)).unwrap();
    let g = crate::Group::read(&record).unwrap();
    (g.steer, g.row.hidden, g.key.a)
}

#[test]
fn the_search_finds_the_offset_of_the_plain_search() {
    let mut cut = 0;
    for (kind, t, n) in [(crate::Pieces::Narrow, 5, 9), (crate::Pieces::Stock, 7, 10)] {
        let (table, hidden, a) = table_of(kind, t, n);
        for case in 0..6u64 {
            // Uniform values, then the image of a sampled vector, as a summed commitment is.
            let w: Vec<Poly> = if case < 3 {
                (0..K)
                    .map(|l| {
                        std::array::from_fn(|i| {
                            u32::from_le_bytes(fixed("w", 4096 * case + 256 * l as u64 + i as u64)) % mldsa::Q
                        })
                    })
                    .collect()
            } else {
                let mut y = crate::piece::zero();
                let shape = gauss::Shape::new((32 * 51_101_654, 1), (51_101_654, 1), L, K);
                assert!(shape.sample(
                    &crate::hash::nonce(&fixed("token", case), 0, shape.blocks()).0,
                    &mut y.0.one,
                    &mut y.0.two
                ));
                crate::piece::image(&a, &y.0).0.to_vec()
            };
            let phased = vec_phases(&w);
            let found = best_offset(&table, hidden, &phased);
            assert_eq!(found, plain_offset(&table, hidden, &phased), "{kind:?} {case}");
            cut += usize::from(found != 0);
        }
    }
    // The control: the offsets found are not all the first one.
    assert!(cut > 6);
}

#[test]
fn steer_returns_at_each_deviation() {
    let (table, hidden, _) = table_of(crate::Pieces::Stock, 3, 5);
    let w = vec![[7; 256]; K];
    let pick = |hidden: u64| steer(&table, hidden, &[1; 64], &w).is_some();
    assert!(pick(hidden) && pick(0) && pick((1 << 15) - 1));
    for wide in [1 << 15, 1 << 20, 1 << 32, u64::MAX] {
        assert!(!pick(wide), "{wide}");
    }
}
