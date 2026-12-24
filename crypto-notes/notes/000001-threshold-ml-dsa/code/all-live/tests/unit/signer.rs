//! Tests through Signer: the rows against the specification, the accept bits against a plain Accept of the
//! specification, the keys of pairs, the nonces of attempts, the pads of many attempts, and the moments of accepted
//! responses on a toy row.
use super::*;
use crate::accept::PAD_DRAW;
use crate::params::{FILTER, Pieces, RESERVE, Row};
use gauss::Shape;
use harness::seed::fixed;
use moments::{clipped, coefficients, hermite, mean, scale, seen, tilt, wide_row};
use num_bigint::{BigInt, Sign};

#[path = "moments.rs"]
mod moments;

/// All parties of a dealt key, loaded.
fn signers(kind: Pieces, t: u16, n: u16) -> Vec<Signer> {
    let row = Row::find(kind, t, n).unwrap();
    let seeds: Vec<[u8; 64]> = (0..n).map(|i| fixed("party", i.into())).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(crate::enrol).collect();
    let (record, parcels) = crate::dealer::deal(&row, &keys, &fixed("dealer", 0)).unwrap();
    (0..n).map(|i| Signer::load(&seeds[i as usize], i + 1, &record, &parcels[i as usize]).unwrap()).collect()
}

/// A signer with another row and another piece, for tests of the local test alone.
fn signer_on(row: Row, piece: Wiped<Pair>) -> Signer {
    let s = signers(Pieces::Narrow, 5, 9).remove(0);
    Signer { g: Group { row, ..s.g }, i: s.i, piece, keys: s.keys }
}

fn piece_of(row: &Row) -> Wiped<Pair> {
    piece::draw(row, &fixed("piece", 0), 1, 0)
}

fn digest(words: impl Iterator<Item = u64>) -> String {
    let bytes: Vec<u8> = words.flat_map(u64::to_le_bytes).collect();
    mldsa::Xof::labelled(b"all-live/test")
        .with(&bytes)
        .digest32()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// A row as the specification lists it: kind, T, N, V, bnd, bits, hid, K, m, the weights and dense, and a digest of
/// its table.
type Listed = (Pieces, u16, u16, u64, u64, u32, u64, usize, u64, [i32; 5], i32, &'static str);

#[rustfmt::skip]
const ROWS: [Listed; 9] = [
    (Pieces::Narrow, 5, 9, 51_101_654, 393, 10, 22_589, 8, 20, [1, 2, 5, 0, 0], 64, "2bf8208cc15fcb5c30280d6f132e9a83e2fb352e31c9d76e442fc2d1298df2b2"),
    (Pieces::Narrow, 7, 10, 48_613_225, 443, 10, 23_283, 17, 20, [1, 2, 2, 3, 6], 64, "3746330ac17d2bf1a3a8c08e2828c431cdfcd3d84098b245b1cc318088c51bf9"),
    (Pieces::Narrow, 11, 15, 36_278_017, 453, 11, 23_773, 63, 20, [1, 1, 4, 4, 0], 54, "4a88ac459e7883e8b9dde3855cfb94ae26446647c47b9d0cd8545cc2217b43ec"),
    (Pieces::Narrow, 13, 19, 29_393_764, 443, 11, 24_188, 106, 10, [1, 1, 4, 4, 0], 34, "eb4f4c42e98faf52e3a3c0a77bcb3cdfb29c6ec2be909fe8a13ac118acbede13"),
    (Pieces::Narrow, 17, 25, 23_337_092, 447, 11, 24_868, 374, 10, [1, 1, 2, 4, 0], 30, "587c1fbb409711831b52c4b3a0415cb22fad4b15ef0618c08e47cea7a0d723ae"),
    (Pieces::Stock, 3, 5, 96_523_268, 715, 10, 22_596, 13, 20, [0; 5], 0, "6139db626aaa9c769e4b71cf152458293a5ba792939e4d18181449c059238d8a"),
    (Pieces::Stock, 4, 7, 74_581_976, 798, 10, 23_691, 40, 20, [0; 5], 0, "3094fbeca70d1b4edff73e42ce26f748c3c271fac3a9bb840bf0f4f8729a4f3a"),
    (Pieces::Stock, 5, 9, 62_471_038, 863, 11, 23_976, 129, 20, [0; 5], 0, "e8adba1d2e3dc842fb1cfa655ab79b1aff03cdb544f660b81daf9507883b1319"),
    (Pieces::Stock, 7, 10, 59_559_441, 989, 11, 24_690, 805, 20, [0; 5], 0, "ca0995760dc1ae2623379d6830a4ef0e22d702cfa9f3f421adfc47215d655791"),
];

#[test]
fn each_row_has_the_numbers_of_the_specification() {
    assert_eq!((FILTER, RESERVE), (1250, 2 * 1183 * 1183));
    for (kind, t, n, v, bnd, bits, hid, attempts, m, weights, dense, table) in ROWS {
        let row = Row::find(kind, t, n).unwrap();
        let numbers =
            (row.variance, row.bound, row.bits, row.hidden, row.attempts, row.cells, row.weights, row.dense);
        assert_eq!(numbers, (v, bnd, bits, hid, attempts, m, weights, dense), "{kind:?} {t} of {n}");
        assert_eq!(
            (row.kind, row.t, row.n, row.name()),
            (kind, t, n, [1 + (kind == Pieces::Stock) as u8, t as u8, n as u8])
        );
        // The table: 20 m + 2 chances in units of 2^-63, whose last entry, from the edge 10 on, is 0.
        assert_eq!(row.table.len() as u64, 20 * m + 2);
        assert!(row.table.iter().all(|&e| e <= 1 << 63) && row.table[row.table.len() - 1] == 0);
        assert_eq!(digest(row.table.iter().copied()), table, "{kind:?} {t} of {n}");
    }
}

#[test]
fn each_table_matches_two_moments_and_the_clipped_rule_does_not() {
    for (kind, t, n, ..) in ROWS {
        let row = Row::find(kind, t, n).unwrap();
        let (matched, b, scale) = (coefficients(&row), row.bound as f64 / 1e4, scale(&row));
        let plain = |order: usize| mean(|x| tilt(b, scale, x) * hermite(x + b)[order]) / matched[0];
        assert!(matched[1].abs() < 1e-14 && matched[2].abs() < 1e-14, "{matched:?}");
        assert!(plain(1) > 5e-13 && plain(2) < -2e-12 && plain(3) > 50.0 * matched[3].abs(), "{matched:?}");
    }
}

/// v = c x over the integers, by the schoolbook product with X^256 = -1.
fn times(c: &Poly, x: &SignedPoly) -> Vec<i64> {
    let c: Vec<i64> =
        c.iter().map(|&a| if a > mldsa::Q / 2 { a as i64 - mldsa::Q as i64 } else { a as i64 }).collect();
    let mut out = vec![0i64; 256];
    for i in 0..256 {
        for j in 0..256 {
            let p = c[i] * x[j] as i64;
            if i + j < 256 { out[i + j] += p } else { out[i + j - 256] -= p }
        }
    }
    out
}

/// Accept of specification section 5 on unbounded integers: the nonce y, the challenge c, the three values of the pad
/// and the coin, for the piece x of the row.
fn plain_accept(
    row: &Row,
    x: &Pair,
    y: &(Vec<SignedPoly>, Vec<SignedPoly>),
    c: &Poly,
    g: [i32; 3],
    coin: u64,
) -> u8 {
    let (mut p, mut s) = (BigInt::from(0), BigInt::from(0));
    for (weight, xs, ys) in [(1, &x.one, &y.0), (32, &x.two, &y.1)] {
        for l in 0..xs.len() {
            let v = times(c, &xs[l]);
            for i in 0..256 {
                p += BigInt::from(weight * v[i] * ys[l][i] as i64);
                s += BigInt::from(weight * v[i] * v[i]);
            }
        }
    }
    let abs = |x: &BigInt| if x.sign() == Sign::Minus { -x } else { x.clone() };
    let (z, bnd, m) = (BigInt::from(32 * row.variance), BigInt::from(row.bound), BigInt::from(row.cells));
    let pad = BigInt::from(g[0]) + BigInt::from(g[1]) * (1i64 << 14) + BigInt::from(g[2]) * (1i64 << 28);
    let left = &pad * abs(&pad) * &m * &m * &z * (&bnd * &bnd * &z - BigInt::from(100_000_000) * &s);
    let weight = BigInt::from(1u128 << 31) + BigInt::from(1u128 << 59) + BigInt::from(1u128 << 87);
    let gap = |j: u64| (BigInt::from(j) - BigInt::from(10) * &m) * &bnd * &z - BigInt::from(10_000) * &m * &p;
    let cell = (0..=20 * row.cells).filter(|&j| left >= &weight * gap(j) * abs(&gap(j))).count();
    u8::from((coin >> 1) < row.table[cell])
}

/// Flags runs sessions at a row, and compares party 1's accept bits with plain_accept on the same inputs. It gives the
/// attempts tested and the bits that are 1.
fn compare_bits(kind: Pieces, t: u16, n: u16, runs: u64) -> (usize, usize) {
    let parties = signers(kind, t, n);
    let (g, row) = (&parties[0].g, &parties[0].g.row);
    let shape = Shape::new((1 << 31, 1), (1, 1), L, K);
    let (mut tested, mut ones) = (0, 0);
    for run in 0..runs {
        let (states, values): (Vec<_>, Vec<_>) =
            parties.iter().map(|p| p.commit(&fixed("plain", 100 * run + u64::from(p.i))).unwrap()).unzip();
        let token = *states[0].token.0;
        let nonces: Vec<_> = states[0].nonces.iter().map(|y| (y.0.one.clone(), y.0.two.clone())).collect();
        let mut session = crate::coordinator::Session::committed(g, &values).unwrap();
        let request = session.reveal(g, b"", b"m").unwrap();
        let reveal = |(p, c): (&Signer, Committed)| p.reveal(c, &request, b"", b"m").unwrap();
        let (states, seeds): (Vec<_>, Vec<_>) = parties.iter().zip(states).map(reveal).unzip();
        let request = session.revealed(g, &seeds).unwrap();
        let (f, reply) = parties[0].flag(states.into_iter().next().unwrap(), &request).unwrap();
        // The values of the pads: the first parts of Sample(2^31, 1) on draw 0, 1, .., one after the other.
        let mut values = Vec::new();
        for d in 0..(3 * row.attempts).div_ceil(1280) {
            let (mut one, mut two) = (vec![[0; 256]; L], vec![[0; 256]; K]);
            assert!(shape.sample(
                &hash::pad(&token, &f.label, d as u16, shape.blocks()).0,
                &mut one,
                &mut two
            ));
            values.extend(one.iter().flatten().copied());
        }
        let coins = hash::coins(&token, &f.label, 8 * row.attempts);
        for k in 0..row.attempts {
            let want = match &f.picks[k] {
                Some(pick) => {
                    let coin = u64::from_le_bytes(coins.0[8 * k..8 * k + 8].try_into().unwrap());
                    let g = [values[3 * k], values[3 * k + 1], values[3 * k + 2]];
                    plain_accept(row, &parties[0].piece.0, &nonces[k], &pick.c, g, coin)
                }
                None => 0,
            };
            assert_eq!(f.bits.0[k], want, "run {run}, attempt {k}");
            tested += usize::from(f.picks[k].is_some());
            ones += usize::from(want);
        }
        assert_eq!(reply, pack::put_bits(&f.bits.0));
    }
    (tested, ones)
}

#[test]
fn the_accept_bits_are_those_of_the_specification() {
    // A sign or a pad that is wrong moves a bit in a few attempts of a hundred, so the runs hold some 900 attempts, and
    // the stock row has two draws of pads.
    for (kind, t, n, runs) in [(Pieces::Narrow, 5, 9, 12), (Pieces::Stock, 7, 10, 1)] {
        let (tested, ones) = compare_bits(kind, t, n, runs);
        // The control: the bits are not all equal.
        assert!(tested > 60 && ones > 20 && ones < tested, "{kind:?}: {tested} {ones}");
    }
}

#[test]
fn the_keys_of_a_pair_agree_and_all_others_differ() {
    let parties = signers(Pieces::Stock, 3, 5);
    let mut seen = std::collections::HashSet::new();
    for i in 1..6u16 {
        for j in i..6u16 {
            let key = parties[usize::from(i - 1)].key(j);
            assert_eq!(key, parties[usize::from(j - 1)].key(i));
            assert!(seen.insert(key.to_vec()), "{i} {j}");
        }
    }
    assert_eq!(seen.len(), 15);
}

#[test]
fn a_session_draws_from_the_lasting_key_and_pads_each_attempt_anew() {
    let mut s = signers(Pieces::Stock, 3, 5).remove(1);
    let fresh = fixed("fresh", 0);
    let token = |s: &Signer| *s.commit(&fresh).unwrap().0.token.0;
    let first = token(&s);
    // The control: the key of a pair plays no part. Party 2 keeps its lasting key at the second place.
    s.keys.0[0] ^= 1;
    assert_eq!(token(&s), first);
    s.keys.0[32] ^= 1;
    assert_ne!(token(&s), first);
    let pad = |k| hash::commit_pad(&s.g.gid, s.i, &[0; 48], k, 64).0.to_vec();
    assert!(pad(0) == pad(0) && pad(0) != pad(1) && pad(0) != pad(256));
}

#[test]
fn the_nonces_of_attempts_differ_and_have_the_variances_of_the_row() {
    for (kind, t, n) in [(Pieces::Narrow, 5, 9), (Pieces::Stock, 3, 5)] {
        let parties = signers(kind, t, n);
        let (c, _) = parties[0].commit(&fixed("variance", 0)).unwrap();
        let v = parties[0].g.row.variance as f64;
        let (mut sums, mut counts) = ([0f64; 2], [0f64; 2]);
        for k in 0..c.nonces.len() {
            for m in 0..k {
                assert!(c.nonces[k].0.one != c.nonces[m].0.one && c.nonces[k].0.two != c.nonces[m].0.two);
            }
            for (part, values) in [(0, &c.nonces[k].0.one), (1, &c.nonces[k].0.two)] {
                for x in values.iter().flatten() {
                    sums[part] += (*x as f64).powi(2);
                    counts[part] += 1.0;
                }
            }
        }
        let ratios = [sums[0] / counts[0] / (32.0 * v), sums[1] / counts[1] / v];
        // With 10,240 values or more in each part, a ratio lies within 0.05 of 1 unless the variance is off.
        assert!(ratios.iter().all(|r| (r - 1.0).abs() < 0.05), "{kind:?} {ratios:?}");
    }
}

#[test]
fn the_pads_of_many_attempts_take_draws_of_their_own() {
    let s = signers(Pieces::Stock, 7, 10).remove(0);
    let (pads, good) = s.pads(&fixed("token", 0), &fixed("label", 0));
    // 805 attempts need 2,415 values, so two draws of 1,280.
    assert!(good && pads.0.len() == 2 * L);
    assert!(pads.0[..L] != pads.0[L..]);
    let words = pads.0.iter().flatten().map(|&x| x as u32 as u64);
    assert_eq!(digest(words), "f0f05233bb62033f2d3e21908ece863f44cfcb99070a094f52ab0177b30d129e");
}

#[test]
fn accepted_responses_have_matched_moments() {
    let (row, draws) = (wide_row(), 60_000);
    let plain = clipped(&row);
    let nonce = Shape::new((32 * row.variance, 1), (row.variance, 1), L, K);
    let pads = Shape::new((PAD_DRAW, 1), (1, 1), L, K);
    // Each rule is a signer whose row has the toy table or the clipped one, with one piece.
    let (signer, clipped_signer) =
        (signer_on(row.clone(), piece_of(&row)), signer_on(plain.clone(), piece_of(&row)));
    let x = piece_of(&row);
    let (mut y, mut g, token) = (piece::zero(), piece::zero(), fixed("token", 0));
    let mut kept: [Vec<f64>; 4] = Default::default();
    let mut made = 0;
    for k in 0..draws {
        let c = mldsa::sample::challenge(mldsa::Set::MlDsa65, &fixed::<48>("challenge", k));
        if k % 400 == 0 {
            let blocks = hash::pad(&token, &token, (k / 400) as u16, pads.blocks());
            assert!(pads.sample(&blocks.0, &mut g.0.one, &mut g.0.two));
        }
        if !steer::admissible(&c) {
            continue;
        }
        assert!(nonce.sample(&hash::nonce(&token, k as u16, nonce.blocks()).0, &mut y.0.one, &mut y.0.two));
        let v = piece::shift(&c, &x.0);
        let (p, s) = (accept::weighed(&y.0, &v.0), accept::weighed(&v.0, &v.0));
        let draw = |e: usize| g.0.one[(3 * (k as usize % 400) + e) / 256][(3 * (k as usize % 400) + e) % 256];
        let (noise, coin) = (accept::pad(draw(0), draw(1), draw(2)), fixed::<32>("coin", k));
        let score = (p + s) as f64 / (s as f64 * 32.0 * row.variance as f64).sqrt();
        let bits = [
            signer.test(&y.0, &c, noise, &coin[..8]),
            clipped_signer.test(&y.0, &c, noise, &coin[..8]),
            signer.test(&y.0, &c, 0, &coin[..8]),
            1,
        ];
        for rule in 0..4 {
            if bits[rule] == 1 {
                kept[rule].push(score);
            }
        }
        made += 1;
    }
    let [matched, plain, unpadded, all] = kept.map(|x| seen(made, &x));
    // About 42,000 draws and 20,000 accepted: the errors are 0.0024 on a rate, 0.007 on a mean and 0.016 on sums.
    let rate = coefficients(&row)[0];
    assert!((matched.rate - rate).abs() < 0.008 && (plain.rate - rate).abs() < 0.008);
    assert!(matched.alone[1].abs() < 0.022 && matched.alone[2].abs() < 0.022);
    assert!(matched.five[1].abs() < 0.05 && matched.five[2].abs() < 0.05);
    // The controls: the clipped rule leaves the mean and the variance off, and sums make its mean worse.
    assert!(plain.alone[1] > 0.025 && plain.alone[2] < -0.025 && plain.five[1] > 0.06);
    // With no test the mean is the whole shift. With no pad the errors of both moments sum past 0.04.
    assert!(all.alone[1] > 0.4 && unpadded.alone[1].abs() + unpadded.alone[2].abs() > 0.04);
    // The matched rule pays at order 3, which a sum damps.
    assert!(matched.alone[3] > 0.09 && matched.five[3] < matched.alone[3] * 0.75);
}

#[test]
fn each_commitment_lies_under_the_pad_of_its_attempt() {
    let s = signers(Pieces::Narrow, 5, 9).remove(0);
    let (c, out) = s.commit(&fixed("fresh", 0)).unwrap();
    let row = &s.g.row;
    let cells = pack::take(&out[64..], row.bits, K * row.attempts);
    for k in 0..row.attempts {
        let mut w = piece::image(&s.g.key.a, &c.nonces[k].0);
        w.0.iter_mut().for_each(|p| padded::high(row.bits, p));
        let pad = hash::commit_pad(&s.g.gid, s.i, &c.seed.0[..], k as u16, row.padded_len());
        let mut want = pack::take(&pad.0, row.bits, K);
        padded::add(&w.0, row.bits, &mut want);
        assert!(want[..] == cells[K * k..K * (k + 1)], "attempt {k}");
    }
}
