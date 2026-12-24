use super::*;
use crate::params::LEAF;
use crate::params::SIZES;
use crate::stream;
use glaze::draw::Draw;
use num_bigint::BigInt;

/// The seeds of all signers of a set, from one seed for each set of f places.
fn deal(set: &[usize], f: usize) -> Vec<Seeds> {
    let seed = |u: u32| Draw::new("pingo/test", &[&u.to_le_bytes()]).key();
    (0..set.len())
        .map(|me| Seeds::new(set, f, me, sets(set.len(), f, me).into_iter().map(seed).collect()).unwrap())
        .collect()
}

/// The value at x of the polynomial through the points of the first f + 1 places.
fn at(points: &[Fe], f: usize, x: usize) -> Fe {
    let mut out = Fe::ZERO;
    for j in 0..=f {
        let mut term = points[j];
        for l in (0..=f).filter(|&l| l != j) {
            term = term * Fe::signed(x as i128 - l as i128 - 1) * Fe::signed(j as i128 - l as i128).inverse();
        }
        out = out + term;
    }
    out
}

/// The value at 0, if all points lie on one polynomial of degree f.
fn opened(points: &[Fe], f: usize) -> Option<Fe> {
    (f + 1..points.len()).all(|j| at(points, f, j + 1) == points[j]).then(|| at(points, f, 0))
}

/// n bits of a byte string from a bit on.
fn bits(b: &[u8], from: usize, n: usize) -> BigInt {
    (0..n).map(|i| BigInt::from((b[(from + i) / 8] >> ((from + i) % 8)) & 1) << i).sum()
}

/// The pieces of one stream, read bit by bit as the layout says.
fn pieces(b: &[u8], sizes: &[u8], fields: usize) -> Vec<BigInt> {
    let (mut out, mut bit) = (Vec::new(), 0);
    for &m in sizes {
        let w = m as usize + 43;
        let ones: BigInt = (0..32).map(|i| bits(b, bit + i, 1)).sum();
        out.push(((ones - 17) << w) + bits(b, bit + 32, w) + bits(b, bit + 32 + w, w) + 1);
        bit += 32 + 2 * w;
    }
    out.extend((0..fields).map(|i| bits(b, 64 * bit.div_ceil(64) + 256 * i, 255)));
    out
}

fn element(x: &BigInt) -> Fe {
    let p: BigInt = (BigInt::from(1) << 255) - 19;
    let mut b = (((x % &p) + &p) % &p).to_bytes_le().1;
    b.resize(32, 0);
    Fe::decode(&b.try_into().unwrap()).unwrap()
}

/// phi_U at the point of place j.
fn phi(u: u32, j: usize) -> Fe {
    (0..32usize)
        .filter(|p| (u >> p) & 1 == 1)
        .fold(Fe::ONE, |w, p| w * Fe::signed(p as i128 - j as i128) * Fe::small(p as u64 + 1).inverse())
}

fn stream_of(s: &Seeds, i: usize, label: &str, input: &[u8], len: usize) -> Vec<u8> {
    let mut b = vec![0; len];
    stream::one(label, &s.seeds[i], s.groups[i], input).squeeze(&mut b);
    b
}

/// Values and points by the definition, over the held sets without the places of a mask.
fn plain(
    s: &Seeds,
    without: u32,
    label: &str,
    input: &[u8],
    sizes: &[u8],
    n: usize,
) -> (Vec<BigInt>, Vec<Fe>) {
    let (mut values, mut points) = (vec![BigInt::from(0); sizes.len() + n], vec![Fe::ZERO; sizes.len() + n]);
    for i in (0..s.sets.len()).filter(|&i| s.sets[i] & without == 0) {
        let b = stream_of(s, i, label, input, 8 * extent(sizes, n).0);
        for (e, x) in pieces(&b, sizes, n).iter().enumerate() {
            values[e] += x;
            points[e] = points[e] + phi(s.sets[i], s.me) * element(x);
        }
    }
    (values, points)
}

const GROUPS: [(&[usize], usize); 4] =
    [(&[0, 1, 2], 1), (&[0, 2, 3, 5, 6], 2), (&[1, 2, 3, 4, 6, 9], 2), (&[0, 1, 2, 4, 6, 8, 9], 3)];
const MIXED: [u8; 9] = [9, 0, 15, 16, 63, 31, 22, 57, 1];

#[test]
fn masks_follow_the_definition_and_lie_on_one_polynomial() {
    for (set, f) in GROUPS {
        let all = deal(set, f);
        for (sizes, n) in [
            (&MIXED[..], 3),
            (&SIZES[LEAF..], 19),
            (&SIZES[LEAF - 26..LEAF], 0),
            (&[9u8; 8][..], 1),
            (&[][..], 1),
        ] {
            for owner in 0..set.len() {
                let known = all[owner].known("pingo/test", b"input", sizes, n);
                let (values, own) = plain(&all[owner], 0, "pingo/test", b"input", sizes, n);
                let points: Vec<Points> =
                    all.iter().map(|s| s.points(owner, "pingo/test", b"input", sizes, n)).collect();
                let of = |p: &Points, e: usize| {
                    if e < sizes.len() { p.ints[e] } else { p.fields[e - sizes.len()] }
                };
                let other = (owner + 1) % set.len();
                let theirs = plain(&all[other], 1 << owner, "pingo/test", b"input", sizes, n).1;
                for e in 0..sizes.len() + n {
                    if e < sizes.len() {
                        assert_eq!(BigInt::from(known.ints[e]), values[e]);
                    } else {
                        assert_eq!(known.fields[e - sizes.len()], element(&values[e]));
                    }
                    assert_eq!((of(&known.points, e), of(&points[owner], e)), (own[e], own[e]));
                    assert_eq!(of(&points[other], e), theirs[e]);
                    let mut column: Vec<Fe> = points.iter().map(|p| of(p, e)).collect();
                    assert_eq!(opened(&column, f), Some(element(&values[e])));
                    column[f] = column[f] + Fe::ONE;
                    assert_eq!(opened(&column, f), None);
                }
            }
        }
    }
}

#[test]
fn label_input_and_group_change_a_mask() {
    let one = |set: &[usize], label, input| deal(set, 1)[0].known(label, input, &[9], 0).ints[0];
    let base = one(&[0, 1, 2], "pingo/test", b"a");
    assert_eq!(base, one(&[0, 1, 2], "pingo/test", b"a"));
    assert_ne!(base, one(&[0, 1, 2], "pingo/tesu", b"a"));
    assert_ne!(base, one(&[0, 1, 2], "pingo/test", b"b"));
    assert_ne!(base, one(&[0, 1, 3], "pingo/test", b"a"));
}

#[test]
fn common_values_keys_and_blinds_lie_on_one_polynomial() {
    for (set, f) in GROUPS {
        let (all, t) = (deal(set, f), set.len());
        let toss: Vec<Fe> = all.iter().map(|s| s.common("pingo/test", &[3; 64])).collect();
        assert_eq!(toss[1], plain(&all[1], 0, "pingo/test", &[3; 64], &[], 1).1[0]);
        assert!(opened(&toss, f).is_some() && opened(&toss, f - 1).is_none());
        let keepers: Vec<usize> = (0..=f).map(|a| (t - 1 + a) % t).collect();
        let locks: Vec<Locks> = all.iter().map(|s| s.locks(&[5; 64], &keepers)).collect();
        let mut seen = Vec::new();
        for (i, &keeper) in keepers.iter().enumerate() {
            let key = opened(&locks.iter().map(|l| l.keys[i]).collect::<Vec<_>>(), f);
            let blind = opened(&locks.iter().map(|l| l.blinds[i]).collect::<Vec<_>>(), f);
            assert!(key.is_some() && key == locks[keeper].own);
            for s in &all {
                assert_eq!(locks[s.me].keys[i], plain(s, 1 << keeper, KEY, &[5; 64], &[], f + 1).1[i]);
                assert_eq!(locks[s.me].blinds[i], plain(s, 0, BLIND, &[5; 64], &[], f + 1).1[i]);
            }
            seen.extend([key.unwrap(), blind.unwrap()]);
        }
        assert!((0..seen.len()).all(|i| !seen[..i].contains(&seen[i])));
        assert!((0..t).all(|p| locks[p].own.is_some() == keepers.contains(&p)));
    }
}

#[test]
fn bits_follow_the_definition_and_lie_on_one_polynomial() {
    for (set, f) in GROUPS {
        let (all, t) = (deal(set, f), set.len());
        for (active, attempts) in [(f + 1, 3), (t, 40)] {
            let actives: Vec<usize> = (0..active).map(|a| (2 + a) % t).collect();
            for k in [0, attempts / 2, attempts - 1] {
                let points: Vec<_> = all.iter().map(|s| s.bit_points(&[7; 66], &actives, k)).collect();
                for (a, &place) in actives.iter().enumerate() {
                    let s = &all[place];
                    let sums = s.bit_sums(&[7; 66], active, a, attempts)[k];
                    for l in 0..SCORE_BITS {
                        let bit = 16 * (k * active + a) + l;
                        let each =
                            (0..s.sets.len()).map(|i| stream_of(s, i, BIT, &[7; 66], 2 * active * attempts));
                        assert_eq!(BigInt::from(sums[l]), each.map(|b| bits(&b, bit, 1)).sum());
                        let column: Vec<Fe> = points.iter().map(|p| p[a][l]).collect();
                        assert_eq!(opened(&column, f), Some(Fe::small(sums[l] as u64)));
                    }
                }
            }
        }
    }
}

/// With two signers and f = 1 a mask is one piece.
#[test]
fn pieces_have_their_range_and_moments() {
    let s = &deal(&[0, 1], 1)[0];
    for m in [0u8, 15, 16, 63] {
        let step = 2f64.powi(m as i32 + 43);
        let x: Vec<f64> =
            s.known("pingo/test", &[m], &[m; 40000], 0).ints.iter().map(|&x| x as f64 / step).collect();
        let moment = |k| x.iter().map(|v| v.powi(k)).sum::<f64>() / x.len() as f64;
        let want = 8.0 + 1.0 / 6.0;
        assert!(
            moment(1).abs() < 0.06 && (moment(2) / want - 1.0).abs() < 0.03,
            "{} {}",
            moment(1),
            moment(2)
        );
        // Within a step the pieces spread evenly.
        let low = x.iter().filter(|v| v.rem_euclid(1.0) < 0.5).count() as f64 / x.len() as f64;
        assert!((low - 0.5).abs() < 0.01 && x.iter().all(|v| v.abs() < 17.0));
    }
}

/// At T = 17 each piece takes the end of its range that has the sign of its weight, or the other end.
#[test]
fn sums_are_exact_at_the_ends() {
    let set: Vec<usize> = (0..17).collect();
    let sizes = [0u8, 9, 15, 16, 57, 63];
    let words = extent(&sizes, 1).0;
    let ends = [pieces(&vec![0; 8 * words], &sizes, 1), pieces(&vec![0xff; 8 * words], &sizes, 1)];
    for (e, &m) in sizes.iter().enumerate() {
        let step = BigInt::from(1) << (m as usize + 43);
        assert_eq!((&ends[0][e], &ends[1][e]), (&(1 - 17 * &step), &(17 * &step - 1)));
    }
    let mut widest = 0;
    for me in 0..17 {
        let s = Seeds::new(&set, 8, me, vec![[0; 32]; 12870]).unwrap();
        widest = widest.max(s.weights.iter().map(|w| w.unsigned_abs() as u128).sum::<u128>());
        for i in [0, 77, 12869] {
            assert_eq!(Fe::signed(s.weights[i] as i128) * s.unscale, phi(s.sets[i], me));
        }
        for flip in [false, true] {
            let (mut sums, mut room) = (Sums::new(extent(&sizes, 1).1), Words(vec![[0; LANES]; words + 1]));
            let mut total = [0i128; 2];
            for batch in s.batches(0) {
                for l in 0..LANES {
                    let up = (batch.weights[l] > 0) != flip;
                    room.0.iter_mut().for_each(|w| w[l] = if up { u64::MAX } else { 0 });
                    total[up as usize] += batch.weights[l] as i128;
                }
                sums.cut(&room.0, &sizes, 1, 0);
                sums.weigh(0, extent(&sizes, 1).1, &batch.weights);
            }
            let points = s.points_of(&sums, &sizes, 1);
            for e in 0..=sizes.len() {
                let want = element(&(&ends[0][e] * total[0] + &ends[1][e] * total[1])) * s.unscale;
                assert_eq!(if e < sizes.len() { points.ints[e] } else { points.fields[0] }, want);
            }
        }
    }
    assert_eq!(widest >> 63, 1, "the weights of the last place sum to 2^63.3");
}

#[test]
fn other_counts_of_seeds_are_refused() {
    assert!(Seeds::new(&[0, 1, 2], 1, 0, vec![[0; 32]; 2]).is_some());
    assert!(Seeds::new(&[0, 1, 2], 1, 0, vec![[0; 32]; 3]).is_none());
    assert!(Seeds::new(&[0, 1, 2], 1, 3, vec![[0; 32]; 3]).is_none());
}
