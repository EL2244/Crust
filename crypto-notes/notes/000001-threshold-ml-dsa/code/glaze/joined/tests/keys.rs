//! Lists, deals, entries and the widened nonce.
#[allow(dead_code)]
mod common;
#[path = "../../core/tests/common/reals.rs"]
mod reals;

use common::keys::Listed;
use common::keys::REDUCED;
use glaze::draw::Draw;
use glaze::key::Rest;
use glaze::ring;
use glaze_joined::keys;
use glaze_joined::keys::Dealing;
use glaze_joined::keys::Entry;
use glaze_joined::keys::List;
use glaze_joined::keys::Load;
use glaze_joined::rows;
use glaze_joined::rows::Row;

#[test]
fn lists_hold_rows_of_one_class_and_sets_of_their_sizes() {
    assert!(List::new(&[203, 205], &[(1 << 17) - 1, (1 << 25) - 1]).is_some());
    assert!(List::new(&[203, 205], &[]).is_some());
    for (numbers, sets) in [
        (&[][..], &[][..]),
        (&[205, 203], &[]),
        (&[203, 203], &[]),
        (&[203, 213], &[]),
        (&[203, 221], &[]),
        (&[202, 203], &[]),
        (&[26], &[]),
        (&[203], &[(1 << 18) - 1]),
        (&[203], &[((1 << 17) - 1) << 9]),
        (&[203], &[(1 << 18) - 2, (1 << 17) - 1]),
        // A fault before the last place.
        (&[203, 204, 205], &[]),
        (&[203, 213], &[(1 << 17) - 1]),
        (&[203], &[(1 << 16) - 1, (1 << 17) - 1]),
    ] {
        assert!(List::new(numbers, sets).is_none(), "{numbers:?} {sets:?}");
    }
    let seed = |numbers: &[u8], sets: &[u32]| {
        let mut out = [0; 64];
        List::new(numbers, sets).unwrap().seed(&[1; 32], &mut out);
        out
    };
    assert!(
        seed(&[203], &[]) != seed(&[203, 205], &[]) && seed(&[203], &[]) != seed(&[203], &[(1 << 17) - 1])
    );
    let (list, set) = (List::new(&[203], &[]).unwrap(), (0..17).collect::<Vec<usize>>());
    assert!(list.serves(&rows::row(203).unwrap(), &set) && !list.serves(&rows::row(221).unwrap(), &set));
}

#[test]
fn entries_load_unchanged_and_only_so() {
    let key = Listed::passing(&[207], 2, 1);
    let g = glaze::session::key_name(&key.public());
    let load = |change: &dyn Fn(&mut Entry)| {
        let mut e = key.entries(207).unwrap().swap_remove(1);
        change(&mut e);
        keys::load(&g, &key.list, e).err()
    };
    assert_eq!(load(&|_| {}), None);
    assert_eq!(load(&|e| e.share[3][5] += 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.rest[3][5] += 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.kappa[7] += 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.pairs[0][0] ^= 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.pairs[1][0] ^= 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.id = 2), Some(Load::Damaged));
    assert_eq!(load(&|e| e.digest[63] ^= 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.digest[0] ^= 1), Some(Load::Damaged));
    assert_eq!(load(&|e| e.digest[..2].iter_mut().for_each(|x| *x ^= 1)), Some(Load::Damaged));
    // With no digest, two equal changes of the share or of kappa do not cancel.
    let checked = |change: &dyn Fn(&mut Entry)| {
        let mut e = key.entries(207).unwrap().swap_remove(1);
        change(&mut e);
        keys::checked(&g, &key.list, e).err()
    };
    assert_eq!(checked(&|_| {}), None);
    assert_eq!(checked(&|e| e.share[3][..2].iter_mut().for_each(|x| *x ^= 1)), Some(Load::Faulty));
    assert_eq!(checked(&|e| e.kappa[5..7].iter_mut().for_each(|x| *x ^= 1)), Some(Load::Faulty));
    assert_eq!(load(&|e| e.row = 206), Some(Load::Unlisted));
    assert_eq!(load(&|e| e.scale = 2), Some(Load::Unlisted));
    assert_eq!(load(&|e| e.id = 5), Some(Load::Unlisted));
    assert_eq!(load(&|e| e.set.swap(0, 1)), Some(Load::Unlisted));
    assert_eq!(load(&|e| e.pairs.truncate(4)), Some(Load::Unlisted));
    let e = key.entries(207).unwrap().swap_remove(1);
    assert_eq!(keys::load(&[0; 64], &key.list, e).err(), Some(Load::Damaged));
}

#[test]
fn a_dealer_refuses_members_that_do_not_fit() {
    type Change<'a> = &'a dyn Fn(&mut Vec<glaze::dealer::Member>);
    let deal = |change: Change| {
        let mut key = Listed::passing(&[207], 2, 1);
        change(&mut key.members[0]);
        keys::entries(&key.list, 207, &key.public(), None, &key.members[0]).err()
    };
    assert_eq!(deal(&|_| {}), None);
    let changes: [Change; 6] = [
        &|m| m[0].share[0][0] += 1,
        &|m| m[0].rest[0][0] += 1,
        &|m| m[0].pairs[0] = [0; 32],
        &|m| m[0].pairs[0] = m[0].pairs[1],
        &|m| m.swap(0, 1),
        &|m| drop(m.pop()),
    ];
    for change in changes {
        assert_eq!(deal(change), Some(Dealing::Unsupported));
    }
    assert!(keys::deal(&List::new(&[201], &[]).unwrap(), &[1; 32]).is_err());
}

#[test]
fn a_deal_refuses_bytes_that_are_all_zero() {
    let list = List::new(&[207], &[]).unwrap();
    assert!(keys::deal_on_zeros(&list).is_ok());
    assert_eq!(keys::deal(&list, &[0; 32]).err(), Some(Dealing::Unsupported));
    for at in [0, 31] {
        let one = |x: u8| core::array::from_fn(|i| if i == at { x } else { 0 });
        assert!((1..9).any(|x| keys::deal(&list, &one(x)).is_ok()));
    }
}

#[test]
fn keys_serve_their_group_and_hedge_their_calls() {
    let key = Listed::passing(&[201], 3, 4).under_reduced();
    let group = key.group(201, REDUCED, key.assumed(201, REDUCED)).expect("a group at 7 of 10");
    let (mine, (other, theirs)) = (key.keys(201), common::keys::quick(207, 4, 1));
    assert!(mine.iter().all(|k| k.serves(&group) && !k.serves(&other)) && !theirs[0].serves(&group));
    let bytes = |k: usize, step, request: &[u8], fresh: &[u8]| mine[k].hedge(step, request, fresh);
    let first = bytes(0, 1, b"r", b"f");
    assert!(first == bytes(0, 1, b"r", b"f"));
    let others =
        [bytes(1, 1, b"r", b"f"), bytes(0, 2, b"r", b"f"), bytes(0, 1, b"s", b"f"), bytes(0, 1, b"r", b"g")];
    assert!(others.iter().all(|x| *x != first));
    let mut changed = key.keys(201).swap_remove(0);
    changed.pairs[0][31] ^= 1;
    assert!(changed.hedge(1, b"r", b"f") != first);
}

/// The values of a self-adjoint element at the roots.
fn values(a: &[i128; 256], bits: i32) -> [f64; 256] {
    reals::values(&a.map(|x| x as f64 / 2f64.powi(bits))).0
}

/// The check gives (1 + t) Gamma / kappa^2 <= 1 - omega^2 and the two bounds on B^2, the centre is (1 + t) x g / kappa,
/// and M Sigma_0 M^T is Sigma_0 - (1 + t) x x* / kappa^2, all at three widths. A large widening shows each factor.
#[test]
fn the_widening_enters_check_centre_and_covariance() {
    let base = rows::row(207).unwrap();
    let key = Listed::passing(&[207], 5, 1);
    for row in [base, Row { m1: 1000, b5: base.b5 + 40, ..base }] {
        let f = rows::follows(&row);
        let (t, s) = (2.0 * f.half_t as f64 / 2f64.powi(96), f.score.scale as f64 / 2f64.powi(64));
        let x = key.members[0][0].rest.clone();
        let tested = keys::tested(&row, Rest { x: x.clone(), scale: 1 }).expect("passes");
        if row.m1 == base.m1 {
            assert!(key.keys(207)[0].tested.inverse == tested.inverse);
        }
        let v = glaze::key::three_variances(&f.score).map(|(a, b)| a as f64 / b as f64);
        assert!(v[1] > 2.0 * v[2]);
        let mut gamma = [0f64; 256];
        for (j, p) in x.iter().enumerate() {
            let (re, im) = reals::values(&p.map(|c| c as f64));
            let variance = v[if j < 7 { 0 } else { 1 + (j > 7) as usize }];
            (0..256).for_each(|z| gamma[z] += (re[z] * re[z] + im[z] * im[z]) / variance);
        }
        let kappa = reals::values(&tested.kappa.map(|c| c as f64 / s)).0;
        let omega2 = (1200.0 * 1200.0 / v[2]).max(32.0 * 941.0 * 941.0 / v[0]);
        let most = (0..256).map(|z| (1.0 + t) * gamma[z] / kappa[z].powi(2)).fold(0.0, f64::max);
        assert!(most <= 1.0 - omega2 && most > (1.0 - omega2) * 0.998, "{most}");
        let spread = |a: &[f64; 256]| {
            let mean = a.iter().sum::<f64>() / 256.0;
            60.0 * mean + 54.9 * (a.iter().map(|y| (y - mean).powi(2)).sum::<f64>() / 256.0).sqrt()
        };
        let (b2, d2) = ((f.numbers.b as f64 / s).powi(2), (row.d0 as f64 / 1e4).powi(2));
        assert!(spread(&kappa.map(|y| y * y)) <= b2 && (1.0 + t) * spread(&gamma) <= b2 - d2);
        let (inverse, phi) = (values(&tested.inverse, 96), values(&tested.phi, 96));
        for z in 0..256 {
            let shrink = 1.0 - (1.0 + t) * gamma[z] / kappa[z].powi(2);
            assert!((inverse[z] * kappa[z] / (1.0 + t) - 1.0).abs() < 1e-9);
            assert!(((1.0 - phi[z] * gamma[z]).powi(2) / shrink - 1.0).abs() < 1e-7);
            // Controls: neither value is that of Glaze's nonce.
            assert!((inverse[z] * kappa[z] - 1.0).abs() > t / 2.0);
            assert!(
                ((1.0 - phi[z] * gamma[z]).powi(2) - shrink - t * gamma[z] / kappa[z].powi(2)).abs() > 1e-6
            );
        }
        // The centre for n_0 = 0, against the formula at the roots.
        let mut d = Draw::new("glaze-joined/test", &[b"centre"]);
        let g = glaze::normal::vector_wide(&mut d, 256);
        let centre = glaze::nonce::centres(&tested, &g, &vec![[0; 256]; 15]);
        let (gr, gi) = reals::values(&core::array::from_fn(|i| g[i] as f64 / 2f64.powi(80)));
        let (xr, xi) = reals::values(&x[8].map(|c| c as f64));
        let (cr, _) = reals::values(&centre[8].map(|c| c as f64 / 2f64.powi(64)));
        for z in 0..256 {
            let want = (1.0 + t) * (xr[z] * gr[z] - xi[z] * gi[z]) / kappa[z];
            assert!((cr[z] - want).abs() < 1e-8 * (1.0 + want.abs()), "{z}");
        }
    }
}

/// A rest that passes with little room fails once D_0 or the widening grows, or B shrinks.
#[test]
fn the_check_reads_d0_the_widening_and_b() {
    let (base, key) = (rows::row(207).unwrap(), Listed::passing(&[207], 6, 1));
    let passes = |row: &Row| {
        let rest = Rest { x: key.members[0][0].rest.clone(), scale: 1 };
        glaze::key::design(&row.core, &rows::follows(row).check, &rest).is_ok()
    };
    let least = (0..base.b5).rev().find(|&b5| !passes(&Row { b5, ..base })).unwrap() + 1;
    let edge = Row { b5: least, ..base };
    assert!(
        passes(&edge) && !passes(&Row { m1: edge.m1 + 600, ..edge }) && !passes(&Row { d0: 260, ..edge })
    );
}

/// Nonces have the three variances of the row: the first part, polynomial 0 of the second, and its others.
#[test]
fn nonces_have_three_widths() {
    let (group, keys) = common::keys::quick(207, 7, 1);
    let (mut d, mut sums) = (Draw::new("glaze-joined/test", &[b"widths"]), [0f64; 15]);
    for _ in 0..24 {
        let g = glaze::normal::vector_wide(&mut d, 256);
        let nonce = glaze::nonce::build(&mut d, &group.samplers, &group.public, &keys[0].tested, &g);
        (0..15).for_each(|j| {
            sums[j] += nonce.y[j].iter().map(|&y| (y * y) as f64).sum::<f64>() / (24.0 * 256.0)
        });
    }
    let s = group.follows.score;
    for (j, sum) in sums.into_iter().enumerate() {
        let v = if j < 7 {
            s.var1
        } else if j == 7 {
            s.var0
        } else {
            s.var2
        };
        // 6,144 squares give a relative deviation of 0.018.
        assert!((sum * v.1 as f64 / v.0 as f64 - 1.0).abs() < 0.08, "{j}");
    }
    assert!(sums[7] > 3.0 * sums[8]);
}

#[test]
fn groups_and_keys_refuse_what_does_not_fit() {
    let key = Listed::passing(&[202, 204], 8, 4).under_reduced();
    let install = |key: &Listed, row| {
        glaze_joined::install::install(&key.public(), &key.list, row, REDUCED, key.assumed(row, REDUCED))
            .unwrap()
    };
    let (other, centre) = (Listed::passing(&[207], 9, 1).under_reduced(), key.centre());
    assert!(keys::group(key.public(), centre.clone(), install(&key, 202)).is_ok());
    assert!(keys::group(key.public(), None, install(&key, 202)).is_err());
    assert!(keys::group(key.public(), centre.clone().map(|u| u[1..].to_vec()), install(&key, 202)).is_err());
    assert!(keys::group(other.public(), centre.clone(), install(&key, 202)).is_err());
    assert!(keys::group(other.public(), centre.clone(), install(&other, 207)).is_err());
    let entries =
        |centre: Option<&[ring::Int]>| keys::entries(&key.list, 202, &key.public(), centre, &key.members[0]);
    let moved = centre.clone().map(|u| u.iter().map(|p| p.map(|x| x + 1)).collect::<Vec<_>>());
    assert!(
        entries(centre.as_deref()).is_ok() && entries(None).is_err() && entries(moved.as_deref()).is_err()
    );
    // The same shares under a u_0 with less noise, which shortens a part of the key, in tenths of its length.
    let (members, u) = (&key.members[0], centre.clone().unwrap());
    let sum = |j: usize, i: usize| members.iter().map(|m| m.share[j][i]).sum::<i64>() / members[0].scale;
    let shorter = |one: i64, two: i64| {
        let part = |j: usize, i| ((sum(j, i) - u[j][i]) * if j < 7 { one } else { two } + 5).div_euclid(10);
        let s = Vec::from_iter((0..15).map(|j| core::array::from_fn(|i| part(j, i))));
        let moved = Vec::from_iter((0..15).map(|j| core::array::from_fn(|i| sum(j, i) - s[j][i])));
        let public = glaze::fips::Public::of_key(key.public().format, [1; 32], &s);
        keys::entries(&key.list, 202, &public, Some(&moved), members).err()
    };
    assert_eq!([shorter(10, 10), shorter(8, 8)], [None, None]);
    assert_eq!([shorter(6, 10), shorter(10, 6), shorter(0, 0)], [Some(Dealing::Unsupported); 3]);
    // A u_0 of 2^36, and a t0 or t1 of another range or length.
    let edge = |x: i64| centre.clone().map(|u| [vec![[x; 256]], u[1..].to_vec()].concat());
    assert!(keys::group(key.public(), edge(1 - (1 << 36)), install(&key, 202)).is_ok());
    assert!(keys::group(key.public(), edge(1 << 36), install(&key, 202)).is_err());
    assert!(keys::group(key.public(), edge(-1 << 36), install(&key, 202)).is_err());
    let changed = |change: &dyn Fn(&mut glaze::fips::Public)| {
        let mut p = key.public();
        change(&mut p);
        let dealt = keys::entries(&key.list, 202, &p, centre.as_deref(), &key.members[0]).is_ok();
        (dealt, keys::group(p, centre.clone(), install(&key, 202)).is_ok())
    };
    assert_eq!(changed(&|_| {}), (true, true));
    assert_eq!(changed(&|p| p.tr[0] ^= 1), (true, false));
    assert_eq!(changed(&|p| p.t0[2][2] += glaze::params::Q), (false, false));
    // Two equal changes of t do not cancel.
    let even = |p: &mut glaze::fips::Public| {
        let at =
            Vec::from_iter((0..256).filter(|&i| p.t1[0][i] > 0 && p.t0[0][i] & 1 == 0 && p.t0[0][i] < 4096));
        at[..2].iter().for_each(|&i| p.t0[0][i] ^= 1);
    };
    assert!(!changed(&even).0);
    assert_eq!(changed(&|p| p.t0.truncate(7)), (false, false));
    assert_eq!(changed(&|p| p.t1.truncate(7)), (false, false));
    // A set of the right size that is not listed, and a row of the class that is not listed.
    let narrow = List::new(&[202], &[(1 << 14) - 2]).unwrap();
    assert!(keys::entries(&narrow, 202, &key.public(), centre.as_deref(), &key.members[0]).is_err());
    assert!(keys::entries(&narrow, 204, &key.public(), centre.as_deref(), &key.members[1]).is_err());
    let all_sets = List::new(&[202], &[]).unwrap();
    assert!(keys::entries(&all_sets, 202, &key.public(), centre.as_deref(), &key.members[0]).is_ok());
    assert!(keys::entries(&all_sets, 204, &key.public(), centre.as_deref(), &key.members[1]).is_err());
    let group = key.group(202, REDUCED, key.assumed(202, REDUCED)).unwrap();
    let serves = |change: &dyn Fn(&mut keys::Key)| {
        let mut k = key.keys(202).swap_remove(0);
        change(&mut k);
        k.serves(&group)
    };
    assert!(serves(&|_| {}) && !key.keys(204)[0].serves(&group));
    assert!(
        !serves(&|k| k.row = 204) && !serves(&|k| k.tested.bound.1 += 1) && !serves(&|k| k.group[0] ^= 1)
    );
    assert!(
        !serves(&|k| k.scale = 1) && !serves(&|k| k.set.truncate(12)) && !serves(&|k| k.pairs.truncate(13))
    );
}

/// Whole keys at 7 of 10, with all 840 rests: few fail at the row's B, and many at a B lower by 1.5%.
#[test]
#[ignore = "minutes"]
fn whole_keys_pass_at_the_rate_of_the_table() {
    for number in [201, 211] {
        let row = rows::row(number).unwrap();
        let both = [row, Row { b5: row.b5 * 985 / 1000, ..row }];
        let counts: Vec<Vec<usize>> = std::thread::scope(|s| {
            let part = |t: u8| {
                (0..16u8).map(move |k| common::keys::failed_rests(&both, &[16 * t + k; 64])).collect()
            };
            let handles: Vec<_> = (0..16).map(|t| s.spawn(move || -> Vec<_> { part(t) })).collect();
            handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let keys = |at: usize| counts.iter().filter(|c| c[at] > 0).count();
        let rests = |at: usize| counts.iter().map(|c| c[at]).sum::<usize>();
        println!(
            "row {number}: of 256 keys {} fail, by {} rests; lower, {} by {}",
            keys(0),
            rests(0),
            keys(1),
            rests(1)
        );
        assert!(keys(0) <= 12 && keys(1) > 24);
    }
}

/// At N > T the dealer refuses rests that are too short, shares that are moved by q, and keys that differ at the ends
/// of a pair or repeat.
#[test]
fn a_dealer_refuses_thin_rests_moved_shares_and_unpaired_keys() {
    type Change<'a> = &'a dyn Fn(&mut Vec<glaze::dealer::Member>);
    let deal = |change: Change| {
        let mut key = Listed::passing(&[201], 3, 4);
        change(&mut key.members[0]);
        keys::entries(&key.list, 201, &key.public(), None, &key.members[0]).err()
    };
    let q = glaze::params::Q;
    assert_eq!(deal(&|_| {}), None);
    assert_eq!(deal(&|m| m[0].pairs[8] = [7; 32]), None);
    let changes: [Change; 21] = [
        &|m| m[0].pairs[6][..2].iter_mut().for_each(|x| *x ^= 1),
        &|m| m[0].pairs[0] = m[0].pairs[9],
        // A key toward a party outside the set is zero, or another key of the member or of another member.
        &|m| m[0].pairs[7] = [0; 32],
        &|m| m[6].pairs[9] = [0; 32],
        &|m| m[0].pairs[8] = m[0].pairs[1],
        &|m| m[0].pairs[8] = m[0].pairs[9],
        &|m| m[0].pairs[8] = m[1].pairs[2],
        &|m| m[0].pairs[8] = m[1].pairs[9],
        &|m| m[6].pairs[9] = m[3].pairs[3],
        &|m| {
            (m[0].share[0][0], m[1].share[0][0]) =
                (m[0].share[0][0] + (1 << 41), m[1].share[0][0] - (1 << 41))
        },
        &|m| m[2].rest.fill([0; 256]),
        &|m| m[2].rest.iter_mut().flatten().for_each(|x| *x /= 12),
        &|m| m[2].rest[..7].iter_mut().flatten().for_each(|x| *x = *x * 2 / 3),
        &|m| m[2].rest[7..].iter_mut().flatten().for_each(|x| *x = *x * 2 / 3),
        &|m| m[2].share[3][3] += 1,
        &|m| m[2].share[3][3] += q,
        &|m| m[2].share[3][3] += 12 * q,
        &|m| m.iter_mut().flat_map(|m| m.share.iter_mut().flatten()).for_each(|x| *x = x.rem_euclid(q)),
        &|m| m[0].pairs[6][0] ^= 1,
        &|m| (m[2].pairs[3], m[3].pairs[2]) = (m[0].pairs[1], m[0].pairs[1]),
        &|m| m[0].pairs[0] = m[4].pairs[5],
    ];
    for (n, change) in changes.into_iter().enumerate() {
        assert_eq!(deal(change), Some(Dealing::Unsupported), "{n}");
    }
    // Shares that pass half of the prime of the responses are stored as their centred residues.
    let mut key = Listed::passing(&[201], 3, 4);
    (key.members[0][0].share[1][1], key.members[0][1].share[1][1]) =
        (600_000, key.members[0][0].share[1][1] + key.members[0][1].share[1][1] - 600_000);
    assert_eq!(key.keys(201)[0].share[1][1], 600_000 - rows::RESPONSE_PRIME);
    // The call with no digest runs the same tests on one entry.
    let checked = |change: &dyn Fn(&mut Entry)| {
        let mut e = key.entries(201).unwrap().swap_remove(2);
        *e.digest = [0; 64];
        change(&mut e);
        keys::checked(&[1; 64], &key.list, e).err()
    };
    assert_eq!(checked(&|_| {}), None);
    assert_eq!(checked(&|e| e.kappa[5] += 1), Some(Load::Faulty));
    assert_eq!(checked(&|e| e.pairs[2] = e.pairs[9]), Some(Load::Faulty));
    assert_eq!(checked(&|e| e.pairs[7] = e.pairs[2]), Some(Load::Faulty));
    assert_eq!(checked(&|e| (e.pairs[7], e.pairs[8]) = (e.pairs[2], e.pairs[2])), Some(Load::Faulty));
    assert_eq!(checked(&|e| e.share[0][0] = -524_286), None);
    assert_eq!(checked(&|e| e.share[0][0] = 524_287), Some(Load::Faulty));
    let thin = Rest { x: key.members[0][2].rest.iter().map(|p| p.map(|x| x * 2 / 3)).collect(), scale: 12 };
    assert!(keys::tested(&rows::row(201).unwrap(), thin).err() == Some(glaze::key::KeyCheck::Length));
    assert!(!keys::Key::empty(0).serves(&key.under_reduced().group(201, REDUCED, None).unwrap()));
}

/// The faster programs give Glaze's nonce from the same bytes, and another one under another latent.
#[test]
fn the_nonce_is_glazes() {
    let rounder = glaze_joined::nonce::Rounder::new();
    for number in [201, 207, 211, 223] {
        let (group, keys) = common::keys::quick(number, 0, 4);
        let (s, p, cell) = (&group.samplers, &group.public, group.follows.score.cell);
        let (mut d, mut e) = (Draw::new("glaze/test", &[&[number]]), Draw::new("glaze/test", &[&[number]]));
        for n in 0..24 {
            let (t, mut g) = (&keys[n % keys.len()].tested, glaze::normal::vector_wide(&mut d, 256));
            assert!(g == glaze::normal::vector_wide(&mut e, 256));
            let ours = glaze_joined::nonce::build(&mut d, s, &rounder, p, cell, t, &g);
            g[0] += (n as i128 / 23) << 80;
            let theirs = glaze::nonce::build(&mut e, s, p, t, &g);
            assert_eq!(ours.y == theirs.y && ours.cells == theirs.cells, n < 23, "{number} {n}");
        }
    }
}

/// Under a matrix at which the first image holds q - 1, both programs draw again, and alike.
#[test]
fn a_nonce_is_drawn_again_at_the_top_value() {
    let (group, keys) = common::keys::quick(207, 0, 4);
    let (s, t, rounder) = (&group.samplers, &keys[0].tested, glaze_joined::nonce::Rounder::new());
    let (draw, g, cell) = (|| Draw::new("glaze/test", &[b"top"]), [1 << 80; 256], group.follows.score.cell);
    let first = glaze::nonce::build(&mut draw(), s, &group.public, t, &g);
    let under = |n: u16| {
        let mut rho = [0; 32];
        rho[..2].copy_from_slice(&n.to_le_bytes());
        glaze::fips::Public::from_parts(group.public.format, rho, &[[0; 256]; 8], &[[0; 256]; 8])
    };
    let top = |p: &glaze::fips::Public| {
        p.image(&first.y).iter().flatten().any(|&w| w as i64 == glaze::params::Q - 1)
    };
    let found = (0..u16::MAX).map(under).find(top).expect("a matrix");
    let ours = glaze_joined::nonce::build(&mut draw(), s, &rounder, &found, cell, t, &g);
    let theirs = glaze::nonce::build(&mut draw(), s, &found, t, &g);
    assert!(ours.y != first.y && ours.y == theirs.y && ours.cells == theirs.cells);
}
