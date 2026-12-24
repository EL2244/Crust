//! Each test of the key check refuses a rest that fails it alone, beside the rest one step smaller (for the
//! reserve and the scale, the same rest at their bounds), which passes. A nonce is drawn again when its image holds q - 1.
#[path = "common/reals.rs"]
mod reals;

use glaze::dealer::{Dealing, Member, assemble};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::key::{KeyCheck, Rest, design, from_dealer, passes, test};
use glaze::list::VERSION;
use glaze::nonce::{Samplers, build};
use glaze::params::{Derived, Format, Q, ROWS_87, Row, derive, row};

const L: usize = Format::MlDsa65.l();
const K: usize = Format::MlDsa65.k();

/// A rest of l copies of size + tilt X. The tilt gives Gamma a spread over the roots.
fn rest(size: i64, tilt: i64) -> Rest {
    let mut x = vec![[0; 256]; L + K];
    for j in 0..L {
        (x[j][0], x[j][1]) = (size, tilt);
    }
    Rest { x, scale: 1 }
}

/// The verdict on a rest, with a change of the row's numbers.
fn check(t: usize, n: usize, change: fn(&mut Derived), size: i64, tilt: i64) -> Result<(), KeyCheck> {
    let row = row(t, n).unwrap();
    let mut d = derive(&row);
    change(&mut d);
    let verdict = design(&row, &d, &rest(size, tilt)).map(|_| ());
    assert_eq!(passes(&row, &d, &rest(size, tilt)), verdict);
    verdict
}

#[test]
fn kappa_must_fit_its_digits() {
    // At a row's own B the pad's test refuses such a rest too, so B is six times the row's here.
    let wide = |d: &mut Derived| (d.b, d.half_b2) = (6 * d.b, 36 * d.half_b2);
    assert_eq!(check(8, 8, wide, 804, 0), Ok(()));
    assert_eq!(check(8, 8, wide, 805, 0), Err(KeyCheck::Range));
}

/// A rest (1 + X) r / 10 has Gamma near zero at the roots beside -1, where the floor sets kappa.
#[test]
fn kappa_keeps_its_floor_and_covers_gamma() {
    let row = glaze::params::row(8, 8).unwrap();
    let d = derive(&row);
    let scale = d.scale as f64 / 2f64.powi(64);
    let mut draw = glaze::draw::Draw::new("glaze/test", &[b"floor"]);
    let mut x = Vec::new();
    let l = d.format.l();
    for j in 0..l + d.format.k() {
        let r =
            [0; 256].map(|_: i64| draw.below(if j < l { 25 } else { 5 }) as i64 - if j < l { 12 } else { 2 });
        let mut step = [0; 256];
        step[..2].fill(1);
        x.push(glaze::ring::mul_sparse(&step, &r));
    }
    let (kappa, g) = design(&row, &d, &Rest { x, scale: 10 }).expect("passes");
    let gv = reals::values(&reals::floats(&g, 64)).0;
    let kv = reals::values(&kappa.map(|k| k as f64)).0;
    let v = glaze::key::draw_variances(&d)[1];
    let (floor, cover) = (1.0 / 1024.0, 1.0 / (1.0 - 1200.0 * 1200.0 * v.1 as f64 / v.0 as f64));
    let mut least = f64::MAX;
    for k in 0..256 {
        least = least.min(kv[k] - scale * (gv[k].max(0.0) * cover).sqrt().max(floor));
    }
    assert!(gv.iter().any(|&g| g < floor * floor / 256.0) && 1.0 - 1e-6 < least && least < 2.0 + 1e-6);
}

#[test]
fn the_reserve_must_be_at_most_an_eighth() {
    const SECOND: i64 = 8 * 1200 * 1200 + 16 * 16;
    const FIRST: i64 = 8 * 32 * 1183 * 1183 + 16 * 16;
    assert_eq!(check(8, 8, |d| (d.var0, d.var2) = ((SECOND, 1), (SECOND, 1)), 0, 0), Ok(()));
    assert_eq!(check(8, 8, |d| d.var2 = (SECOND - 1, 1), 0, 0), Err(KeyCheck::Cover));
    // The first part's smoothing bound sets omega on no row without a number, and it counts all the same.
    assert_eq!(check(8, 8, |d| d.var1 = (FIRST, 1), 0, 0), Ok(()));
    assert_eq!(check(8, 8, |d| d.var1 = (FIRST - 1, 1), 0, 0), Err(KeyCheck::Cover));
}

#[test]
fn the_scale_must_be_at_most_2520() {
    let row = row(8, 8).unwrap();
    let at = |scale| design(&row, &derive(&row), &Rest { x: vec![[1; 256]; L + K], scale }).map(|_| ());
    assert_eq!((at(2520), at(2521)), (Ok(()), Err(KeyCheck::Length)));
}

#[test]
fn kappa_must_fit_under_the_pad() {
    // At 20 of 20, 1 - omega^2 is below 1 - D_0^2 / B^2, so the pad's test binds first.
    for (size, tilt) in [(226, 0), (219, 12)] {
        assert_eq!(check(20, 20, |_| {}, size, tilt), Ok(()));
        assert_eq!(check(20, 20, |_| {}, size + 1, tilt), Err(KeyCheck::Pad));
    }
}

#[test]
fn gamma_must_leave_room_for_the_pad() {
    // At 5 of 7 it is above, so the upper test binds first.
    for (size, tilt) in [(294, 0), (286, 12)] {
        assert_eq!(check(5, 7, |_| {}, size, tilt), Ok(()));
        assert_eq!(check(5, 7, |_| {}, size + 1, tilt), Err(KeyCheck::Upper));
    }
}

#[test]
fn a_nonce_whose_image_holds_q_less_one_is_drawn_again() {
    let row = row(8, 8).unwrap();
    let d = derive(&row);
    let (tested, samplers) = (test(&row, &d, rest(200, 0)).unwrap(), Samplers::new(&d));
    let public = |seed: u16| {
        let mut rho = [0; 32];
        rho[..2].copy_from_slice(&seed.to_le_bytes());
        Public::from_parts(Format::MlDsa65, rho, &[[0; 256]; K], &[[0; 256]; K])
    };
    let stream = || Draw::new("glaze/test", &[b"redraw"]);
    // A draw does not read A. Under seed 0 the stream's first two draws are kept.
    let mut s = stream();
    let first = build(&mut s, &samplers, &public(0), &tested, &[0; 256]);
    let second = build(&mut s, &samplers, &public(0), &tested, &[0; 256]);
    // A search found this seed, under which the image of the first draw holds q - 1.
    let found = public(5806);
    assert!(found.image(&first.y).iter().flatten().any(|&w| w as i64 == Q - 1));
    let kept = build(&mut stream(), &samplers, &found, &tested, &[0; 256]);
    assert!(kept.y == second.y, "the second draw is kept");
    assert!(kept.cells.iter().flatten().all(|&c| c < 1 << row.cell_bits));
}

#[test]
fn a_rest_needs_the_formats_length_and_a_scale() {
    let (row, other) = (row(8, 8).unwrap(), ROWS_87[1]);
    let d = derive(&row);
    let verdict = |row, x: usize, scale| design(row, &d, &Rest { x: vec![[0; 256]; x], scale }).map(|_| ());
    assert_eq!(verdict(&row, L + K, 1), Ok(()));
    assert_eq!(verdict(&row, L + K - 1, 1), Err(KeyCheck::Length));
    assert_eq!(verdict(&row, L + K, 0), Err(KeyCheck::Length));
    assert_eq!(verdict(&other, 15, 1), Err(KeyCheck::Length), "numbers of another format");
}

#[test]
fn a_party_forms_its_shape_from_the_dealers_kappa() {
    let row = row(8, 8).unwrap();
    let d = derive(&row);
    let checked = test(&row, &d, rest(219, 12)).unwrap();
    let half = core::array::from_fn(|t| checked.kappa[t]);
    let (variances, bound) = (checked.variances, checked.bound);
    let taken = from_dealer(&row, &d, rest(219, 12), &half, variances, bound, VERSION).unwrap();
    for other in [0, VERSION + 1] {
        let refused = from_dealer(&row, &d, rest(219, 12), &half, variances, bound, other);
        assert_eq!(refused.map(drop), Err(KeyCheck::Length));
    }
    assert!((taken.kappa, taken.inverse, taken.phi) == (checked.kappa, checked.inverse, checked.phi));
    let take = |x, v, b| from_dealer(&row, &d, x, &half, v, b, VERSION).map(drop);
    let (short, refused) = (Rest { x: vec![[0; 256]; L + K - 1], scale: 1 }, Err(KeyCheck::Length));
    assert_eq!(take(short, variances, bound), refused);
    // What one row tested loads under no other.
    let (wider, higher) = ([variances[1], variances[0]], (bound.0, bound.1 + 1));
    assert_eq!(take(rest(219, 12), wider, bound), refused);
    assert_eq!(take(rest(219, 12), variances, higher), refused);
}

/// The check runs again: a rest that it refuses, another rest's kappa, another scale and a zero rest are refused.
#[test]
fn a_party_takes_only_the_kappa_of_its_own_rest() {
    let row = row(8, 8).unwrap();
    let d = derive(&row);
    let half = |x: Rest| -> [i64; 128] {
        let kappa = design(&row, &d, &x).unwrap().0;
        core::array::from_fn(|t| kappa[t])
    };
    let numbers = (glaze::key::draw_variances(&d), (d.m0, d.b));
    let taken =
        |x, half: &[i64; 128]| from_dealer(&row, &d, x, half, numbers.0, numbers.1, VERSION).map(drop);
    let own = half(rest(219, 12));
    assert_eq!(taken(rest(219, 12), &own), Ok(()));
    assert_eq!(taken(rest(219, 12), &half(rest(100, 12))), Err(KeyCheck::Cover), "a smaller rest's");
    assert_eq!(taken(rest(100, 12), &own), Err(KeyCheck::Cover), "a larger rest's");
    let mut halved = rest(219, 12);
    halved.scale = 2;
    assert_eq!(taken(halved, &own), Err(KeyCheck::Cover), "another scale");
    for (t, value) in
        [(0, own[0] + 1), (0, 1), (0, i64::MIN), (1, own[1] - 1), (64, 1 << 62), (127, own[127] + 1)]
    {
        let mut other = own;
        other[t] = value;
        assert_eq!(taken(rest(219, 12), &other), Err(KeyCheck::Cover), "{t}");
    }
    let mut twice = own;
    (twice[1], twice[2]) = (own[1] ^ 1, own[2] ^ 1);
    assert_eq!(taken(rest(219, 12), &twice), Err(KeyCheck::Cover), "two changes that would cancel");
    let mut far = rest(219, 12);
    far.x[0][0] = i64::MAX;
    assert_eq!(taken(far, &own), Err(KeyCheck::Upper), "one long entry at the first place");
    let mut more = own;
    more[0] *= 2;
    assert_eq!(taken(rest(400, 0), &more), Err(KeyCheck::Upper));
    assert_eq!(taken(rest(0, 0), &half(rest(0, 0))), Err(KeyCheck::Range));
    let mut one = rest(0, 0);
    one.x[L + K - 1][255] = -1;
    let two = Rest { x: one.x.iter().map(|p| core::array::from_fn(|i| p[i | 1])).collect(), scale: 1 };
    assert_eq!(taken(two, &half(rest(0, 0))), Ok(()), "nor are two equal entries");
    assert_eq!(taken(one, &half(rest(0, 0))), Ok(()), "one entry at the last place is no zero rest");
}

/// On ML-DSA-87 the two bounds read tau = 60 and the spread 54.9: the largest rest that passes is the formula's.
#[test]
fn the_bounds_read_the_numbers_of_ml_dsa_87() {
    let row = ROWS_87[0];
    let largest = |d: &Derived, tilt: i64, why: KeyCheck| {
        let verdict = |size| {
            let mut x = vec![[0; 256]; 15];
            x[..7].iter_mut().for_each(|p| (p[0], p[1]) = (size, tilt));
            design(&row, d, &Rest { x, scale: 1 }).map(|_| ())
        };
        let size = (20..200).find(|&s| verdict(s + 1).is_err()).unwrap();
        assert_eq!((verdict(size), verdict(size + 1)), (Ok(()), Err(why)));
        size as f64
    };
    let mut d = derive(&row);
    let (var, b) = (105_000f64.powi(2) / 5.0 - 256.0, d.b as f64 * 2f64.powi(64) / d.scale as f64);
    // With rests s + t X, Gamma has mean 7 (s^2 + t^2) / var and deviation 7 sqrt(2) s t / var.
    let upper = |s: f64, t: f64| 7.0 * (60.0 * (s * s + t * t) + 54.9 * 2f64.sqrt() * s * t) / var;
    for tilt in [0, 9] {
        let (s, room) = (largest(&d, tilt, KeyCheck::Upper), b * b - 0.016 * 0.016);
        assert!(upper(s, tilt as f64) <= room && upper(s + 1.0, tilt as f64) > room, "{s}");
    }
    // With room in the upper test, the pad's test binds, on kappa^2 a little above Gamma / (1 - omega^2).
    d.half_b2 *= 2;
    let cover = 1.0 - 1200f64.powi(2) / (18_500f64.powi(2) / 5.0 - 4092f64.powi(2) / 12.0 - 256.0);
    for tilt in [0, 9] {
        let s = largest(&d, tilt, KeyCheck::Pad);
        assert!(upper(s, tilt as f64) <= cover * b * b && upper(s + 1.2, tilt as f64) > cover * b * b, "{s}");
    }
}

#[test]
fn a_deal_takes_only_the_two_sets_of_the_argument() {
    use glaze_proof::Params;
    let dealt = |p| (0..8).any(|s| glaze::dealer::deal(8, 8, p, &[s; 32]).is_ok());
    assert!(dealt(Params::level192()) && dealt(Params::level228()));
    let weak = Params { rho: 0, ..Params::level192() };
    assert_eq!(glaze::dealer::deal(8, 8, weak, &[0; 32]).map(|_| ()), Err(Dealing::Unsupported));
}

/// Each number of a row counts, in the three calls for keys with no list.
#[test]
fn a_deal_takes_only_the_rows_of_params() {
    let level = glaze_proof::Params::level192();
    let dealt = |row| glaze::dealer::deal_for(row, level, &[0; 32]).map(drop) != Err(Dealing::Unsupported);
    let made = |row: Row| {
        let (k, zero) = (row.format.k(), || vec![[0; 256]; row.format.l() + row.format.k()]);
        let member = |id| Member { id, share: zero(), rest: zero(), scale: 1, pairs: pairs(id, row.n) };
        let public = || Public::from_parts(row.format, [0; 32], &vec![[0; 256]; k], &vec![[0; 256]; k]);
        let assembled = assemble(row, level, public(), None, (0..row.n).map(member).collect()).is_ok();
        assert_eq!(glaze::dealer::group_plain(row, level, public(), None).is_ok(), assembled);
        assembled
    };
    let changes: [fn(&mut Row); 15] = [
        |r| r.widths[0] -= 1,
        |r| r.widths[1] -= 1,
        |r| r.widths = [i64::MAX; 2],
        |r| r.dev1 -= 1,
        |r| r.dev2 -= 1,
        |r| r.b += 1,
        |r| r.level -= 1,
        |r| r.chain -= 1,
        |r| r.per_block -= 1,
        |r| r.cell_bits ^= 1,
        |r| r.bar += 1,
        |r| r.number = 112,
        |r| r.dev0 = 1,
        |r| r.signers -= 1,
        |r| r.n += 1,
    ];
    for row in [row(8, 8).unwrap(), ROWS_87[0]] {
        assert!(dealt(row) && made(row));
        for (number, change) in changes.into_iter().enumerate() {
            let mut other = row;
            change(&mut other);
            assert!(!dealt(other) && !made(other), "{number}");
        }
    }
}

/// The keys of party i among n: one for each pair, the same at both ends, and its own key.
fn pairs(i: usize, n: usize) -> Vec<[u8; 32]> {
    let key = |j: usize| core::array::from_fn(|b| [1 + i.min(j) as u8, 1 + i.max(j) as u8][b & 1]);
    (0..n).map(key).collect()
}

/// Each member's own keys stay apart in these changes, so only the test across members refuses.
#[test]
fn two_members_share_the_key_of_their_pair_and_no_other() {
    let made = |change: fn(&mut [Member]), listed: bool| {
        let (x, zero) = (|| rest(9, 0).x.clone(), || rest(0, 0).x.clone());
        let member = |id| Member { id, share: zero(), rest: x(), scale: 6, pairs: pairs(id, 7) };
        let mut members: Vec<_> = [0, 1, 3, 4, 6].into_iter().map(member).collect();
        change(&mut members);
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &[[0; 256]; K]);
        if listed {
            let list = glaze::list::List::new(&glaze::list::row(1).unwrap(), &[1], &[]).unwrap();
            return glaze::dealer::entries(&list, 1, &public, None, &members).map(drop);
        }
        assemble(row(5, 7).unwrap(), glaze_proof::Params::level192(), public, None, members).map(drop)
    };
    let refused: [fn(&mut [Member]); 12] = [
        // One end of a pair holds another key.
        |m| m[0].pairs[1][0] = 99,
        |m| m[4].pairs[4][31] = 99,
        // Two pairs hold one key: inside the set, toward one outsider, toward two, and across the border.
        |m| (m[0].pairs[1], m[1].pairs[0]) = (m[2].pairs[4], m[2].pairs[4]),
        |m| m[4].pairs[5] = m[0].pairs[5],
        |m| m[1].pairs[2] = m[3].pairs[5],
        |m| m[0].pairs[2] = m[2].pairs[6],
        // An own key that another member holds, as its own or for a pair.
        |m| m[4].pairs[6] = m[0].pairs[0],
        |m| m[1].pairs[1] = m[2].pairs[5],
        // Two faults that would cancel: between two members, at two pairs, two long shares and two places of the sum.
        |m| (m[0].pairs[2], m[0].pairs[5]) = (m[1].pairs[2], m[1].pairs[5]),
        |m| (m[0].pairs[1][0], m[2].pairs[4][0]) = (99, 98),
        |m| (m[0].share[0][0], m[3].share[0][0]) = (Q << 18, -Q << 18),
        |m| (m[1].share[L][0], m[1].share[L][1]) = (1, 1),
    ];
    for listed in [false, true] {
        assert_eq!(made(|m| (m[0].pairs[6][5], m[4].pairs[0][5]) = (99, 99), listed), Ok(()));
        for (number, change) in refused.into_iter().enumerate() {
            assert_eq!(made(change, listed), Err(Dealing::Unsupported), "{number} {listed}");
        }
        // Keys from the sum of the two numbers pass each test on one member.
        let summed = |m: &mut [Member]| {
            m.iter_mut().for_each(|x| x.pairs = (0..7).map(|j| [1 + (x.id + j) as u8; 32]).collect())
        };
        assert_eq!(made(summed, listed), Err(Dealing::Unsupported));
    }
}

#[test]
fn members_on_another_scale_or_with_weak_pair_keys_are_refused() {
    let made = |change: fn(&mut Member)| {
        let (x, zero) = (|| rest(9, 0).x.clone(), || rest(0, 0).x.clone());
        let member = |id| Member { id, share: zero(), rest: x(), scale: 6, pairs: pairs(id, 7) };
        let mut members: Vec<_> = (0..5).map(member).collect();
        change(&mut members[4]);
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &[[0; 256]; K]);
        assemble(row(5, 7).unwrap(), glaze_proof::Params::level192(), public, None, members).map(|_| ())
    };
    assert_eq!(made(|m| m.pairs[6][31] ^= 1), Ok(()));
    // The last four read keys with parties outside the set.
    let changes: [fn(&mut Member); 10] = [
        |m| m.scale = 12,
        |m| m.scale = 1,
        |m| m.pairs[3] = [0; 32],
        |m| m.pairs[3] = m.pairs[0],
        |m| m.pairs[4] = [0; 32],
        |m| m.pairs[4] = m.pairs[0],
        |m| m.pairs[4] = m.pairs[6],
        |m| m.pairs[5] = [0; 32],
        |m| m.pairs[6] = m.pairs[0],
        |m| m.pairs[6] = m.pairs[5],
    ];
    for change in changes {
        assert_eq!(made(change), Err(Dealing::Unsupported));
    }
}

/// Each test on the members refuses a fault at the first, a middle and the last place.
#[test]
fn members_must_fit_the_row_and_add_up_to_the_key_at_each_place() {
    let made = |at: usize, change: fn(&mut Member), listed: bool| {
        let (x, zero) = (|| rest(9, 0).x.clone(), || rest(0, 0).x.clone());
        let member = |id| Member { id, share: zero(), rest: x(), scale: 6, pairs: pairs(id, 7) };
        let mut members: Vec<_> = [0, 1, 3, 4, 5].into_iter().map(member).collect();
        change(&mut members[at]);
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &[[0; 256]; K]);
        if listed {
            let list = glaze::list::List::new(&glaze::list::row(1).unwrap(), &[1], &[]).unwrap();
            return glaze::dealer::entries(&list, 1, &public, None, &members).map(drop);
        }
        assemble(row(5, 7).unwrap(), glaze_proof::Params::level192(), public, None, members).map(drop)
    };
    const LONG: i64 = Q << 18;
    let refused: [fn(&mut Member); 11] = [
        |m| m.id = 7,
        |m| m.id = if m.id == 0 { 1 } else { 0 },
        |m| m.id = if m.id == 5 { 2 } else { 6 },
        |m| m.share.truncate(10),
        |m| m.rest.push([0; 256]),
        |m| m.pairs.truncate(6),
        |m| m.scale = 12,
        |m| m.pairs[if m.id == 1 { 0 } else { 1 }] = [0; 32],
        |m| m.share[5][0] = 1,
        |m| m.share[10][255] = 1,
        |m| m.share[0][0] = LONG,
    ];
    for (at, listed) in (0..5).step_by(2).flat_map(|at| [(at, false), (at, true)]) {
        assert_eq!(made(at, |m| m.share[0][0] = LONG / 4, listed), Ok(()));
        for change in refused {
            assert_eq!(made(at, change, listed), Err(Dealing::Unsupported), "{at} {listed}");
        }
        // A zero rest passes beside a zero share alone. A share of q keeps the sum.
        assert_eq!(made(at, |m| m.rest = rest(0, 0).x.clone(), listed), Ok(()));
        let bare = made(at, |m| (m.rest, m.share[10][255]) = (rest(0, 0).x.clone(), Q), listed);
        assert_eq!(bare, Err(Dealing::Unsupported), "{at} {listed}");
        let long_rest = made(at, |m| m.rest = rest(2400, 0).x.clone(), listed);
        assert!(matches!(long_rest, Err(Dealing::Check(_))), "{at} {listed}");
    }
}

/// At N = T a rest is its share, at each member and place, also where two changes would cancel.
#[test]
fn a_rest_is_the_share_where_all_parties_sign() {
    let list = glaze::list::List::new(&glaze::list::row(17).unwrap(), &[17], &[]).unwrap();
    let made = |places: &[(usize, usize, usize)], listed: bool| {
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &[[0; 256]; K]);
        let zero = || rest(0, 0).x.clone();
        let member = |id| Member { id, share: zero(), rest: zero(), scale: 1, pairs: pairs(id, 8) };
        let mut members: Vec<_> = (0..8).map(member).collect();
        places.iter().for_each(|&(at, j, i)| members[at].rest[j][i] = 1);
        if listed {
            return glaze::dealer::entries(&list, 17, &public, None, &members).map(drop);
        }
        assemble(row(8, 8).unwrap(), glaze_proof::Params::level192(), public, None, members).map(drop)
    };
    let changes: [&[_]; 5] =
        [&[(0, 0, 0)], &[(3, 5, 100)], &[(7, 10, 255)], &[(0, 2, 3), (1, 2, 3)], &[(2, 1, 0), (2, 1, 1)]];
    for listed in [false, true] {
        assert_eq!(made(&[], listed), Ok(()));
        for places in changes {
            assert_eq!(made(places, listed), Err(Dealing::Unsupported));
        }
    }
}

/// A group takes a t0 of k rows within 2^12 and a u_0 below 2^36, at each place.
#[test]
fn a_group_needs_short_public_values() {
    let built = |rows: usize, t0: (usize, usize, i64), u0: (usize, usize, i64)| {
        let (mut low, mut centre) = (vec![[0; 256]; rows], vec![[0; 256]; L + K]);
        (low[t0.0][t0.1], centre[u0.0][u0.1]) = (t0.2, u0.2);
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &low);
        glaze::dealer::group_plain(
            row(13, 19).unwrap(),
            glaze_proof::Params::level192(),
            public,
            Some(centre),
        )
        .map(drop)
    };
    assert_eq!(built(K - 1, (0, 0, 0), (0, 0, 0)), Err(Dealing::Unsupported));
    for ((j, i), sign) in [(0, 0), (2, 100), (5, 255)].into_iter().flat_map(|p| [(p, 1), (p, -1)]) {
        assert_eq!(built(K, (j, i, sign << 12), (2 * j, i, sign * ((1 << 36) - 1))), Ok(()));
        assert_eq!(built(K, (j, i, sign * 4097), (0, 0, 0)), Err(Dealing::Unsupported));
        assert_eq!(built(K, (0, 0, 0), (2 * j, i, sign << 36)), Err(Dealing::Unsupported));
    }
}

/// A failed row ends the deal at each place of the list, and no two rows of the crate answer one search.
#[test]
fn a_listed_deal_fails_at_any_row_and_rows_are_found_once() {
    use glaze::params::{ROWS, ROWS_65_GROUPS, find};
    let level = glaze_proof::Params::level192();
    let list = |rows: &[u8]| glaze::list::List::new(&glaze::list::row(17).unwrap(), rows, &[]).unwrap();
    let passes =
        |rows: &[u8], s: u8| glaze::dealer::deal_listed(&list(rows), level, &[s; 32]).map(|d| d.1.len());
    // Seed 42 fails at row 17 alone, and seed 140 at row 112 alone.
    assert_eq!(passes(&[17, 112], 0), Ok(2));
    for seed in [42, 140] {
        assert!(matches!(passes(&[17, 112], seed), Err(Dealing::Check(_))), "{seed}");
    }
    let all = || ROWS.iter().chain(&ROWS_87).chain(&ROWS_65_GROUPS);
    let key = |r: &Row| (r.format.name(), r.t, r.n, r.signers, r.widths, r.cell_bits);
    for r in all() {
        assert_eq!(all().filter(|s| key(s) == key(r)).count(), 1);
        assert_eq!(find(r.format, r.t, r.n, r.signers, r.widths, r.cell_bits).map(|s| s.dev2), Some(r.dev2));
    }
}

#[test]
fn a_party_builds_the_group_of_a_row_of_params_alone() {
    let (level, true_row) = (glaze_proof::Params::level192(), row(8, 8).unwrap());
    let built = |row, proof| {
        let public = Public::from_parts(Format::MlDsa65, [0; 32], &[[0; 256]; K], &[[0; 256]; K]);
        glaze::dealer::group_plain(row, proof, public, None)
            .map(|g| (g.derived().b, g.derived().level, g.per_block()))
    };
    let d = derive(&true_row);
    assert_eq!(built(true_row, level), Ok((d.b, d.level, true_row.per_block)));
    let changed =
        [Row { level: 0, ..true_row }, Row { chain: 3, ..true_row }, Row { per_block: 1, ..true_row }];
    for row in changed.into_iter().chain(glaze::list::row(17)) {
        assert_eq!(built(row, level), Err(Dealing::Unsupported));
    }
    let weak = glaze_proof::Params { queries: 1, ..level };
    assert_eq!(built(true_row, weak), Err(Dealing::Unsupported));
}

#[test]
fn a_deal_checks_each_rest_and_serves_t_of_t_alone() {
    use glaze::dealer::{deal, deal_for};
    let level = glaze_proof::Params::level192();
    for bad in [None, Some(0), Some(7)] {
        let x = |id| rest(if Some(id) == bad { 400 } else { 200 }, 0).x.clone();
        let member = |id| Member { id, share: x(id), rest: x(id), scale: 1, pairs: pairs(id, 8) };
        let public =
            Public::of_key(Format::MlDsa65, [0; 32], &rest(if bad.is_some() { 1800 } else { 1600 }, 0).x);
        let made = assemble(row(8, 8).unwrap(), level, public, None, (0..8).map(member).collect());
        assert_eq!(matches!(made, Err(Dealing::Check(_))), bad.is_some(), "{bad:?}");
    }
    let refused = Err(Dealing::Unsupported);
    assert_eq!(deal(5, 7, level, &[0; 32]).map(|_| ()), refused);
    assert_eq!(deal_for(row(5, 7).unwrap(), level, &[0; 32]).map(|_| ()), refused);
    let all_sign = ROWS_87.iter().find(|r| (r.t, r.n, r.signers) == (5, 7, 7)).unwrap();
    assert_eq!(deal_for(*all_sign, level, &[0; 32]).map(|_| ()), refused);
    let fewer = glaze::params::Row { signers: 7, ..row(8, 8).unwrap() };
    assert_eq!(glaze::dealer::any::deal_for(fewer, level, &[0; 32]).map(|_| ()), refused);
    // Each pair has a key of its own, the same at both ends.
    let keys = (0..8).find_map(|s| deal(8, 8, level, &[s; 32]).ok()).unwrap().1;
    let pairs = (0..8).flat_map(|i| (0..i).map(move |j| (i, j)));
    let all: std::collections::BTreeSet<_> = pairs.clone().map(|(i, j)| keys[i].pairs[j]).collect();
    assert!(all.len() == 28 && pairs.clone().all(|(i, j)| keys[i].pairs[j] == keys[j].pairs[i]));
    let own: std::collections::BTreeSet<_> = (0..8).map(|i| keys[i].pairs[i]).collect();
    assert!(own.len() == 8 && own.is_disjoint(&all), "the own keys");
}

#[test]
fn a_key_has_its_u0_exactly_where_the_row_is_recentred() {
    let verdict = |t: usize, n: usize, members: usize, centre: Option<usize>, format| {
        let member = |id| Member {
            id,
            share: rest(0, 0).x.clone(),
            rest: rest(if t == n { 0 } else { 9 }, 0).x.clone(),
            scale: glaze::list::scale(&row(t, n).unwrap()),
            pairs: pairs(id, n),
        };
        let public = Public::from_parts(format, [0; 32], &[[0; 256]; 8], &[[0; 256]; 8]);
        let centre = centre.map(|polys| vec![[0; 256]; polys]);
        let members = (0..members).map(member).collect();
        assemble(row(t, n).unwrap(), glaze_proof::Params::level192(), public, centre, members).map(|_| ())
    };
    let (ok, refused) = (Ok(()), Err(Dealing::Unsupported));
    assert_eq!(verdict(13, 19, 13, Some(11), Format::MlDsa65), ok);
    assert_eq!(verdict(13, 19, 13, None, Format::MlDsa65), refused);
    assert_eq!(verdict(13, 19, 13, Some(10), Format::MlDsa65), refused);
    assert_eq!(verdict(13, 19, 12, Some(11), Format::MlDsa65), refused);
    assert_eq!(verdict(13, 19, 13, Some(11), Format::MlDsa87), refused);
    for (t, n) in [(11, 15), (16, 16)] {
        assert_eq!(verdict(t, n, t, None, Format::MlDsa65), ok);
        assert_eq!(verdict(t, n, t, Some(11), Format::MlDsa65), refused);
    }
}
