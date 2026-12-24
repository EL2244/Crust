//! Faults at an honest party (proofs/stateless-four.md, section 8). In most plays a corrupt evaluator runs a session
//! once with no fault and once more with one. For each kind of fault one play also runs with the honest party
//! computed twice, under a passing and under a lasting fault that starts after the first run, and with no corrupt
//! party. Keys come from a dealer. As built no fault strikes.
mod signing;
use attacks_stateless::algebra::{forges, inverse_of, minus, s1_from_s2, scaled, solve};
use attacks_stateless::cheater::{
    Cheater, commit_x, forges_by_gap, forges_by_seven, forges_by_six, from_two, summand, with_s1_piece,
};
use attacks_stateless::session::{LASTING, Played, SEVEN, SIX, Seat, Strike, Twice, roundings};
use attacks_stateless::{report, roomy};
use mldsa::ring::{add, centre, mul, sub};
use mldsa::{Poly, Q};
use nunatak_stateless::link::{Given, Kind, unpack};
use nunatak_stateless::pieces::{commit_xi, index};
use nunatak_stateless::sign::{times_c, window_fails};
use signing::common::SIGNS;
use signing::{Game, J, dice, list};

/// The cheater as E1 beside party 2, and as E2.
const FIRST: [usize; 3] = [0, J, 2];
const SECOND: [usize; 3] = [0, 2, J];
const ONE: [(u32, u32); 1] = [(0, 0)];

/// Party 2, alone or computed twice.
fn victim(game: &Game, twice: bool) -> Box<dyn Seat> {
    if twice { Box::new(Twice(game.party(2), game.party(2))) } else { Box::new(game.party(2)) }
}

fn strike(place: usize, reply: usize, at: usize, lasting: bool) -> Option<Strike> {
    Some(Strike { place, reply, value: (at as u64 + 1) | if lasting { LASTING } else { 0 } })
}

/// Reports a move, which takes the flags twice and lasting, in its three forms.
fn three(name: &str, mut go: impl FnMut(bool, bool) -> (Played, bool)) {
    for (form, twice, lasting) in [
        ("once", false, false),
        ("passing, computed twice", true, false),
        ("lasting, computed twice", true, true),
    ] {
        let (seen, won) = go(twice, lasting);
        report(
            &format!("{name}, {form}"),
            &format!("{}, forgery {won}", seen.end()),
            "no refusal, forgery false",
        );
    }
}

/// What a coordinator alone gets from attempt (0, 0), which signs, when it asks three honest parties again and the
/// fault strikes E2 in the session for nonces or in that for attempts.
fn alone(name: &str, game: &Game, nonces: Option<Strike>, attempts: Option<Strike>) {
    let roles = [0, 3, 2];
    let run = |nonces, attempts| {
        let g = game.calm(roles, (Kind::Nonces, &ONE), Default::default(), nonces);
        game.calm(roles, (Kind::Attempts, &ONE), [vec![], g.cookies(1), g.cookies(2)], attempts)
    };
    let (one, two) = (run(None, None), run(nonces, attempts));
    let apart = |r: usize| one.sent(r, 2, 1).zip(two.sent(r, 2, 1)).is_some_and(|(a, b)| a != b);
    let pad = (0..two.replies.len()).find(|&r| one.views[r] == two.views[r] && apart(r));
    let other = two.signature().is_some() && two.signature() != one.signature();
    let pad = pad.map_or("none".into(), |r| format!("reply {r}"));
    let outcome = format!("{}, another signature {other}, two texts under one pad: {pad}", two.end());
    let as_built = "no refusal, another signature false, two texts under one pad: none";
    report(&format!("{name}, no corrupt party"), &outcome, as_built);
}

/// One bit of the commitment hash flips at E2, which so forms another valid challenge. The cheater does not look for it.
#[test]
fn challenge() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), FIRST, 1, None).1;
        let (_, first) = game.attempt(&mut game.party(2), FIRST, &ONE, &facts, None);
        let one = first.step_six(0).expect("step 6").0;
        let go = |at: usize, twice, lasting| {
            let hit = strike(2, SIX, at, lasting);
            let (seen, again) = game.attempt(&mut *victim(&game, twice), FIRST, &ONE, &facts, hit);
            let won = again.step_six(0).is_some_and(|two| forges_by_gap(&game.j, &one, &two.0));
            (seen, won)
        };
        let won = (1..5).filter(|&i| go(dice("challenge", i, 384), false, false).1).count();
        report("a bit of c~ at four places", &format!("forgeries {won} of 4"), "forgeries 0 of 4");
        let at = dice("challenge", 0, 384);
        three("a bit of c~", |twice, lasting| go(at, twice, lasting));
        alone("a bit of c~", &game, None, strike(2, SIX, at, false));
    })
}

/// The piece of s2 that an honest E2 shows, up to a sign for each polynomial, for a coordinator with no key, from n
/// faults in c~ at places that it picks. Each reply of step 6 lies under the pad of the true one, so it sees a XOR a'
/// for the true value a and each wrong one a'. Then a' - a is a linear form in 23 unknown signs, one for each bit of a,
/// and also equals -16 (c' - c) s on the piece s, where the signature shows c.
fn by_ciphertexts(game: &Game, roles: [usize; 3], n: usize) -> Option<Vec<Poly>> {
    let g = game.calm(roles, (Kind::Nonces, &ONE), Default::default(), None);
    let run = |hit| game.calm(roles, (Kind::Attempts, &ONE), [vec![], g.cookies(1), g.cookies(2)], hit);
    let (first, challenge) = (run(None), |h: &[u8]| mldsa::sample::challenge(mldsa::Set::MlDsa65, h));
    let hash = first.signature()?[..48].to_vec();
    let fault = |at: usize| {
        let (again, mut wrong) = (run(strike(2, SIX, at, false)), hash.clone());
        wrong[at / 8] ^= 1 << (at % 8);
        let xor: Vec<u8> =
            again.sent(SIX, 2, 1)?.iter().zip(first.sent(SIX, 2, 1)?).map(|(a, b)| a ^ b).collect();
        Some((
            unpack(&xor, &mut 0, 1536, 23).ok()?,
            scaled(&minus(&challenge(&wrong), &challenge(&hash)), -16),
        ))
    };
    let seen: Vec<(Vec<u32>, Poly)> = (0..n).map(|i| fault(16 * i)).collect::<Option<_>>()?;
    // The factors of the signs at value k, and those of s in coefficient k of e s.
    let bits = |x: u32| (0..23).map(move |b| x & 1 << b);
    let times =
        |e: Poly, k: usize| (0..256).map(move |j| if j <= k { e[k - j] } else { sub(0, e[256 + k - j]) });
    let polynomial = |p: usize| {
        let mut on_s = Vec::new();
        for k in 0..256 {
            let row = |(x, e): &(Vec<u32>, Poly)| bits(x[256 * p + k]).chain(times(*e, k)).collect();
            let (mut rows, mut top): (Vec<Vec<u32>>, usize) = (seen.iter().map(row).collect(), 0);
            for col in 0..23 {
                let Some(pivot) = (top..n).find(|&r| rows[r][col] != 0) else { continue };
                rows.swap(top, pivot);
                let (head, inverse) = (rows[top].clone(), inverse_of(rows[top][col]));
                for row in &mut rows[top + 1..] {
                    let f = mul(row[col], inverse);
                    row.iter_mut().zip(&head).for_each(|(v, &h)| *v = sub(*v, mul(f, h)));
                }
                top += 1;
            }
            // What is left is free of the signs. The first value of s is set to 1, and the signs give the scale.
            on_s.extend(rows[top..].iter().map(|r| [&r[24..], &[sub(0, r[23])]].concat()));
        }
        let s = [vec![1], solve(on_s, 255)?].concat();
        let value = |e: Poly, k| times(e, k).zip(&s).fold(0, |sum, (a, &b)| add(sum, mul(a, b)));
        let signs = |k: usize| {
            seen.iter().map(|(x, e)| bits(x[256 * p + k]).chain([value(*e, k)]).collect()).collect()
        };
        let scale = inverse_of((0..256).find_map(|k| solve(signs(k), 23))?[0]);
        Some(core::array::from_fn(|j| mul(s[j], scale)))
    };
    (0..6).map(polynomial).collect()
}

/// Parties 2 and 3 together show all four pieces. The sum is short under the right signs, and t gives s1.
#[test]
#[ignore = "runs by its variant"]
fn challenge_with_no_corrupt_party() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let signed = |p: &Poly, minus: usize| scaled(p, 1 - 2 * (minus & 1) as i32);
        let truth = attacks_stateless::algebra::polys(&game.j.pieces[3][1280..]);
        for n in [23, 24] {
            let right = |got: Vec<Poly>| {
                (0..6).filter(|&p| [0, 1].iter().any(|&m| signed(&got[p], m) == truth[p])).count()
            };
            let outcome = format!(
                "polynomials of a piece {} of 6",
                by_ciphertexts(&game, [0, 3, 2], n).map_or(0, right)
            );
            report(&format!("{n} faults at party 2"), &outcome, "polynomials of a piece 0 of 6");
        }
        let roles = [[1, 0, 2], [0, 1, 2], [0, 3, 2], [0, 2, 3]];
        let pieces: Option<Vec<Vec<Poly>>> = roles.iter().map(|&r| by_ciphertexts(&game, r, 24)).collect();
        let short = |all: &[Vec<Poly>], p: usize| {
            let sum = |m: usize| (0..4).fold([0; 256], |s, j| minus(&s, &signed(&all[j][p], m >> j)));
            (0..16).map(sum).find(|s| s.iter().all(|&v| centre(v).abs() <= 4))
        };
        let s2: Option<Vec<Poly>> = pieces.and_then(|all| (0..6).map(|p| short(&all, p)).collect());
        let won = s2.is_some_and(|s2| {
            let choice = |m: usize| (0..6).map(|p| signed(&s2[p], m >> p)).collect::<Vec<Poly>>();
            let s1 = (0..64).find_map(|m| s1_from_s2(&game.w.pk, &game.j.t0, &choice(m)));
            s1.is_some_and(|s1| forges(&game.w.pk, &s1))
        });
        report("72 faults at party 2 and 24 at party 3, with t", &format!("forgery {won}"), "forgery false");
    })
}

/// Whether a rounding of nonce 0 that E2 reported gives a forgery: attempt (0, 0) on it, beside the true run.
fn on_rounding(game: &Game, first: &Cheater, facts: &[Given]) -> bool {
    let (_, again) = game.attempt(&mut game.party(2), FIRST, &ONE, facts, None);
    let (one, two) = (first.step_six(0).expect("step 6").0, again.step_six(0));
    two.is_some_and(|two| forges_by_six(&game.j, (&first.items[0].c, &one), (&again.items[0].c, &two.0)))
}

/// One bit of the index of the dealer's piece flips at E2 in a session for nonces. If the proofs pass, E2 reports a
/// false rounding under its own cookie, and later answers on the same pieces under another challenge.
#[test]
fn index_of_a_piece() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), FIRST, 1, None).1;
        let (_, first) = game.attempt(&mut game.party(2), FIRST, &ONE, &facts, None);
        let go = |at: usize, twice, lasting| {
            let (seen, told) = game.round(&mut *victim(&game, twice), FIRST, 1, strike(2, 0, at, lasting));
            let won = seen.refused.is_none() && on_rounding(&game, &first, &told);
            (seen, won)
        };
        let (mut won, mut refused) = (vec![], 0);
        for bit in 0..20 {
            let (seen, forged) = go(32 * dice("index", bit as u64, 1280) + bit, false, false);
            won.extend(forged.then_some(bit));
            refused += usize::from(seen.refused.is_some());
        }
        let outcome = format!("forgeries on bits {won:?}, refusals {refused}");
        report("each of the 20 bits of an index", &outcome, "forgeries on bits [], refusals 0");
        let at = 32 * dice("index", 20, 1280) + 18;
        three("a top bit of an index", |twice, lasting| go(at, twice, lasting));
        alone("a top bit of an index", &game, strike(2, 0, at, false), None);
        // The adversary picks the place, bit 16 of coordinate c, and the cheater makes the same change in its own r.
        let piece = summand(&game.j, Kind::Nonces, 0, &game.mu(), (0, 0));
        let won = (0..8).find(|&c| {
            let mut cheater = Cheater::new(&game.j, &[]);
            let i = index(piece[c], 17);
            cheater.look = Some(Box::new(move |_, r| r[c] = r[c] - i + (i ^ 1 << 16)));
            let hit = strike(2, 0, 32 * c + 16, false);
            let seen = game.beside(&mut cheater, &mut game.party(2), FIRST, (Kind::Nonces, &ONE), &[], hit);
            seen.refused.is_none() && on_rounding(&game, &first, &seen.cookies(2))
        });
        let outcome = won.map_or("no forgery in 8 faults".into(), |c| format!("forgery at fault {}", c + 1));
        report("bit 16 of an index, at a known place", &outcome, "no forgery in 8 faults");
    })
}

/// One bit flips in the label of the masks of the dealer's piece at E2. The cheater holds this seed. It finds the bit
/// among 1,088 from E2's first shares, which must equal those of the true run where the low digit of r is unchanged,
/// and goes on with the same wrong piece.
#[test]
fn label_of_a_piece() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), FIRST, 1, None).1;
        let (_, first) = game.attempt(&mut game.party(2), FIRST, &ONE, &facts, None);
        let (keys, mu, before) = (&game.j, game.mu(), &first.heard[1][2]);
        let true_piece = summand(keys, Kind::Attempts, 0, &mu, (0, 0));
        let go = |at: usize, twice, lasting| {
            let mut again = Cheater::new(keys, &roundings(&facts));
            again.look = Some(Box::new(|now, r| {
                for bit in 0..1088 {
                    let mut label = [&keys.kd[..], &mu, &[0; 8]].concat();
                    label[bit / 8] ^= 1 << (bit % 8);
                    let number = |at: usize| u32::from_le_bytes(label[at..at + 4].try_into().unwrap());
                    let (kd, m) = (label[..64].try_into().unwrap(), label[64..128].try_into().unwrap());
                    let piece = commit_x(keys, 0, &mu, 0, (kd, m, number(128), number(132)));
                    let moved = |c: usize| r[c] - index(true_piece[c], 15) + index(piece[c], 15);
                    let same = |c: usize| (now[c / 8] ^ before[c / 8]) >> (c % 8) & 1 == 0;
                    if now != before && (0..1536).all(|c| (moved(c) ^ r[c]) & 7 != 0 || same(c)) {
                        let new: Vec<u32> = (0..1536).map(moved).collect();
                        return r.copy_from_slice(&new);
                    }
                }
            }));
            let hit = strike(2, 0, at, lasting);
            let seen = game.beside(
                &mut again,
                &mut *victim(&game, twice),
                FIRST,
                (Kind::Attempts, &ONE),
                &facts,
                hit,
            );
            let one = first.step_six(0).expect("step 6").0;
            let won = again.step_six(0).is_some_and(|two| {
                forges_by_six(keys, (&first.items[0].c, &one), (&again.items[0].c, &two.0))
            });
            (seen, won)
        };
        let won = (1..5).filter(|&i| go(dice("label", i, 1088), false, false).1).count();
        report("a bit of a label at four places", &format!("forgeries {won} of 4"), "forgeries 0 of 4");
        let at = dice("label", 0, 1088);
        three("a bit of a label", |twice, lasting| go(at, twice, lasting));
        alone("a bit of a label", &game, None, strike(2, 0, at, false));
    })
}

/// The low bit of the number flips in the label of nonce 0 at E1, for the piece that the cheater lacks. E1 then
/// answers the challenges of two nonces on one piece, in one session.
#[test]
fn label_of_a_nonce() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS), (1, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), SECOND, 2, None).1;
        let hit = strike(1, 0, 2048 + 32 * J, false);
        let (seen, cheater) = game.attempt(&mut game.party(2), SECOND, &list(2, 1), &facts, hit);
        let (passes, end) = (cheater.passes(), seen.end());
        let outcome =
            format!("{end}, passes {}, forgery {}", passes.len(), forges_by_seven(&game.j, &passes, &passes));
        report("a label names the next nonce", &outcome, "no refusal, passes 2, forgery false");
    })
}

/// E2 skips the product c s2 on the piece that it shows in step 6.
#[test]
fn product_shown() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), FIRST, 1, None).1;
        let (_, first) = game.attempt(&mut game.party(2), FIRST, &ONE, &facts, None);
        let one = first.step_six(0).expect("step 6").0;
        three("the product on the shown piece", |twice, lasting| {
            let hit = strike(2, SIX, 0, lasting);
            let (seen, again) = game.attempt(&mut *victim(&game, twice), FIRST, &ONE, &facts, hit);
            let two = again.step_six(0);
            (
                seen,
                two.is_some_and(|two| forges_by_six(&game.j, (&first.items[0].c, &one), (&[0; 256], &two.0))),
            )
        });
        alone("the product on the shown piece", &game, None, strike(2, SIX, 0, false));
    })
}

/// E1 skips the product on one polynomial of a piece that it only adds. If its sum then leaves the window of (T1), it
/// takes the first pass for a failure and answers the next attempt on the same nonce.
#[test]
fn product_added() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS), (0, 1, SIGNS)]);
        let facts = game.round(&mut game.party(2), SECOND, 1, None).1;
        let (_, first) = game.attempt(&mut game.party(2), SECOND, &list(1, 2), &facts, None);
        let places = [0, 3].into_iter().flat_map(|j| (0..6).map(move |p| 1 + 8 * j + p));
        let won = places.filter(|&at| {
            let hit = strike(1, SIX, at, false);
            let (_, again) = game.attempt(&mut game.party(2), SECOND, &list(1, 2), &facts, hit);
            forges_by_seven(&game.j, &first.passes(), &again.passes())
        });
        let outcome = format!("forgeries {} of 12", won.count());
        report("the product on one polynomial of an added piece", &outcome, "forgeries 0 of 12");
    })
}

/// E1 skips the product c s1 on the piece that it shows in step 7.
#[test]
fn product_in_the_response() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS)]);
        let facts = game.round(&mut game.party(2), SECOND, 1, None).1;
        let one = game.attempt(&mut game.party(2), SECOND, &ONE, &facts, None).1.passes().remove(0);
        three("the product in psi on the shown piece", |twice, lasting| {
            let hit = strike(1, SEVEN, 0, lasting);
            let (seen, again) = game.attempt(&mut *victim(&game, twice), SECOND, &ONE, &facts, hit);
            let gap = |two: &[u32]| from_two(8, (&one.item.c, &one.high), (&[0; 256], two));
            let piece = again.passes().first().and_then(|two| gap(&two.high));
            (seen, piece.is_some_and(|piece| forges(&game.w.pk, &with_s1_piece(&game.j, &piece))))
        });
    })
}

/// One bit flips in the part of psi' of one piece. In an added piece, which the cheater holds too, few places move
/// the sum out of the window of (T1), and the cheater can list them. In the shown piece the gap is free of the key.
#[test]
fn one_bit_of_a_part() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS), (0, 1, SIGNS)]);
        let facts = game.round(&mut game.party(2), SECOND, 1, None).1;
        let first = game.attempt(&mut game.party(2), SECOND, &list(1, 2), &facts, None).1.passes();
        let (item, mut places) = (&first[0].item, Vec::new());
        for j in [0, 3] {
            let xi = commit_xi(&summand(&game.j, Kind::Attempts, j, &game.mu(), (0, 0)));
            let cs2 = times_c(&item.c, &game.j.pieces[j]).1;
            for (k, bit) in (0..1536).flat_map(|k| (0..23).map(move |bit| (k, bit))) {
                let part = add(xi[k], mul(Q - 16, cs2[k]));
                let moved = add(sub(add(item.own[k], first[0].low[k]), part), (part ^ 1 << bit) % Q);
                if window_fails(&[moved; 256]) {
                    places.push(j << 16 | k << 5 | bit);
                }
            }
        }
        let outcome = format!("{} of 70656", places.len());
        report("places in added pieces that move the verdict", &outcome, "35 of 70656");
        let go = |at: usize| {
            let hit = strike(1, SIX, at, false);
            let (_, again) = game.attempt(&mut game.party(2), SECOND, &list(1, 2), &facts, hit);
            forges_by_seven(&game.j, &first, &again.passes())
        };
        let won = places.iter().step_by(8).take(4).filter(|&&at| go(at)).count();
        report("a bit at four such places", &format!("forgeries {won} of 4"), "forgeries 0 of 4");
        let any = |i, j: usize| j << 16 | dice("value", i, 1536) << 5 | dice("bit", i, 23);
        let won = (0..8).filter(|&i| go(any(i, 0))).count();
        report("a bit at eight places by chance", &format!("forgeries {won} of 8"), "forgeries 0 of 8");
        let facts = game.round(&mut game.party(2), FIRST, 1, None).1;
        let six =
            |hit| game.attempt(&mut game.party(2), FIRST, &ONE, &facts, hit).1.step_six(0).expect("step 6").0;
        let (one, two) =
            (six(None), (0..4).map(|i| six(strike(2, SIX, any(i, J), false))).collect::<Vec<_>>());
        let changed = two.iter().filter(|two| **two != one).count();
        let won = two.iter().filter(|two| forges_by_gap(&game.j, &one, two)).count();
        let outcome = format!("replies changed {changed} of 4, forgeries {won}");
        report("a bit of the shown piece", &outcome, "replies changed 0 of 4, forgeries 0");
    })
}
