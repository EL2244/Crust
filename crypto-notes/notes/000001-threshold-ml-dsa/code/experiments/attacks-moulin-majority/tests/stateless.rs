//! Two steps of majority Moulin that do not bear resets (security/randomness-stateless.md), played on its crate at
//! 3 of 3 with batches of four and eight attempts. A copy of a process, or a source that repeats, stands for a party
//! that keeps no state and is asked again.
use attacks_moulin_majority::algebra::{add, put, solve, values};
use attacks_moulin_majority::desk::{At, Branch, Cheat, End, Ran, Round, Session, keyed, phase, run};
use attacks_moulin_majority::world::{World, forges, life};
use attacks_moulin_majority::{each, framed, play};
use mldsa::encode::sig_decode;
use mldsa::ring::{from_signed, sub};
use mldsa::sample::challenge;
use mldsa::{Poly, Set};
use moulin_core::field::{Fp, Fq, P, Scalar};
use moulin_core::ntt::inverse_each;
use moulin_core::pack::{Vector, len};
use moulin_majority::Abort;
use moulin_majority::committee::{Shared, Task};
use moulin_majority::extension::K;
use moulin_majority::fold::pieces;
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Cut, Reply, Route};
use resets::algebra::from_responses;

/// The products of an attempt, those that come before the inner products with the mask of the key, and the values of
/// this mask (specification, section 7.1).
const PRODUCTS: usize = 72_329;
const BEFORE: usize = 62_716 + 2_816 + 320 + 2_816 + 352;
const MASK: usize = 2_816;

fn batch(w: &World, on: &Shared, attempts: usize, cheat: &mut Cheat) -> Ran {
    let session = Session::batch(w, on, 0, Task::batch(on, &[1, 2, 3], attempts, 0, 0).expect("a task"));
    run(w, &session, &[life(1); 3], cheat)
}

/// A list of shares of a coin that keeps the entry of party 1, fits degree 1, and opens to r.
fn false_coin(round: &Round, reply: &mut Reply, r: K) {
    let (start, step) = (round.common_at(0), Vector::values(D).len());
    let own = K::at(&values(&reply.common, start, D), 0);
    for i in [2, 3] {
        put(&mut reply.common, start + step * (i - 1), &(r + (own - r).scale(Fp::from_i64(i as i64))).0);
    }
}

/// The Lagrange weights at r of the points 0 to n.
fn weights(r: K, n: usize) -> Vec<K> {
    let at = |i: usize| Fp::from_i64(i as i64);
    let up = Vec::from_iter((0..=n).scan(Fp::ONE, |f, i| Some(std::mem::replace(f, *f * at(i + 1)))));
    let (mut out, mut product) = (vec![K::ONE; n + 1], K::ONE);
    for i in 0..=n {
        (out[i], product) = (product, product * (r - K::of(at(i))));
    }
    product = K::ONE;
    for i in (0..=n).rev() {
        let below = (up[i] * up[n - i]).inv();
        out[i] = (out[i] * product).scale(if (n - i) % 2 == 1 { -below } else { below });
        product = product * (r - K::of(at(i)));
    }
    out
}

/// Party 1's shares of piece j of the right factors. The first coin is the point of this piece. Then copies get last
/// coins, and each lists its share of y: eight equations in the entries of the piece and the random y_0. It gives the
/// count of copies that answered, the rank and the entries.
fn piece(ran: &Ran, j: usize, moves: bool) -> Result<(usize, usize, Option<Vec<Fp>>), Abort> {
    let (record, [k1, k2]) = (&ran.record, pieces(4 * PRODUCTS));
    let point = K::of(Fp::from_i64(7).pow((P - 1) / k1 as u64 * j as u64));
    let mut branch = Branch::copies(ran, &[0], 13);
    let first = branch.step(record, |reply| false_coin(&record.rounds[12], reply, point));
    first.and_then(|()| branch.step(record, |_| {})).map_err(|stop| stop.1)?;
    let reset = |n: usize| {
        let bytes: [u8; 8 * D] = harness::seed::fixed("stateless/coin", u64::from(moves) * n as u64);
        let r =
            K::at(&Vec::from_iter(bytes.as_chunks().0.iter().map(|x| Fp::reduce(u64::from_le_bytes(*x)))), 0);
        let running = vec![(0, branch.running[0].1.copy())];
        let mut copy =
            Branch { running, round: 15, wire: branch.wire.clone(), view: branch.view, old_list: false };
        copy.step(record, |reply| false_coin(&record.rounds[14], reply, r)).ok()?;
        let skip = len(&[Vector::values(D), Vector::values_q(DQ)]);
        let (y, w) = (&values::<Fp>(&copy.read(record, 0)?, skip, 3 * D)[D..2 * D], weights(r, k2));
        let row =
            |c: usize| Vec::from_iter(w[1..].iter().map(|x| x.0[c]).chain(w[0].matrix()[c]).chain([y[c]]));
        Some(Vec::from_iter((0..D).map(row)))
    };
    let lane = |first| Vec::from_iter((first..(k2 + D).div_ceil(D)).step_by(6).filter_map(reset).flatten());
    let rows = each(0..6, lane).concat();
    let (answered, (rank, found)) = (rows.len() / D, solve(rows));
    Ok((answered, rank, found.map(|x| x[..k2].to_vec())))
}

/// The last step of the check lists shares of both factors at a last coin, under a random pair from before that coin.
/// The coordinator alone drives copies of party 1.
fn last_coin(name: &str, sealed: bool, moves: bool, all: bool, built: &str) {
    let w = World::new("stateless", 3, sealed);
    let on = keyed(&w, 3, 3, 0).0;
    let ran = batch(&w, &on, 4, &mut |_, _| {});
    let k2 = pieces(4 * PRODUCTS)[1];
    let (from, to) = (4 * BEFORE / k2, (4 * BEFORE + MASK - 1) / k2);
    let found: Result<Vec<_>, _> =
        (from..=if all { to } else { from }).map(|j| piece(&ran, j, moves)).collect();
    let found = match found {
        Ok(found) => found,
        Err(abort) => return play(name, format!("the copy stops ({abort:?})"), built),
    };
    let (resets, rank) = (found.iter().map(|x| x.0).sum::<usize>(), found[0].1);
    let entries: Option<Vec<_>> = found.into_iter().map(|x| x.2).collect();
    let (mut right, mut won) = (0, false);
    if let Some(y) = entries.map(|x| x.concat()).filter(|_| all) {
        let at = |n: usize| y[4 * BEFORE - from * k2 + 11 * (255 - n % 256) + n / 256];
        let mut share = Vec::from_iter((0..MASK).map(at));
        inverse_each(&mut share);
        share.iter_mut().zip(ran.record.loaded(0)).for_each(|(x, loaded)| *x = *x + loaded);
        right = w.right_mod_p(0, &share);
        w.corrupt(2);
        won = w.forges_from(&on, &[(1, share)], &[2]);
    }
    let outcome =
        format!("answers {resets}, rank {rank} of {}, share {right} of {MASK}, forgery {won}", k2 + D);
    play(name, outcome, built);
}

#[test]
fn check_last_coin_moves() {
    let built = "answers 432, rank 574 of 574, share 2816 of 2816, forgery true";
    last_coin("copies of one party, new last coins, then one more share", false, true, true, built);
}

#[test]
fn check_controls() {
    let name = "one piece, one last coin";
    last_coin(name, false, false, false, "answers 72, rank 8 of 574, share 0 of 2816, forgery false");
    let name = "under the sealed layer";
    last_coin(name, true, true, true, "the copy stops (FalseTag)");
}

/// Whether the pads of a party read its view: a false sum in the first fold leaves the terms of the second as they were.
#[test]
fn check_pads() {
    let w = World::new("stateless", 3, false);
    let ran = batch(&w, &keyed(&w, 3, 3, 0).0, 4, &mut |_, _| {});
    let mut branch = Branch::copies(&ran, &[0], 12);
    let shift = |r, reply: &mut Reply| add(&mut reply.common, 0, D, &[(0, Fp::small((r == 12).into()))]);
    branch.until(&ran.record, 14, shift).expect("no test sees the sum");
    let outcome = format!("the padded message repeats {}", branch.wire[0].1 == ran.record.rounds[13].wire[0]);
    play("a false sum in the first fold", outcome, "the padded message repeats true");
}

/// z and c of a signature.
fn parts(sig: &[u8]) -> ([Poly; 5], Poly) {
    let (mut z, mut h) = ([[0; 256]; 5], [[false; 256]; 6]);
    assert!(sig_decode(Set::MlDsa65, sig, &mut z, &mut h));
    (z, challenge(Set::MlDsa65, sig))
}

/// All sources repeat, and one message is approved, as for parties that label their values by message and attempt.
/// In the second batch the corrupt party 3 rounds one value of each pair to the next number. The coordinator runs its
/// own code, with the audit, so each value that it returns is true to what the parties sent.
#[test]
fn a_cheater_rounds_by_its_own_choice() {
    for (shift, name, built) in [
        (1, "one value of each pair moves by 1", "signatures 6 and 6, on other challenges 6, forgery true"),
        (0, "no value moves", "signatures 6 and 6, on other challenges 0, forgery false"),
    ] {
        let w = World::new("stateless", 3, false);
        let on = keyed(&w, 3, 3, 0).0;
        w.corrupt(2);
        w.approve(&[0, 1], &framed(b"one"));
        let signed = |shift: i64| {
            let mut ran = batch(&w, &on, 8, &mut |record, at| {
                if let (3, At::Sent(sent)) = (record.rounds.len(), at) {
                    let fields = &record.rounds[2].fields;
                    let n = fields.iter().position(|f| f.route == Route::Tell).expect("the rounding");
                    let cut = Cut::message(fields, 2, &sent[2]).expect("a message");
                    let start = (0..2 * n).map(|k| cut.at(k).len()).sum();
                    let by = Vec::from_iter((0..16).map(|pair| (MASK * pair + 1024, Fq::small(shift))));
                    add(&mut sent[2], start, 16 * MASK, &by);
                }
            });
            let End::Batch(ready) = &mut ran.end else { panic!("{}", ran.end.told()) };
            let left = ready.left();
            phase(&mut ran.processes, ready, &left, &framed(b"one"), &mut |_, _| {}).signatures
        };
        let (first, second) = (signed(0), signed(shift));
        let new = second.iter().filter(|b| first.iter().all(|a| a[..48] != b[..48])).count();
        let won = first.iter().flat_map(|a| second.iter().map(move |b| (a, b))).any(|(a, b)| {
            let ((z, c), (mut z2, c2)) = (parts(a), parts(b));
            z2[4][0] = sub(z2[4][0], from_signed(shift as i32));
            from_responses(&z, &c, &z2, &c2).is_some_and(|s1| {
                forges(
                    on.key.bytes(),
                    &Vec::from_iter(s1.as_flattened().iter().map(|&v| Fq::reduce(v.into()))),
                )
            })
        });
        let outcome = format!(
            "signatures {} and {}, on other challenges {new}, forgery {won}",
            first.len(),
            second.len()
        );
        play(name, outcome, built);
    }
}
