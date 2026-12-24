//! Two uses of one nonce by copies. Keys and coins are dealt, and each E has its true law unless a
//! play moves it into the window.
use attacks_glaze::copies::{
    APPROVED, Ready, bare, bytes, listed, masks, moved, quotient, second_toss, sent, try_pool,
};
use attacks_glaze::plain::{Scored, World, answer, combine, each, fp, head, load, prove, release};
use attacks_glaze::{algebra, forges, honest, report};
use glaze::comb::far;
use glaze::params::{ROWS, Row};
use glaze::session::{Coin, Coins, Signer, group_digest, in_window};
use glaze::steer::Pick;
use glaze_proof::Fp;
use harness::seed::Seeds;

const OTHER: &[u8] = b"approved as well";

/// Copies of all processes of a ready pool. Those of corrupt parties are their own.
fn copies(ready: &Ready) -> Vec<Signer> {
    let mut s = ready.w.processes(&ready.pool.id, &ready.coins);
    each(&mut s, |i, x| ready.w.replay(x, i, &ready.pool, 0)).unwrap();
    s
}

/// The response of place 0 less its masks, which the pair keys in the other stores give.
fn unmasked(w: &World, s: &mut [Signer], b: usize, k: usize, request: &[u8]) -> Vec<u32> {
    let (proofs, responses) = release(s, request).unwrap();
    bare(&responses[..1], Some(&masks(w, 1..s.len(), &proofs[0][..64], b * w.group.per_block() + k)))
}

/// The share of place 0 from two such responses, and whether it signs with the shares in the other stores.
fn gain(w: &World, one: &(Vec<u32>, Pick), two: &(Vec<u32>, Pick)) -> String {
    let (scale, t) = (w.stores[1].scale, w.set.len());
    let Some(share) = quotient(scale, &one.0, &one.1, &two.0, &two.1) else {
        return "no short quotient".into();
    };
    let mut s1 = w.first_parts(1..t);
    s1.as_flattened_mut().iter_mut().zip(share.as_flattened()).for_each(|(s, x)| *s = (*s + x) / scale);
    format!("share {}, forgery {}", share == w.first_parts(0..1), forges(&w.group.public().pk, &s1))
}

/// Place 0 is copied after Commit and all others cheat. The last place commits again, on other bytes.
fn beside_cheaters(w: &World, expected: [&str; 3]) {
    let (row, last) = (format!("{} of {}", w.group.row().t, w.group.row().n), w.set.len() - 1);
    let (id, coins) = w.coins(0, 4);
    let (ready, mut one) = Ready::new(w, id, coins);
    let (mut two, mut uses, mut tried) = (copies(&ready), vec![], 0);
    let blocks = (0..4).map(|b| (b, w.scored(&mut one, &id, b, APPROVED, |_| 0, |_| 0).unwrap()));
    let blocks: Vec<(usize, Scored)> = blocks.collect();
    for (b, block) in &blocks {
        let Some((k, pick, request)) = w.first_call(block) else { continue };
        let again = w.scored(&mut two, &id, *b, APPROVED, |i| (i == last) as u64, |_| 1).unwrap();
        let refusal = one[0].reveal(&again.reveal, APPROVED).err();
        uses.push((unmasked(w, &mut one, *b, k, &request), pick));
        tried += 1;
        let Some((pick, request)) = w.call(&again, k) else { continue };
        let gain = gain(w, &uses[uses.len() - 1], &(unmasked(w, &mut two, *b, k, &request), pick));
        report(
            &format!("{row}, a copy"),
            &format!("second pass in called block {tried}, {gain}"),
            expected[0],
        );
        report(
            &format!("{row}, control, second Reveal at the same process"),
            &format!("{refusal:?}"),
            expected[1],
        );
        break;
    }
    // Under all rules the approval serves a further block, here with the same bytes at Commit and Score.
    let next = blocks.iter().rev().find_map(|(b, block)| Some((*b, w.first_call(block)?)));
    let (b, (k, pick, request)) = next.unwrap();
    let gain = gain(w, &uses[0], &(unmasked(w, &mut one, b, k, &request), pick));
    report(&format!("{row}, control, two blocks of one process"), &gain, expected[2]);
}

#[test]
fn two_uses_on_one_approval_give_the_key_at_8_of_8() {
    beside_cheaters(
        &World::dealt(8, Seeds::Fixed("attacks-glaze/copies-uses")),
        ["second pass in called block 1, share true, forgery true", "Some(Coordinator)", "no short quotient"],
    );
}

#[test]
fn two_uses_on_one_approval_give_the_key_at_5_of_7() {
    beside_cheaters(
        &World::big(5, 7, Seeds::Fixed("attacks-glaze/copies-uses")),
        ["second pass in called block 1, share true, forgery true", "Some(Coordinator)", "no short quotient"],
    );
}

/// All eight are copied, and each branch signs a message of its own. It counts the attempts that pass on the first
/// message and those that pass on both. If pairs are asked for, it signs the called attempts that pass again, and ends
/// with so many pairs of signatures.
fn two_messages(pools: u64, blocks: usize, pairs: usize, commit: u64) -> (usize, usize, Vec<bool>) {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/copies-messages"));
    let (g, mut first, mut both, mut forged) = (&w.group, 0, 0, vec![]);
    for pool in 0..pools {
        let (id, coins) = w.coins(pool, blocks);
        let (ready, mut one) = Ready::new(&w, id, coins);
        let mut two = copies(&ready);
        for b in 0..blocks {
            let x = w.scored(&mut one, &id, b, APPROVED, |_| 0, |_| 0).unwrap();
            let y = w.scored(&mut two, &id, b, OTHER, |_| commit, |_| 1).unwrap();
            let passes = |block: &Scored, k| in_window(g, &sent(block, k));
            first += (0..12).filter(|&k| passes(&x, k)).count();
            both += (0..12).filter(|&k| passes(&x, k) && passes(&y, k)).count();
            let called = w.first_call(&x).filter(|_| pairs > 0);
            let Some(((_, pick, request), (pick2, request2))) =
                called.and_then(|c| w.call(&y, c.0).map(|d| (c, d)))
            else {
                continue;
            };
            let sig = combine(g, &pick, &release(&mut one, &request).unwrap().1);
            let sig2 = combine(g, &pick2, &release(&mut two, &request2).unwrap().1);
            let (Some(sig), Some(sig2)) = (sig, sig2) else { continue };
            // The reader holds the public key and the two signatures.
            let s1 = algebra::from_signatures(&sig, &sig2);
            let s1 = s1.map(|s| s.map(|p| p.map(|x| mldsa::ring::centre(x) as i64)));
            forged.push(s1.is_some_and(|s| forges(&g.public().pk, &s)));
            if forged.len() == pairs {
                break;
            }
        }
    }
    (first, both, forged)
}

#[test]
fn two_signatures_give_the_key_to_anyone() {
    let forged = two_messages(1, 8, 3, 0).2;
    report("all copied after Commit", &format!("forgeries {forged:?}"), "forgeries [true, true, true]");
}

#[test]
fn two_signatures_on_new_nonces_give_nothing() {
    let forged = two_messages(1, 8, 2, 1).2;
    report("control, new bytes at Commit", &format!("forgeries {forged:?}"), "forgeries [false, false]");
}

/// About seven minutes on eight cores.
#[test]
#[ignore]
fn the_rate_of_second_passes() {
    let (first, both, _) = two_messages(25, 16, 0, 0);
    report("8 of 8, 4,800 attempts", &format!("{both} of {first} pass again"), "376 of 429 pass again");
}

/// The chance of a second pass, if the totals of the scores on two challenges are normal with the correlation r. Given
/// totals x and y, both pass with a chance in proportion to exp(min(x, y)) - exp(max(x, y) - W).
fn second_pass(row: &Row, r: f64) -> f64 {
    let half = row.b as f64 / 1e4 * (row.t as f64 * (1.0 - r) / 2.0).sqrt();
    let density = |i: usize| (-(half * (i as f64 + 0.5) / 1e3).powi(2) / 2.0).exp();
    let within = (0..1000).map(density).sum::<f64>() * half / 1e3 * (2.0 / std::f64::consts::PI).sqrt();
    let top = (-3.5f64).exp();
    (1.0 - within - top * (1.0 + within)) / (1.0 - top)
}

/// The correlation is the part of B^2 that the pad of the score takes on the key at 8 of 8. All rows take this value.
#[test]
fn the_computed_rate_of_second_passes() {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/copies-messages"));
    let square = |k: &glaze::session::Key| k.tested.kappa.iter().map(|x| x * x).sum::<i64>() as f64;
    let r =
        1.0 - 49.0 * w.stores.iter().map(square).sum::<f64>() / 8.0 / (w.group.derived().b as f64).powi(2);
    let rates = ROWS.iter().map(|row| format!("{} of {} {:.2}", row.t, row.n, second_pass(row, r)));
    let expected = "5 of 7 0.90, 6 of 9 0.87, 7 of 10 0.85, 8 of 12 0.83, 9 of 13 0.81, 11 of 15 0.77, \
        13 of 19 0.72, 14 of 20 0.71, 8 of 8 0.87, 12 of 12 0.82, 16 of 16 0.77, 20 of 20 0.72";
    report(&format!("computed, correlation {r:.2}"), &rates.collect::<Vec<_>>().join(", "), expected);
}

/// All eight are copied, and one message is approved. The coordinator moves a cell of the padded sums.
#[test]
fn the_coordinator_needs_one_message() {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/copies-sums"));
    let (g, (id, coins)) = (&w.group, w.coins(0, 4));
    let (ready, mut one) = Ready::new(&w, id, coins);
    let mut two = copies(&ready);
    for b in 0..4 {
        let block = w.scored(&mut one, &id, b, APPROVED, |_| 0, |_| 0).unwrap();
        let Some((k, pick, request)) = w.first_call(&block) else { continue };
        let mut again = moved(g, &block, k, 0);
        each(&mut two, |i, x| x.commit(&head(&id, b), &w.bytes("commit", i, 0))).unwrap();
        each(&mut two, |_, x| x.reveal(&again.reveal, APPROVED)).unwrap();
        again.scores = each(&mut two, |i, x| x.score(&again.request, &w.bytes("score", i, 1))).unwrap();
        let Some((pick2, request2)) = w.call(&again, k) else { continue };
        let refusals = each(&mut one, |_, x| Ok(x.reveal(&again.reveal, APPROVED).is_err())).unwrap();
        let (z, z2) = (release(&mut one, &request).unwrap().1, release(&mut two, &request2).unwrap().1);
        let s1 = quotient(1, &bare(&z, None), &pick, &bare(&z2, None), &pick2);
        let outcome = format!("block {b}, forgery {}", s1.is_some_and(|s| forges(&g.public().pk, &s)));
        report("all copied after Commit, a moved cell", &outcome, "block 0, forgery true");
        let count = refusals.iter().filter(|&&x| x).count();
        return report(
            "control, no copy",
            &format!("{count} of 8 refuse the second Reveal"),
            "8 of 8 refuse the second Reveal",
        );
    }
    panic!("no second pass");
}

/// Place 0 is copied after Commit, place 7 is good and runs once, and the six others cheat. The coins are moved into
/// the window. The list of this copy holds the true root of place 7, so Answer wants its proof on the second content.
#[test]
fn beside_a_good_signer_a_copy_after_commit_does_not_answer() {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/copies-good"));
    let (g, (id, mut coins)) = (&w.group, w.coins(0, 1));
    honest::into_window(&mut coins);
    let (ready, mut one) = Ready::new(&w, id, coins);
    let block = w.scored(&mut one, &id, 0, APPROVED, |_| 0, |_| 0).unwrap();
    let proofs = release(&mut one, &w.call(&block, 0).unwrap().1).unwrap().0;
    for rewritten in [false, true] {
        let (again, mut two) = (moved(g, &block, 0, 0), vec![]);
        two.extend((0..7).map(|i| ready.copy_committed(i, 0..1)));
        each(&mut two, |_, x| x.reveal(&again.reveal, APPROVED)).unwrap();
        let scores = each(&mut two, |i, x| x.score(&again.request, &w.bytes("score", i, 1))).unwrap();
        let mut list: Vec<Fp> = scores.iter().map(|x| fp(x)).collect();
        list.push(listed(g, 0, list.iter().fold(Fp::ZERO, |x, &y| x + y))[1]);
        let mut shown = each(&mut two, |_, x| x.prove(&prove(&id, 0, 0, &list))).unwrap();
        let mut old = proofs[7].clone();
        if rewritten {
            old[..66].copy_from_slice(&shown[0][..66]);
            old[66..72].copy_from_slice(&bytes(&list[7..]));
        }
        shown.push(old);
        let refusal = two[0].answer(&answer(&head(&id, 0), &shown, 0)).err();
        let (play, expected) = match rewritten {
            false => ("the recorded proof of place 7", "Some(Nobody)"),
            true => ("the same under the new view", "Some(Party(7))"),
        };
        report(play, &format!("{refusal:?}"), expected);
    }
}

/// The same parties, with copies made after Pool1. The adversary lists a stand-in for place 7, which it builds from
/// the store of place 6 and coins of its own. It passes the check in a second try, and two copies answer on one nonce.
#[test]
fn beside_a_good_signer_the_masks_do_not_cancel() {
    let w = World::dealt(8, Seeds::Fixed("attacks-glaze/copies-masks"));
    let (g, (id, coins)) = (&w.group, w.coins(0, 2));
    let ready = Ready::new(&w, id, coins).0;
    let mut x = w.process(0, &id, &ready.coins);
    let first = x.pool_start(&ready.pool.start, &w.bytes("pool", 0, 0)).unwrap();
    let found = second_toss(&ready, &mut x, 0, &first).unwrap();
    let middle = Fp::from_i64(g.derived().level + g.derived().window / 2);
    let with_stand_in = || {
        let mut key = load(g, &w.stores[6]);
        key.id = 7;
        key.pairs =
            (0..8).map(|l| if l % 7 == 0 { [1 + l as u8; 32] } else { w.stores[l].pairs[7] }).collect();
        let e = |k: usize| (1..7).fold(middle - found[k], |e, l| e - ready.coins.shares[l][k].e);
        let zero = [Fp::ZERO; 3];
        let coin = |k| Coin { e: e(k), mu: [Fp::ZERO; 4], key: zero, macs: [zero; 5] };
        let (name, far) = (group_digest(g), far(g.derived().level, g.derived().window));
        let mut s: Vec<Signer> = (0..7).map(|i| w.process(i, &id, &ready.coins)).collect();
        s.push(Signer::new(g.clone(), key));
        let coins = (0..24).map(coin).collect();
        s[7].take_coins(Coins::new(id, w.set.clone(), 7, name, g.row().chain, far, None, coins));
        s
    };
    let failed = try_pool(&w, &mut with_stand_in(), &id, [0, 1], Fp::ZERO, None);
    let mut uses = vec![];
    for n in [2, 3] {
        let mut s = with_stand_in();
        try_pool(&w, &mut s, &id, [0, 2], Fp::ZERO, Some(&failed)).verdict.unwrap();
        // The second process at place 0 is a copy of the first one, made after Commit.
        let block = w.scored(&mut s, &id, 0, APPROVED, |i| if i == 0 { 1 } else { n }, |_| n).unwrap();
        let (pick, request) = w.call(&block, 0).unwrap();
        let (proofs, responses) = release(&mut s, &request).unwrap();
        uses.push((pick, proofs[0][..64].to_vec(), responses));
    }
    let share = |end: usize| {
        let z = |n: usize| bare(&uses[n].2[..1], Some(&masks(&w, 1..end, &uses[n].1, 0)));
        quotient(1, &z(0), &uses[0].0, &z(1), &uses[1].0).is_some_and(|s| s == w.first_parts(0..1))
    };
    let (first, six, seven) = (failed.verdict, share(7), share(8));
    let outcome = format!("first check {first:?}; share by six pair keys {six}, by all seven {seven}");
    let expected = "first check Err(Nobody); share by six pair keys false, by all seven true";
    report("two answers on one nonce", &outcome, expected);
}
