//! The masks K' of the dealer's tags (proofs/stateless-four.md, proof of Lemma 5). The cheater is E2, and so a prover.
mod signing;
use attacks_stateless::algebra::solve;
use attacks_stateless::cheater::{Cheater, forges_by_seven, summand};
use attacks_stateless::session::{E, Empty, play, roundings, session};
use attacks_stateless::{report, roomy};
use mldsa::ring::{add, mul, sub};
use nunatak_stateless::link::{Kind, decrypt};
use nunatak_stateless::pieces::commit_xi;
use nunatak_stateless::tags::{TAG_BYTES, Tag, decode};
use signing::common::SIGNS;
use signing::{Game, J, list};

const ROLES: [usize; 3] = [0, 2, J];

/// The dealer's tags on the first polynomial of xi' of each item. The dealer needs no fact and no message before it
/// sends them, so the cheater asks it alone.
fn tags_of(game: &Game, items: &[(u32, u32)]) -> Vec<Tag> {
    let s = session(Kind::Attempts, ROLES, &game.m, items);
    let ids = (&game.w.kd, &game.mu());
    let seen =
        play(ids, [&mut game.party(0), &mut Empty, &mut Empty], 2, &s, Default::default(), None, E + 2);
    let sent = seen.sent(E + 1, 0, 2).expect("the message with the tags");
    let plain = decrypt(&game.j.pair[0], &seen.views[E + 1], 0, J, sent).expect("a true link");
    let from = plain.len() - TAG_BYTES * (6 * items.len() + 5 * s.nonces().len());
    (0..items.len()).map(|i| decode(&plain, from + 6 * TAG_BYTES * i).expect("a tag")).collect()
}

/// Two tags on one nonce differ by chi_5 times a value that the prover knows, if they share their mask. With chi_5
/// the prover moves one value of step 6 out of the window of (T1), so that E1 takes the first pass for a failure and
/// answers the next attempt on the same nonce.
#[test]
fn pairs_of_tags_give_chi_and_then_the_key() {
    roomy(|| {
        let game = Game::with(&[(0, 0, SIGNS), (0, 1, SIGNS)]);
        let mut seen = Vec::new();
        for (from, count) in [(0, 16), (16, 16), (32, 16), (48, 16), (64, 1)] {
            let items: Vec<(u32, u32)> = list(4, count).iter().map(|&(nu, a)| (nu, from + a)).collect();
            let xi = |at| commit_xi(&summand(&game.j, Kind::Attempts, 2, &game.mu(), at))[..256].to_vec();
            seen.extend(items.iter().zip(tags_of(&game, &items)).map(|(&at, tag)| (at, xi(at), tag)));
        }
        let row = |r: usize| -> Vec<Vec<u32>> {
            let pair = |(at, x, tag): &((u32, u32), Vec<u32>, Tag)| {
                let base = seen.iter().find(|s| s.0 == (at.0, 0)).expect("attempt 0");
                (0..256).map(|k| sub(x[k], base.1[k])).chain([sub(tag[r], base.2[r])]).collect()
            };
            seen.iter().filter(|s| s.0.1 > 0).map(pair).collect()
        };
        let chi: Vec<Vec<u32>> = (0..9).map(|r| solve(row(r), 256).expect("full rank")).collect();
        let facts = game.round(&mut game.party(2), ROLES, 1, None).1;
        let first = game.attempt(&mut game.party(2), ROLES, &list(1, 2), &facts, None).1.passes();
        let by = sub(0, add(first[0].low[0], first[0].item.own[0]));
        let mut again = Cheater::new(&game.j, &roundings(&facts));
        again.six = Some(Box::new(|i, values, tag| {
            if i == 0 {
                values[0] = add(values[0], by);
                (0..9).for_each(|r| tag[r] = add(tag[r], mul(chi[r][0], by)));
            }
        }));
        let played =
            game.beside(&mut again, &mut game.party(2), ROLES, (Kind::Attempts, &list(1, 2)), &facts, None);
        let won = forges_by_seven(&game.j, &first, &again.passes());
        let outcome = format!("pairs {}, {}, forgery {won}", row(0).len(), played.end());
        report(
            "tags of attempts on one nonce",
            &outcome,
            "pairs 256, E1 refuses reply 8 (Tag), forgery false",
        );
    })
}
