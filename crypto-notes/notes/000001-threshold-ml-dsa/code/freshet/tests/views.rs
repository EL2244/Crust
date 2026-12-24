//! Whole views over the ideal dealer.
mod common;
use common::lie::*;
use common::*;
use freshet::lock::value_at;
use freshet::{Abort, Claim, Shares, label};
use harness::seed::Seeds;

const SIZES: [usize; 8] = [4, 5, 7, 10, 13, 16, 25, 37];

#[test]
fn calm_views_sign_at_the_quorum() {
    for n in SIZES.into_iter().chain([64, 100, 128]) {
        let c = committee(n, Seeds::Fixed("calm"));
        let mut s = session(&c, 8, 4);
        for view in FIRST..FIRST + 8 {
            let m = message(view, b"block");
            let mut voters = c.all();
            voters.rotate_left(7 * view as usize % n);
            let (notarization, read) = notarize(&c, &mut s, &m, &voters, |_, _| ()).unwrap();
            assert_eq!(read, c.setting.t);
            let opened = open(&c, &m, &notarization);
            let made = finalize(&c, &mut s, &m, &opened, &voters, |_, _| ()).unwrap();
            assert_eq!((made.read, made.decodings), (c.setting.t, 0));
            assert_final(&s, &m, &made.bytes);
        }
    }
}

#[test]
fn each_quorum_gives_the_same_salt_and_signature_and_one_vote_less_gives_none() {
    for n in [4, 10, 25] {
        let c = committee(n, Seeds::Fixed("quorums"));
        let (mut s, t, m) = (session(&c, 1, 1), c.setting.t, message(FIRST, b"block"));
        let first = first_votes(&mut s, &m, &c.all());
        let low = gather_first(&c, &s.table.tab, &m, &first[..t].to_vec()).1.unwrap().0;
        let high = gather_first(&c, &s.table.tab, &m, &first[n - t..].to_vec()).1.unwrap().0;
        assert_eq!(low[..c.setting.claim_len()], high[..c.setting.claim_len()]);
        assert!(gather_first(&c, &s.table.tab, &m, &first[..t - 1].to_vec()).1.is_none());
        let opened = open(&c, &m, &high);
        let second = second_votes(&mut s, &m, &opened, &c.all());
        let made = |votes: &[(usize, Vec<u8>)]| gather_second(&s.table, &m, &opened, &votes.to_vec(), 0).1;
        assert_eq!(made(&second[..t]).unwrap().bytes, made(&second[n - t..]).unwrap().bytes);
        assert!(made(&second[..t - 1]).is_none());
    }
}

/// One view in which the first f parties to be read lie as told. It gives the votes read for each certificate.
fn beside_liars(n: usize, rows: bool, shares: bool, coins: u8) -> (usize, Final) {
    let c = committee(n, Seeds::Fixed("liars"));
    let (mut s, f, m) = (session(&c, 1, 1), c.setting.f, message(FIRST, b"block"));
    let mut all = c.all();
    all.rotate_left(coins as usize % n);
    let (liars, honest) = all.split_at(f);
    let dig = label::digest(&s.table.tab, &m);
    let mut votes = first_votes(&mut s, &m, &all);
    if rows {
        false_rows(&c.setting, &dig, 0, &mut votes, liars, &honest[..f]);
    }
    let (gathered, notarization) = gather_first(&c, &s.table.tab, &m, &votes);
    let (notarization, read) = notarization.unwrap();
    let mut named = if rows { liars.to_vec() } else { Vec::new() };
    named.sort();
    assert_eq!(gathered.tally.false_rows(&c.setting), named);
    let opened = open(&c, &m, &notarization);
    let mut votes = second_votes(&mut s, &m, &opened, &all);
    if rows {
        false_rows(&c.setting, &dig, 1, &mut votes, liars, &honest[..f]);
    }
    if shares {
        false_shares(&c.setting, &mut votes, liars, &honest[..c.setting.degree]);
    }
    let made = gather_second(&s.table, &m, &opened, &votes, coins).1.unwrap();
    assert_final(&s, &m, &made.bytes);
    (read, made)
}

#[test]
fn false_rows_delay_each_certificate_to_the_last_honest_vote() {
    for n in SIZES {
        let (read, made) = beside_liars(n, true, false, 1);
        assert_eq!((read, made.read, made.decodings), (n, n, 0));
    }
}

#[test]
fn false_shares_on_a_rival_polynomial_are_set_aside() {
    for n in SIZES.into_iter().chain([100]) {
        let (t, f) = (n - (n - 1) / 3, (n - 1) / 3);
        for (rows, coins) in [(false, 1), (false, 2), (true, 3)] {
            let (read, made) = beside_liars(n, rows, true, coins);
            assert_eq!((read, made.read, made.missed.len()), (if rows { n } else { t }, n, f));
        }
    }
}

#[test]
fn each_receiver_finds_the_true_shares_and_searches_once() {
    for (n, most) in [(4, 5), (7, 22), (13, 716), (19, 3877), (25, 1431)] {
        let c = committee(n, Seeds::Fixed("certain"));
        let (mut s, f, all, m) = (session(&c, 1, 1), c.setting.f, c.all(), message(FIRST, b"block"));
        let opened = open(&c, &m, &notarize(&c, &mut s, &m, &all, |_, _| ()).unwrap().0);
        let mut votes = second_votes(&mut s, &m, &opened, &all);
        false_shares(&c.setting, &mut votes, &all[..f], &all[f..f + c.setting.degree]);
        let mut counts = std::collections::BTreeSet::new();
        for coins in 0..200 {
            let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
            votes[..n - 1].iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
            assert!(shares.assemble(&s.table, &opened, &[coins; 32], &all).is_none());
            let spent = shares.decodings;
            assert!(shares.assemble(&s.table, &opened, &[coins; 32], &all).is_none());
            assert_eq!(shares.decodings, spent);
            shares.add(&c.setting, n, &votes[n - 1].1).unwrap();
            assert!(shares.assemble(&s.table, &opened, &[coins; 32], &all).is_some());
            assert!(shares.decodings - spent <= most);
            counts.insert(shares.decodings);
        }
        assert!(counts.len() > 2, "the guesses follow the coins");
    }
}

#[test]
fn steering_lowers_the_count_of_hints() {
    let c = committee(25, Seeds::Fixed("steering"));
    let mut s = session(&c, 64, 64);
    let mut hints = 0;
    for view in FIRST..FIRST + 64 {
        let m = message(view, b"block");
        let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
        let made = finalize(&c, &mut s, &m, &opened, &c.all(), |_, _| ()).unwrap();
        hints += usize::from(made.bytes[made.bytes.len() - 1]);
    }
    assert!(hints < 64 * 33, "41 in the mean with no steering");
}

#[test]
fn suspects_at_the_end_of_the_order_cost_no_search() {
    let c = committee(25, Seeds::Fixed("suspects"));
    let (mut s, m) = (session(&c, 1, 1), message(FIRST, b"block"));
    let (all, dig) = (c.all(), label::digest(&s.table.tab, &m));
    let (notarization, _) = notarize(&c, &mut s, &m, &all, |_, _| ()).unwrap();
    let opened = open(&c, &m, &notarization);
    let mut votes = second_votes(&mut s, &m, &opened, &all);
    false_rows(&c.setting, &dig, 1, &mut votes, &all[..8], &all[8..16]);
    false_shares(&c.setting, &mut votes, &all[..8], &all[8..20]);
    for (order, cheap) in [(all.iter().rev().copied().collect::<Vec<_>>(), true), (all.clone(), false)] {
        let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
        votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
        assert!(shares.assemble(&s.table, &opened, &[4; 32], &order).is_some());
        assert_eq!((shares.tally.tests == 1, shares.decodings == 0), (cheap, cheap));
    }
}

#[test]
fn the_search_bears_collisions_on_tags_and_blames_no_honest_row() {
    for n in [7, 10, 25] {
        let c = committee(n, Seeds::Fixed("collisions"));
        let (mut s, p, all, m) = (session(&c, 1, 1), &c.setting, c.all(), message(FIRST, b"block"));
        let (f, dig, tags) = (p.f, label::digest(&s.table.tab, &m), row_at(0) + p.row_len());
        let mut votes = first_votes(&mut s, &m, &all);
        false_rows(p, &dig, 0, &mut votes, &all[..f], &all[f..2 * f]);
        let mut accusing = votes.clone();
        accusing[..f].iter_mut().for_each(|v| v.1[tags + 10 * f..].iter_mut().for_each(|b| *b ^= 1));
        let (rows, made) = gather_first(&c, &s.table.tab, &m, &accusing);
        assert_eq!((rows.tally.false_rows(p), made.unwrap().1), (all[..f].to_vec(), n));
        // All but f / 2 + 1 honest voters accept the false rows.
        for i in 2 * f + 1..=p.t + f - (f / 2 + 1) {
            for j in 1..=f {
                let value = value_at(&row_of(p, 0, &votes[j - 1].1), i);
                let tag = label::tag(&dig, 0, &votes[i - 1].1[32..48], i as u8, j as u8, &value);
                votes[i - 1].1[tags + 10 * (j - 1)..tags + 10 * j].copy_from_slice(&tag);
            }
        }
        assert!(gather_first(&c, &s.table.tab, &m, &votes).1.is_some());
    }
}

#[test]
fn false_checks_and_false_tags_stop_no_quorum() {
    for n in [4, 10, 25] {
        let c = committee(n, Seeds::Fixed("checks"));
        let (mut s, f) = (session(&c, 2, 2), c.setting.f);
        let spoil = |at: usize, len: usize| {
            move |i: usize, vote: &mut Vec<u8>| {
                vote[at..at + len].iter_mut().for_each(|b| *b ^= u8::from(i <= f))
            }
        };
        let m = message(FIRST, b"checks");
        let (notarization, read) = notarize(&c, &mut s, &m, &c.all(), spoil(0, 1)).unwrap();
        let both = |i: usize, vote: &mut Vec<u8>| {
            spoil(0, 1)(i, vote);
            spoil(vote.len() - 700, 1)(i, vote);
        };
        let made = finalize(&c, &mut s, &m, &open(&c, &m, &notarization), &c.all(), both).unwrap();
        assert_eq!((read, made.read, made.decodings), (n, n, 0));
        let m = message(FIRST + 1, b"tags");
        let tags = |lock| spoil(row_at(lock) + c.setting.row_len(), 10 * n);
        let (notarization, read) = notarize(&c, &mut s, &m, &c.all(), tags(0)).unwrap();
        let made = finalize(&c, &mut s, &m, &open(&c, &m, &notarization), &c.all(), tags(1)).unwrap();
        assert_eq!((read, made.read), (c.setting.t, c.setting.t));
    }
}

#[test]
fn an_equivocating_leader_notarizes_one_block_at_most() {
    for n in [4, 10, 25] {
        let c = committee(n, Seeds::Fixed("split"));
        let (mut s, f, all) = (session(&c, 2, 2), c.setting.f, c.all());
        for (view, more) in [(FIRST, 0), (FIRST + 1, 1)] {
            let (left, right) = (message(view, b"left"), message(view, b"right"));
            let mut on_left = first_votes(&mut s, &left, &all[..2 * f + more]);
            let mut on_right = first_votes(&mut s, &right, &all[2 * f + more..3 * f + more]);
            // The corrupt parties vote on both sides, from a second copy of their state.
            let mut copies = session(&c, 2, 2);
            on_right.extend(first_votes(&mut copies, &right, &all[..f]));
            assert_eq!(gather_first(&c, &s.table.tab, &left, &on_left).1.is_some(), more == 1);
            assert!(gather_first(&c, &s.table.tab, &right, &on_right).1.is_none());
            // Rows for the other block do not fill a quorum.
            on_left.truncate(2 * f);
            on_left.extend(on_right[..f].to_vec());
            assert!(gather_first(&c, &s.table.tab, &left, &on_left).1.is_none());
        }
    }
}

#[test]
fn a_false_polynomial_that_fits_f_honest_checks_is_refused() {
    for n in [4, 10, 25] {
        let c = committee(n, Seeds::Fixed("false"));
        let (mut s, f, all, m) = (session(&c, 1, 1), c.setting.f, c.all(), message(FIRST, b"block"));
        let votes = first_votes(&mut s, &m, &all);
        let (mut rows, _) = gather_first(&c, &s.table.tab, &m, &votes);
        let poly = rows.tally.open(&c.setting, &all).unwrap().to_vec();
        let check = |poly: &[_]| {
            let bytes = forged(&c, &s.table.tab, &m, poly, &votes[f..2 * f + 1].to_vec(), &all[..f]);
            Claim::check(&c.setting, &c.members, &m, &bytes).err()
        };
        let false_one = bent(&poly, &all[f..2 * f], &element(1));
        assert_eq!(value_at(&false_one, f + 1), value_at(&poly, f + 1));
        assert_eq!((check(&poly), check(&false_one)), (None, Some(Abort::Signature)));
    }
}

#[test]
fn a_spoiled_nonce_gives_no_signature_at_small_cost() {
    for n in [4, 10, 25] {
        let c = committee(n, Seeds::Fixed("spoiled"));
        let dealer = dealer(&c, 2);
        let mut made = views(&dealer, 2, 16);
        let cut = c.setting.record_len() - c.setting.share_len();
        for i in 0..n {
            let other = made[1].records[i][cut..].to_vec();
            made[0].records[i][cut..].copy_from_slice(&other);
        }
        let mut s = close(&c, dealer, &made);
        for (view, signs) in [(FIRST, false), (FIRST + 1, true)] {
            let m = message(view, b"block");
            let (notarization, _) = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap();
            let opened = open(&c, &m, &notarization);
            let votes = second_votes(&mut s, &m, &opened, &c.all());
            let (shares, made) = gather_second(&s.table, &m, &opened, &votes, 0);
            assert_eq!(made.is_some(), signs);
            assert!(shares.decodings <= 2 * (c.setting.f + 1));
        }
    }
}

#[test]
fn finalize_votes_may_come_before_the_notarization() {
    let c = committee(10, Seeds::Fixed("early"));
    let mut s = session(&c, 2, 2);
    let [(m, opened), (_, other)] = [FIRST, FIRST + 1].map(|view| {
        let m = message(view, b"block");
        let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
        (m, opened)
    });
    let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
    second_votes(&mut s, &m, &opened, &c.all())
        .iter()
        .for_each(|(i, v)| shares.add(&c.setting, *i, v).unwrap());
    assert!(shares.assemble(&s.table, &other, &[0; 32], &c.all()).is_none());
    assert_final(&s, &m, &shares.assemble(&s.table, &opened, &[0; 32], &c.all()).unwrap().0);
}

#[test]
fn the_order_may_be_short_or_hold_strangers() {
    let c = committee(7, Seeds::Fixed("order"));
    let (mut s, m) = (session(&c, 1, 1), message(FIRST, b"block"));
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    let votes = second_votes(&mut s, &m, &opened, &c.all());
    for order in [vec![], vec![0, 9, 300, 2, 2, 2, 2, 2], vec![7, 7, 1]] {
        let mut shares = Shares::new(&c.setting, &s.table.tab, &m);
        votes.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
        assert_final(&s, &m, &shares.assemble(&s.table, &opened, &[0; 32], &order).unwrap().0);
    }
}
