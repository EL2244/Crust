//! Each refusal beside a call that passes.
mod common;
use common::lie::*;
use common::*;
use freshet::dealer::Dealer;
use freshet::decode::{evaluate, nearest};
use freshet::members::{head, retirement, signers};
use freshet::setting::{KEY_FIRST, KEY_SECOND, NONCE_FIRST};
use freshet::table::{ENTRY_LEN, Entry};
use freshet::{Abort, Carded, Claim, Members, PK_LEN, Rows, Setting, Shares, Table, Terms, card};
use harness::seed::{Seeds, fixed};
use mldsa::Q;
use range_keys::share::{inner, lagrange};

fn ten(views: usize, span: usize) -> (Committee, Session) {
    let c = committee(10, Seeds::Fixed("refusals"));
    let s = session(&c, views, span);
    (c, s)
}

#[test]
fn settings_lie_between_4_and_128_and_a_quorum_fixes_a_share() {
    assert!(Setting::new(3).is_err() && Setting::new(129).is_err());
    for n in 4..=128 {
        let s = Setting::new(n).unwrap();
        assert!(s.degree < s.t && s.slots * s.groups >= 5 && s.slots <= s.f + 1);
    }
    let sizes = |n| Setting::new(n).map(|s| (3309 + s.first_len(), s.second_len())).unwrap();
    assert_eq!(
        [4, 10, 25, 37, 100].map(sizes),
        [(3449, 2340), (3561, 1716), (3841, 1260), (4065, 1484), (5241, 2660)]
    );
}

#[test]
fn a_party_casts_one_notarize_vote_in_a_view_in_either_form() {
    let (_, mut s) = ten(3, 3);
    let (party, table) = (&mut s.holdings[0], &s.table);
    let vote = party.notarize(table, &message(FIRST, b"one")).unwrap();
    assert_eq!(party.notarize(table, &message(FIRST, b"one")), Ok(vote));
    assert_eq!(party.notarize(table, &message(FIRST, b"two")), Err(Abort::Voted));
    assert_eq!(party.pass(table, FIRST), Err(Abort::Voted));
    assert_eq!((party.pass(table, FIRST + 1), party.pass(table, FIRST + 1)), (Ok(()), Ok(())));
    assert_eq!(party.notarize(table, &message(FIRST + 1, b"one")), Err(Abort::Voted));
    assert_eq!(party.pass(table, FIRST + 3), Ok(()));
    assert!(party.notarize(table, &message(FIRST + 2, b"two")).is_ok());
}

#[test]
fn a_party_casts_one_finalize_vote_in_a_view_in_either_form() {
    let (c, mut s) = ten(1, 1);
    let m = message(FIRST, b"block");
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    assert_eq!(s.holdings[0].pass_final(&s.table, FIRST), Ok(()));
    assert_eq!(s.holdings[0].finalize(&s.table, &m, &opened), Err(Abort::Voted));
    assert!(s.holdings[1].finalize(&s.table, &m, &opened).is_ok());
    assert_eq!(s.holdings[1].pass_final(&s.table, FIRST), Err(Abort::Voted));
    assert_eq!(s.holdings[1].pass_final(&s.table, FIRST + 1), Ok(()));
}

#[test]
fn votes_need_a_view_of_the_terms_with_a_nonce() {
    let c = committee(10, Seeds::Fixed("refusals"));
    let dealer = dealer(&c, 2);
    let mut made = views(&dealer, 2, 1);
    made[1].entry.clear();
    Entry::put_none(&mut made[1].entry);
    let mut s = close(&c, dealer, &made);
    let mut vote = |m: &[u8]| s.holdings[0].notarize(&s.table, m).err();
    assert_eq!(vote(&message(FIRST, b"")), None);
    for view in [0, FIRST - 1, FIRST + 1, FIRST + 2, u64::MAX] {
        assert_eq!(vote(&message(view, b"")), Some(Abort::View));
    }
    let m = message(FIRST, b"");
    for other in [&m[..7], &m[..12], &[&m[..9], b"mote"].concat(), &[&m[..8], b"\x05note."].concat()] {
        assert_eq!(vote(other), Some(Abort::Message));
    }
}

#[test]
fn a_holding_serves_its_own_table_alone() {
    let (c, mut s) = ten(1, 1);
    let stranger = committee(10, Seeds::Fixed("stranger"));
    let mut other = session(&stranger, 1, 1);
    let m = message(FIRST, b"block");
    let own = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    let foreign = open(&stranger, &m, &notarize(&stranger, &mut other, &m, &c.all(), |_, _| ()).unwrap().0);
    let party = &mut s.holdings[0];
    assert_eq!(party.notarize(&other.table, &m), Err(Abort::Table));
    assert_eq!(party.finalize(&s.table, &m, &foreign), Err(Abort::Table));
    assert_eq!(party.finalize(&other.table, &m, &foreign), Err(Abort::Table));
    assert_eq!(party.pass(&other.table, FIRST), Err(Abort::Table));
    assert_eq!(party.pass_final(&other.table, FIRST), Err(Abort::Table));
    assert_eq!(party.finalize(&s.table, &message(FIRST, b"other"), &own), Err(Abort::Message));
    assert!(party.finalize(&s.table, &m, &own).is_ok());
    let load = |table, change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = party.bytes().to_vec();
        change(&mut bytes);
        fresh(table, 1, &bytes).err()
    };
    assert_eq!(load(&s.table, &|_| ()), None);
    assert_eq!(load(&other.table, &|_| ()), Some(Abort::Table));
    assert_eq!(load(&s.table, &|b| b.push(0)), Some(Abort::Malformed));
    assert_eq!(load(&s.table, &|b| b[0] = 0), Some(Abort::Malformed));
    assert_eq!(load(&s.table, &|b| b[0] = 11), Some(Abort::Malformed));
}

#[test]
fn a_damaged_record_gives_no_vote_and_leaves_no_mark() {
    let (_, s) = ten(1, 1);
    let mut bytes = s.holdings[0].bytes().to_vec();
    bytes[record_at(&s.table, 0) + 25] = 0xff;
    let mut party = fresh(&s.table, 1, &bytes).unwrap();
    assert_eq!(party.notarize(&s.table, &message(FIRST, b"")), Err(Abort::Malformed));
    assert_eq!(party.pass(&s.table, FIRST), Ok(()));
}

#[test]
fn tallies_take_one_well_formed_vote_from_each_party() {
    let (c, mut s) = ten(1, 1);
    let m = message(FIRST, b"block");
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    let first = s.holdings[0].notarize(&s.table, &m).unwrap();
    let second = s.holdings[0].finalize(&s.table, &m, &opened).unwrap();
    let with = |vote: &[u8], at: usize| [&vote[..at], &[0xff; 3], &vote[at + 3..]].concat();
    let (mut rows, mut shares) =
        (Rows::new(&c.setting, &s.table.tab, &m), Shares::new(&c.setting, &s.table.tab, &m));
    for (i, vote) in
        [(1, &first[1..]), (1, &with(&first, row_at(0))), (0, &first), (11, &first), (1, &second)]
    {
        assert_eq!(rows.add(&c.setting, i, vote), Err(Abort::Malformed));
    }
    let high = with(&second, second.len() - 736);
    for (i, vote) in
        [(1, &second[1..]), (1, &with(&second, row_at(1))), (1, &high), (0, &second), (11, &second)]
    {
        assert_eq!(shares.add(&c.setting, i, vote), Err(Abort::Malformed));
    }
    assert_eq!((rows.add(&c.setting, 1, &first), shares.add(&c.setting, 1, &second)), (Ok(()), Ok(())));
    let again = (rows.add(&c.setting, 1, &first), shares.add(&c.setting, 1, &second));
    assert_eq!(again, (Err(Abort::Voted), Err(Abort::Voted)));
}

#[test]
fn a_notarization_binds_message_table_polynomial_and_quorum() {
    let (c, mut s) = ten(1, 1);
    let m = message(FIRST, b"block");
    let (good, _) = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap();
    let check = |m: &[u8], change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = good.clone();
        change(&mut bytes);
        Claim::check(&c.setting, &c.members, m, &bytes).err()
    };
    let list = c.setting.claim_len();
    assert_eq!(check(&m, &|_| ()), None);
    assert_eq!(check(&message(FIRST, b"other"), &|_| ()), Some(Abort::Signature));
    for at in [0, 64, list - 26, list + 4, good.len() - 100] {
        assert_eq!(check(&m, &|b| b[at] ^= 1), Some(Abort::Signature));
    }
    // The value q is a second way to write zero.
    assert_eq!(check(&m, &|b| b[64..67].copy_from_slice(&Q.to_le_bytes()[..3])), Some(Abort::Malformed));
    assert_eq!(check(&m, &|b| b.truncate(list - 1)), Some(Abort::Malformed));
    assert_eq!(check(&m, &|b| b.truncate(b.len() - 3309)), Some(Abort::Malformed));
    assert_eq!(check(&m, &|b| b[list + 1] = 9), Some(Abort::Malformed));
    assert_eq!(check(&m, &|b| b[list + 2] ^= 0x81), Some(Abort::Signature));
    assert_eq!(check(&m, &|b| (b[list + 2], b[list + 3]) = (0x3f, 0x04)), Some(Abort::Malformed));
}

#[test]
fn lists_and_members_have_one_form() {
    let (c, _) = ten(1, 1);
    let body = retirement(&[5; 64]);
    let list = c.list(&[2, 3, 9, 10], |_| body.clone());
    assert_eq!(signers(&c.setting, 4, &list), Some(vec![2, 3, 9, 10]));
    assert!(c.members.check(&c.setting, &body, 4, &list));
    assert!(!c.members.check(&c.setting, &body, 3, &list) && !c.members.check(&c.setting, &body, 11, &list));
    assert!(!c.members.check(&c.setting, &retirement(&[6; 64]), 4, &list));
    let moved = [&head(&c.setting, &[1, 3, 9, 10]), &list[4..]].concat();
    assert!(!c.members.check(&c.setting, &body, 4, &moved));
    assert_eq!(signers(&c.setting, 4, &[&[1], &list[1..]].concat()), None);
    assert_ne!(c.members.message(1, &body), c.members.message(2, &body));
    let signature = c.sign(2, &body);
    assert!(c.members.verify(2, &body, &signature));
    assert!(!c.members.verify(0, &body, &signature) && !c.members.verify(11, &body, &signature));
    let mut keys: Vec<u8> = c.identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    assert!(!Members::new(&c.setting, &[0; 61], &keys).unwrap().verify(2, &body, &signature));
    assert!(Members::new(&c.setting, &FRAME, &keys[1..]).is_err());
    keys.copy_within(..PK_LEN, 9 * PK_LEN);
    assert_eq!(Members::new(&c.setting, &FRAME, &keys).err(), Some(Abort::Members));
    for count in [0, 3] {
        assert!(!c.members.check(&c.setting, &body, count, &c.list(&c.all()[..count], |_| body.clone())));
    }
}

#[test]
fn a_table_has_rising_nonces_in_the_blocks_of_their_keys() {
    let (c, s) = ten(4, 2);
    let entries = s.table.bytes().len() - 4 * ENTRY_LEN;
    let decode = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = s.table.bytes().to_vec();
        change(&mut bytes);
        Table::decode(&c.setting, &bytes).err()
    };
    let numbered = |numbers: [u32; 4]| {
        decode(&|b| {
            for (v, x) in numbers.iter().enumerate() {
                b[entries + ENTRY_LEN * v..][..4].copy_from_slice(&x.to_be_bytes());
            }
        })
    };
    for good in [[0, 1, 2, 3], [1, u32::MAX, u32::MAX, 2], [u32::MAX; 4]] {
        assert_eq!(numbered(good), None);
    }
    for bad in [[0, 0, 2, 3], [1, 0, 2, 3], [0, 2, 3, u32::MAX], [0, u32::MAX, 1, 3], [0, 1, 2, 4]] {
        assert_eq!(numbered(bad), Some(Abort::Nonces));
    }
    assert_eq!(decode(&|b| b[entries + 4] = 0x1f), None);
    assert_eq!(decode(&|b| b[entries + 4] = 0x20), Some(Abort::Nonces));
    assert_eq!(decode(&|b| b[entries - 1] = 10), None);
    for last in [0, 6, 11] {
        assert_eq!(decode(&|b| b[entries - 1] = last), Some(Abort::Malformed));
    }
    for len in [0, 64, 65, 80, entries, s.table.bytes().len() - 1] {
        assert_eq!(decode(&|b| b.truncate(len)), Some(Abort::Malformed));
    }
    let count = |first, views, span| Terms::count(&c.setting, first, views, span).ok();
    assert_eq!(
        [count(0, 1, 1), count(0, 16384, 1024), count(u64::MAX - 3, 3, 2)],
        [Some(1), Some(16), Some(2)]
    );
    assert_eq!([count(0, 0, 1), count(0, 1, 0), count(0, 17, 1), count(0, 1, 1025)], [None; 4]);
    assert_eq!(count(u64::MAX - 2, 3, 2), None);
}

#[test]
fn a_table_names_its_number_of_parties_and_a_dealer_its_session() {
    let c = committee(6, Seeds::Fixed("six"));
    let s = session(&c, 1, 1);
    assert_ne!(Table::decode(&Setting::new(7).unwrap(), s.table.bytes()).unwrap().tab, s.table.tab);
    let keys = |note: &[u8], first| {
        let dealer = Dealer::new(&c.setting, &DOMAIN, &[1; 32], note, first, 1);
        let view = dealer.view(0, 1);
        dealer.close(&[view]).map(|(table, _)| Table::decode(&c.setting, &table).unwrap().terms.keys)
    };
    assert!(
        keys(b"a", 1) == keys(b"a", 1) && keys(b"a", 1) != keys(b"b", 1) && keys(b"a", 1) != keys(b"a", 2)
    );
    assert!(keys(&[0; 255], 1).is_ok() && keys(&[0; 256], 1).is_err());
}

#[test]
fn lots_have_the_widths_of_the_proof() {
    let width = |w: [i32; 6]| 12.8 * w.iter().map(|&x| f64::from(x * x)).sum::<f64>().sqrt();
    let second = |n| width(Setting::new(n).unwrap().nonce_second);
    let found =
        [width(KEY_FIRST), width(KEY_SECOND), width(NONCE_FIRST), second(37), second(64), second(100)];
    for (found, least) in found.iter().zip([90.5, 40.4, 8000.0, 2142.0, 1647.0, 1300.0]) {
        assert!(*found >= least && *found < 1.005 * least);
    }
}

#[test]
fn a_card_needs_more_than_f_vouches_on_its_own_terms() {
    let (c, s) = ten(1, 1);
    let body = card::statement(&c.members, &s.table.tab, &s.table.terms);
    let made = |count: usize| [&body[65..], &c.list(&c.all()[..count], |_| body.clone())].concat();
    let check = |count, card: &[u8]| Carded::check(&c.setting, &c.members, count, card).err();
    assert_eq!((check(4, &made(4)), check(7, &made(7))), (None, None));
    assert_eq!((check(3, &made(3)), check(4, &made(7))), (Some(Abort::Signature), Some(Abort::Signature)));
    for at in [0, 65, 76, 100] {
        let mut changed = made(4);
        changed[at] ^= 1;
        assert_eq!(check(4, &changed), Some(Abort::Signature));
    }
    assert_eq!(check(4, &made(4)[..500]), Some(Abort::Malformed));
    // The first four members keep their keys and places on another list, where their vouches do not count.
    let mut keys: Vec<u8> = c.identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    let on = |keys: &[u8]| {
        let members = freshet::Members::new(&c.setting, &FRAME, keys).unwrap();
        Carded::check(&c.setting, &members, 4, &made(4)).err()
    };
    assert_eq!(on(&keys), None);
    *keys.last_mut().unwrap() ^= 1;
    assert_eq!(on(&keys), Some(Abort::Signature));
}

#[test]
fn a_finalization_binds_view_block_salt_and_key() {
    let (c, mut s) = ten(2, 1);
    let m = message(FIRST, b"block");
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    let good = finalize(&c, &mut s, &m, &opened, &c.all(), |_, _| ()).unwrap().bytes;
    assert!(s.carded.verify(&m, &good));
    for other in
        [message(FIRST, b"other"), message(FIRST + 1, b"block"), message(FIRST + 2, b"block"), vec![0; 7]]
    {
        assert!(!s.carded.verify(&other, &good));
    }
    for at in [0, 47, 48, 200, good.len() - 1] {
        let mut changed = good.clone();
        changed[at] ^= 1;
        assert!(!s.carded.verify(&m, &changed));
    }
    assert!(!s.carded.verify(&m, &good[1..]) && !s.carded.verify(&m, &[]));
    // A signature that the key of one view makes on a view of another key, outside the terms or under another note does not count.
    let mut terms = s.table.terms.clone();
    let cases = [
        (FIRST, b"note", true),
        (FIRST - 1, b"note", false),
        (FIRST + 1, b"note", false),
        (FIRST, b"mote", false),
    ];
    for (first, note, passes) in cases {
        (terms.first, terms.note) = (first, note.to_vec());
        let (carded, _) = Carded::read(&c.setting, &card::front(&s.table.tab, &terms)).unwrap();
        assert_eq!(carded.verify(&m, &good), passes);
    }
}

/// The values of the polynomial that misses the fewest points, by trying each set of degree + 1 points.
fn by_trial(x: &[u32], y: &[u32], degree: usize) -> (usize, Vec<u32>) {
    let sets = (0u32..1 << x.len()).filter(|set| set.count_ones() as usize == degree + 1);
    let curve = |set: u32| {
        let pick = |v: &[u32]| (0..v.len()).filter(|k| set >> k & 1 == 1).map(|k| v[k]).collect::<Vec<_>>();
        let values: Vec<u32> = x.iter().map(|&at| inner(&lagrange(&pick(x), at), &pick(y))).collect();
        (values.iter().zip(y).filter(|(a, b)| a != b).count(), values)
    };
    sets.map(curve).min().unwrap()
}

#[test]
fn the_decoder_agrees_with_a_search_over_all_sets() {
    let s = Setting::new(40).unwrap();
    for case in 0..400 {
        let coins: [u8; 64] = fixed("decoder", case);
        let (len, wrong) = (1 + coins[0] as usize % 11, coins[1] as usize % 6);
        let degree = coins[2] as usize % len;
        let poly: Vec<u32> = (0..=degree).map(|k| coins[8 + k] as u32 % 4 * 2_000_003).collect();
        let x: Vec<u32> = (0..len).map(|k| ((7 * k + coins[3] as usize) % 40 + 1) as u32).collect();
        let mut y: Vec<u32> = x.iter().map(|&at| evaluate(&poly, at)).collect();
        (0..wrong).for_each(|k| y[coins[30 + k] as usize % len] = coins[40 + k] as u32);
        let (missed, values) = by_trial(&x, &y, degree);
        let found =
            nearest(&s, &x, &y, degree).map(|p| x.iter().map(|&at| evaluate(&p, at)).collect::<Vec<_>>());
        assert_eq!(found, (2 * missed + degree < len).then_some(values));
    }
}

#[test]
fn lists_need_the_setting_of_their_members() {
    let (c, thief) = (committee(7, Seeds::Fixed("seven")), committee(4, Seeds::Fixed("thief")));
    let (small, s) = (&thief.setting, session(&thief, 2, 2));
    let list = |by: &Committee, who: &[usize], body: &dyn Fn(usize) -> Vec<u8>| {
        let signed = who.iter().flat_map(|&i| by.sign(i, &body(i)));
        head(small, who).into_iter().chain(signed).collect::<Vec<u8>>()
    };
    let m = message(FIRST, b"block");
    let poly: Vec<_> = (0..small.f as u32 + 1).map(element).collect();
    let front =
        forged(&thief, &s.table.tab, &m, &poly, &Vec::new(), &[1, 2, 3])[..small.claim_len()].to_vec();
    let claim = Claim::read(small, &m, &front).unwrap();
    for (by, passes) in [(&c, false), (&thief, true)] {
        let body = card::statement(&by.members, &s.table.tab, &s.table.terms);
        let card = [&body[65..], &list(by, &[1, 2], &|_| body.clone())].concat();
        assert_eq!(Carded::check(small, &by.members, 2, &card).is_ok(), passes);
        let note = [&front[..], &list(by, &[1, 2, 3], &|i| claim.statement(i))].concat();
        assert_eq!(Claim::check(small, &by.members, &m, &note).is_ok(), passes);
    }
}

#[test]
fn a_notarization_read_under_another_setting_draws_no_share() {
    let c = committee(7, Seeds::Fixed("seven"));
    let (mut s, m) = (session(&c, 2, 2), message(FIRST, b"block"));
    for (n, passes) in [(4, false), (8, false), (7, true)] {
        let setting = Setting::new(n).unwrap();
        let front = [&s.table.tab[..], &vec![0; setting.claim_len() - 64]].concat();
        let opened = Claim::read(&setting, &m, &front).unwrap().accept();
        assert_eq!(s.holdings[0].finalize(&s.table, &m, &opened).is_ok(), passes);
    }
}

#[test]
fn tallies_refuse_a_setting_with_another_number_of_parties() {
    let (c, mut s) = ten(1, 1);
    let (m, all, tab) = (message(FIRST, b"block"), c.all(), s.table.tab);
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &all, |_, _| ()).unwrap().0);
    let second = second_votes(&mut s, &m, &opened, &all);
    let mut first = first_votes(&mut s, &m, &all);
    // Three liars show false rows and reject all others.
    let tags = row_at(0) + c.setting.row_len();
    false_rows(&c.setting, &freshet::label::digest(&tab, &m), 0, &mut first, &all[..3], &all[3..6]);
    first[..3].iter_mut().for_each(|v| v.1[tags + 30..].iter_mut().for_each(|b| *b ^= 1));
    for n in [4, 9, 11, 13] {
        let other = Setting::new(n).unwrap();
        let (mut rows, mut shares) = (Rows::new(&c.setting, &tab, &m), Shares::new(&c.setting, &tab, &m));
        assert_eq!(rows.add(&other, n, &vec![0; other.first_len()]), Err(Abort::Malformed));
        assert_eq!(shares.add(&other, n, &vec![0; other.second_len()]), Err(Abort::Malformed));
        first.iter().for_each(|(i, vote)| rows.add(&c.setting, *i, vote).unwrap());
        assert!(rows.open(&other, &all).is_none() && rows.tally.tests == 0);
        assert!(rows.open(&c.setting, &all).is_some() && rows.open(&other, &all).is_none());
        assert_eq!(
            (rows.tally.false_rows(&other), rows.tally.false_rows(&c.setting)),
            (vec![], vec![1, 2, 3])
        );
        // Shares that were gathered under another setting give no finalization on this table.
        let mut foreign = Shares::new(&other, &tab, &m);
        (1..=n).for_each(|i| foreign.add(&other, i, &vec![0; other.second_len()]).unwrap());
        assert!(foreign.assemble(&s.table, &opened, &[1; 32], &all).is_none());
        second.iter().for_each(|(i, vote)| shares.add(&c.setting, *i, vote).unwrap());
        assert!(shares.assemble(&s.table, &opened, &[1; 32], &all).is_some());
    }
}
