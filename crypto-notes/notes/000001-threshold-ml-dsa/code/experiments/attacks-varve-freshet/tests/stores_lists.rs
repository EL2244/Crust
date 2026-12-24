//! Freshet beside second lists, false settings and identity keys that sign more than the four kinds of bodies. All
//! parties prepare sessions by the calls of the crate. A client checks cards against the first list.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "shared/freshet.rs"]
mod shared;
#[path = "shared/stores.rs"]
mod stores;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;

use attacks_varve_freshet::key::{passes, signs};
use attacks_varve_freshet::outcome;
use common::lie::{element, encoded};
use common::{Committee, FIRST, FRAME, committee, message};
use freshet::card::{front, salted, statement as vouch};
use freshet::lock::value_at;
use freshet::members::{Frame, head, retirement, signature};
use freshet::notarization::statement;
use freshet::prepare::party::hello;
use freshet::{Carded, Claim, Members, PK_LEN, Setting, Terms, label};
use harness::seed::Seeds;
use harness::stock::Signer;
use mldsa::{Set, SigningKey, hash};
use nilas::certificate::Identity;
use shared::Keys;
use stores::*;
use support::shape;

const SIZES: [usize; 3] = [4, 10, 25];
const TAB: [u8; 64] = [9; 64];

fn first_list(n: usize) -> Committee {
    committee(n, Seeds::Fixed("first list"))
}

/// A list of the adversary that holds the honest key of place h at the same place.
fn second_list(c: &Committee, h: usize, frame: &Frame) -> Committee {
    let mut other = committee(c.setting.n, Seeds::Fixed("second list"));
    other.identities[h - 1] = Identity::from_seed(Set::MlDsa65, &c.seeds.get("identity", h - 1, 0)).unwrap();
    let keys: Vec<u8> = other.identities.iter().flat_map(|i| i.public_key().to_vec()).collect();
    other.members = Members::new(&c.setting, frame, &keys).unwrap();
    other
}

fn session(c: &Committee, views: usize) -> Net {
    prepare(c, &shape(views, views, 2, 1), |_| ()).unwrap()
}

fn list(s: &Setting, mut signed: Vec<(usize, Vec<u8>)>) -> Vec<u8> {
    signed.sort();
    let (who, signatures): (Vec<_>, Vec<_>) = signed.into_iter().unzip();
    [head(s, &who), signatures.concat()].concat()
}

fn block() -> Vec<u8> {
    message(FIRST, b"a block with no vote")
}

/// A stock key of the thief, with terms that name it for the first view, and a tail of further keys.
fn own_key(tail: &[u8]) -> (Signer, Terms) {
    let key = Signer::from_seed(harness::stock::Set::MlDsa65, &[5; 32]);
    let keys = [&key.public_key(), tail].concat();
    let terms = Terms { note: b"note".to_vec(), first: FIRST, views: keys.len() / PK_LEN, span: 1, keys };
    (key, terms)
}

/// What a client makes of a card for the thief's key and of a finalization under this key.
fn client(s: &Setting, members: &Members, count: usize, card: &[u8], key: &Signer) -> String {
    let bytes = [vec![1; 48], key.sign(b"", &salted(&[1; 48], &block()))].concat();
    match Carded::check(s, members, count, card) {
        Ok(carded) => format!("the card passes, a forgery passes: {}", passes(&carded, &block(), &bytes)),
        Err(why) => format!("the card is refused ({why:?})"),
    }
}

/// The thief signs vouches with the keys that it holds, and fills the list with vouches from the true card.
#[test]
fn vote_keys_vouch_for_any_key() {
    let play = |n: usize, less: usize, recorded: bool| {
        let c = first_list(n);
        let (s, net, (key, terms)) = (&c.setting, session(&c, 1), own_key(&[]));
        let thief = Keys { c: &c, held: c.all()[n - (s.f + 1 - less)..].to_vec() };
        let count = if recorded { s.t } else { s.f + 1 };
        let (body, true_list) =
            (vouch(&c.members, &TAB, &terms), &net.card[net.card.len() - s.list_len(s.t)..]);
        let mut signed: Vec<_> = thief.held.iter().map(|&i| (i, thief.sign(i, &body))).collect();
        signed.extend((0..count - signed.len()).map(|j| (j + 1, signature(s, true_list, j).to_vec())));
        let verdict = client(s, &c.members, count, &[front(&TAB, &terms), list(s, signed)].concat(), &key);
        format!("N = {n}, keys {}, a reader of {count} vouches: {verdict}", thief.held.len())
    };
    let all = |n| [play(n, 0, false), play(n, 1, false), play(n, 0, true)];
    outcome("freshet-vouch-keys", &[4, 5, 10, 25].into_iter().flat_map(all).collect::<Vec<_>>());
}

/// Honest party 1 also stands on a second list, under the same note, where it vouches for a session. The thief adds
/// vouches of its f keys on the first list, and takes s1 from its holdings on the second.
#[test]
fn a_vouch_from_another_list() {
    let play = |n: usize, equal: bool| {
        let c = first_list(n);
        let (s, other) = (&c.setting, second_list(&c, 1, if equal { &FRAME } else { &[b'g'; 61] }));
        let net = session(&other, 1);
        let there = Thief::new(&other, &net, &c.all()[1..]);
        let here = Keys { c: &c, held: c.all()[n - s.f..].to_vec() };
        let body = vouch(&c.members, &net.table.tab, &net.table.terms);
        let mut signed: Vec<_> = here.held.iter().map(|&i| (i, here.sign(i, &body))).collect();
        signed.push((1, signature(s, &net.card[net.card.len() - s.list_len(s.t)..], 0).to_vec()));
        let card = [front(&net.table.tab, &net.table.terms), list(s, signed)].concat();
        let text = format!("N = {n}, {}", if equal { "equal frames" } else { "a frame for each list" });
        match Carded::check(s, &c.members, s.f + 1, &card) {
            Ok(carded) => {
                let gain = signs(&carded, &there.found.key(s).unwrap(), &block());
                format!("{text}: the card passes on the first list, a forgery passes: {gain}")
            }
            Err(why) => format!("{text}: the card is refused ({why:?})"),
        }
    };
    let both = |n| [play(n, true), play(n, false)];
    outcome("freshet-other-vouch", &SIZES.into_iter().flat_map(both).collect::<Vec<_>>());
}

/// The second list records a card that names the table of the first. The process of party 1 for the second list has
/// no state of that session, so it signs a retirement, which the thief joins with f of its own on the first list.
#[test]
fn a_retirement_from_another_list() {
    let play = |n: usize, equal: bool| {
        let c = first_list(n);
        let (s, net) = (&c.setting, session(&c, 1));
        let other = second_list(&c, 1, if equal { &FRAME } else { &[b'g'; 61] });
        let (tab, there) = (net.table.tab, Keys { c: &other, held: c.all()[1..].to_vec() });
        let body = vouch(&other.members, &tab, &net.table.terms);
        let signed = there.held[..s.t].iter().map(|&i| (i, there.sign(i, &body))).collect();
        let card = [front(&tab, &net.table.terms), list(s, signed)].concat();
        let recorded = Carded::check(s, &other.members, s.t, &card).unwrap();
        let here = Keys { c: &c, held: c.all()[n - s.f..].to_vec() };
        let mut signed: Vec<_> = here.held.iter().map(|&i| (i, here.sign(i, &retirement(&tab)))).collect();
        signed.push((1, other.sign(1, &retirement(&recorded.tab))));
        let gain = c.members.check(s, &retirement(&tab), s.f + 1, &list(s, signed));
        let frames = if equal { "equal frames" } else { "a frame for each list" };
        format!("N = {n}, {frames}: the session of the first list is retired: {gain}")
    };
    let both = |n| [play(n, true), play(n, false)];
    outcome("freshet-other-retirement", &SIZES.into_iter().flat_map(both).collect::<Vec<_>>());
}

/// One view is notarized, and e + 1 answers to its challenge are in. The last "slips" hosts then get other bytes from
/// "false_one", which they read under the setting and the list that "under" gives.
fn slipped(
    c: &Committee,
    slips: usize,
    under: (&Setting, &Members),
    false_one: impl Fn(&Net, &Thief, &[u8], &[u8]) -> Vec<u8>,
) -> String {
    let (s, all, mut net, m) = (&c.setting, c.all(), session(c, 2), message(FIRST, b"block"));
    let (mut thief, stores) = (Thief::new(c, &net, &all[..s.f]), net.stores());
    let votes = net.notarize(c, &m, &all[s.f..]);
    let one = notarization(s, &net.table, &m, &votes).unwrap();
    let two = false_one(&net, &thief, &m, &one);
    let first =
        [thief.finalize(&net.table, &m, &one), net.finalize(c, &m, &one, &all[s.f..s.n - slips])].concat();
    let mut votes = filed(&m, &challenge(&net.table, &m, &one), first);
    for i in s.n - slips + 1..=s.n {
        match net.hosts[i - 1].finalize_under(under, &net.table, &m, &two) {
            Ok(vote) => {
                let opened = Claim::check(under.0, under.1, &m, &two).unwrap();
                votes.extend(filed(&m, &opened.challenge(&net.table).unwrap().c, vec![(i, vote)]));
            }
            Err(why) => return format!("no finalize vote ({why:?})"),
        }
    }
    thief.read(&net.table, &votes);
    let gain = thief.signs(&net, &message(FIRST + 1, b"a block with no vote"));
    format!("honest shares {}, a forgery passes: {gain}", net.true_shares(&thief.found, &stores, &all[..s.f]))
}

/// Some hosts check a notarization under a list of the adversary, which signs checks on a second polynomial.
#[test]
fn a_notarization_under_another_list() {
    let play = |n: usize, many: bool, own: bool| {
        let c = first_list(n);
        let (s, other) = (&c.setting, second_list(&c, n, &FRAME));
        let slips = if many { s.slots } else { 1 };
        let signed = |net: &Net, thief: &Thief, m: &[u8], one: &[u8]| {
            let there = Keys { c: &other, held: c.all()[..s.t].to_vec() };
            let there = Thief { keys: there, states: Default::default(), found: Default::default() };
            there.forge(&net.table, m, &thief.bend(s, one, &c.all()[..s.f]), &[])
        };
        let gain = slipped(&c, slips, (s, if own { &c.members } else { &other.members }), signed);
        format!("N = {n}, hosts {slips}, under {}: {gain}", if own { "their list" } else { "another list" })
    };
    let mut got: Vec<_> =
        [4, 7, 10, 16].into_iter().flat_map(|n| [play(n, false, false), play(n, false, true)]).collect();
    got.extend([10, 16, 25].map(|n| play(n, true, false)));
    outcome("freshet-other-notarization", &got);
}

/// Some hosts read a notarization with the parameters of four parties. The thief holds the first three keys.
#[test]
fn a_notarization_under_a_smaller_setting() {
    let small = Setting::new(4).unwrap();
    let play = |n: usize, many: bool| {
        let c = first_list(n);
        let slips = if many { c.setting.slots } else { 1 };
        let signed = |net: &Net, thief: &Thief, m: &[u8], _: &[u8]| {
            let (tab, poly) = (net.table.tab, [element(1), element(2)]);
            let check = |i: usize| label::check(&label::digest(&tab, m), 0, i as u8, &value_at(&poly, i));
            let sign = |i: usize| (i, thief.keys.sign(i, &statement(&tab, &check(i), m)));
            [tab.to_vec(), encoded(&poly), list(&small, (1..=3).map(sign).collect())].concat()
        };
        format!("N = {n}, hosts {slips}: {}", slipped(&c, slips, (&small, &c.members), signed))
    };
    let both = |n| [play(n, false), play(n, true)];
    outcome("freshet-smaller-notarization", &[10, 16, 25].into_iter().flat_map(both).collect::<Vec<_>>());
}

/// A client reads a card with the parameters of four parties. The thief holds the first two keys.
#[test]
fn a_card_under_a_smaller_setting() {
    let small = Setting::new(4).unwrap();
    let play = |n: usize| {
        let (c, (key, terms)) = (first_list(n), own_key(&[]));
        let (thief, body) = (Keys { c: &c, held: vec![1, 2] }, vouch(&c.members, &TAB, &terms));
        let card =
            [front(&TAB, &terms), list(&small, vec![(1, thief.sign(1, &body)), (2, thief.sign(2, &body))])];
        format!("N = {n}, keys 2: {}", client(&small, &c.members, 2, &card.concat(), &key))
    };
    outcome("freshet-smaller-card", &[7, 10, 25].map(play));
}

/// Hosts join the posted keys into a list. Party 1 posts two keys and party 3 none, so that the key of honest party 2
/// stands at place 3. Party 3 is corrupt, or it is an honest party with no key yet.
#[test]
fn a_double_key_beside_an_empty_one() {
    let play = |n: usize, corrupt_3: bool, tested: bool| {
        let mut c = first_list(n);
        let (s, spare) = (c.setting.clone(), Identity::from_seed(Set::MlDsa65, &[3; 32]).unwrap());
        let mut posted: Vec<_> = c.identities.iter().map(|i| i.public_key().to_vec()).collect();
        posted[0].extend(spare.public_key());
        posted[2].clear();
        let text = format!("N = {n}, party 3 {}", if corrupt_3 { "corrupt" } else { "honest" });
        if tested && posted.iter().any(|key| <[u8; PK_LEN]>::try_from(&key[..]).is_err()) {
            return format!("{text}, lengths tested: the list is refused");
        }
        c.members = Members::new(&s, &FRAME, &posted.concat()).unwrap();
        let corrupt: Vec<_> =
            [1].into_iter().chain(corrupt_3.then_some(3)).chain((4..=n).rev()).take(s.f).collect();
        // Honest hosts sign at the place of their key, as their duty is, or by a second slip under the number of their post.
        let counts = |i: &usize| c.members.verify(*i, &nullify(FIRST), &c.sign(*i, &nullify(FIRST)));
        let by_post = c.all().into_iter().filter(|i| *i != 3 && !corrupt.contains(i)).filter(counts).count();
        let moved = c.identities[1].sign(b"", &c.members.message(3, &nullify(FIRST)), &[0; 32]).unwrap();
        let by_key = by_post + usize::from(c.members.verify(3, &nullify(FIRST), &moved));
        c.identities[1] = spare;
        let places: Vec<_> = corrupt.iter().map(|&i| if i == 3 { 2 } else { i }).chain([2]).collect();
        let places = Vec::from_iter(std::collections::BTreeSet::from_iter(places));
        let (thief, (key, terms)) = (Keys { c: &c, held: places }, own_key(&[]));
        let signed =
            thief.held.iter().map(|&i| (i, thief.sign(i, &vouch(&c.members, &TAB, &terms)))).collect();
        let card = [front(&TAB, &terms), list(&s, signed)].concat();
        let verdict = client(&s, &c.members, thief.held.len(), &card, &key);
        let (f, t, held) = (s.f, s.t, thief.held.len());
        let votes = format!("of {t} votes honest hosts give {by_post} by post and {by_key} by key");
        format!("{text}: {votes}; {f} corrupt hold {held} places, {verdict}")
    };
    let all = |n| [play(n, true, false), play(n, false, false), play(n, false, true)];
    outcome("freshet-double-key", &[7, 10, 25].into_iter().flat_map(all).collect::<Vec<_>>());
}

/// Honest party 1 joins a session on a second list, whose frame the adversary picks. Its host signs frame, number and
/// the body of the join. Under a long frame this string is a vouch on the first list, and its end is the end of a key.
/// The frame depends on the length of the join alone. The crate's type holds 61 bytes, so the join is formed under such
/// a frame.
#[test]
fn a_frame_of_another_length() {
    let play = |n: usize, long: bool, tested: bool| {
        let c = first_list(n);
        let (s, other) = (&c.setting, second_list(&c, 1, &[b'g'; 61]));
        let (g, seed) = (group(&other), [4; 64]);
        let (greeted, life) = hello(&g, 1, &seed, &[4; 32]).unwrap();
        let lives = [life, vec![0; 64 * (n - 1)]].concat();
        let join = greeted.join(&g, &shape(1, 1, 2, 1), &lives, &seed, &[4; 32]).unwrap().2;
        let end = [&[0; 4], &join[..]].concat();
        let (key, terms) = own_key(&[vec![0; PK_LEN - end.len()], end.clone()].concat());
        let wanted = c.members.message(1, &vouch(&c.members, &TAB, &terms));
        let frame = &wanted[..if long { wanted.len() - end.len() } else { 61 }];
        let text = format!("N = {n}, a frame of {} bytes", frame.len());
        if tested && Frame::try_from(frame).is_err() {
            return format!("{text}, length tested: the host signs nothing");
        }
        let joined = other.identities[0].sign(b"", &[frame, &end].concat(), &[0; 32]).unwrap();
        let here = Keys { c: &c, held: c.all()[n - s.f..].to_vec() };
        let mut signed: Vec<_> =
            here.held.iter().map(|&i| (i, here.sign(i, &vouch(&c.members, &TAB, &terms)))).collect();
        signed.push((1, joined));
        let card = [front(&TAB, &terms), list(s, signed)].concat();
        format!("{text}: {}", client(s, &c.members, s.f + 1, &card, &key))
    };
    let all = |n| [play(n, true, false), play(n, true, true), play(n, false, false)];
    outcome("freshet-long-frame", &SIZES.into_iter().flat_map(all).collect::<Vec<_>>());
}

/// The identity key of honest party 1 also serves another protocol, under a context of its own. Its interface takes a
/// message, a formatted message or mu from outside.
#[test]
fn an_interface_that_takes_mu() {
    let play = |n: usize, takes: &str| {
        let c = first_list(n);
        let (s, set, (key, terms)) = (&c.setting, Set::MlDsa65, own_key(&[]));
        let (mut pk, mut sk) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
        assert!(mldsa::keygen(set, &c.seeds.get("identity", 0, 0), &mut pk, &mut sk));
        let honest = SigningKey::expand(set, &sk).unwrap();
        let serve = |request: &[u8]| {
            let mu = match takes {
                "a message" => hash::mu(&honest.tr(), b"other", request).unwrap(),
                "a formatted message" => hash::mu_internal(&honest.tr(), request),
                _ => request.try_into().unwrap(),
            };
            let mut out = vec![0; set.sig_len()];
            assert!(honest.sign_mu(&mu, &[0; 32], &mut out));
            out
        };
        let body = vouch(&c.members, &TAB, &terms);
        let wanted = c.members.message(1, &body);
        let request = match takes {
            "a message" => wanted,
            "a formatted message" => [&[0, 0], &wanted[..]].concat(),
            _ => hash::mu(&hash::tr(c.identities[0].public_key()), b"", &wanted).unwrap().to_vec(),
        };
        let here = Keys { c: &c, held: c.all()[n - s.f..].to_vec() };
        let mut signed: Vec<_> = here.held.iter().map(|&i| (i, here.sign(i, &body))).collect();
        signed.push((1, serve(&request)));
        let card = [front(&TAB, &terms), list(s, signed)].concat();
        format!("N = {n}, it takes {takes}: {}", client(s, &c.members, s.f + 1, &card, &key))
    };
    let all = |n| ["mu", "a formatted message", "a message"].map(|takes| play(n, takes));
    outcome("freshet-outside-mu", &SIZES.into_iter().flat_map(all).collect::<Vec<_>>());
}
