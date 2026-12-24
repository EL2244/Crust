//! Cards that corrupt members make by hand, on a key that they know.
#![allow(clippy::type_complexity)]

mod common;

use chain_core::committee::Committee;
use chain_core::header::Header;
use chain_core::{Digest, NONE, list};
use chain_scheme::{Backend, Party, Plain};
use chain_side::card::{self, Card, ENDORSE, Terms, VOUCH, endorsement, on_header};
use chain_side::nilas::{Nilas, Setup, vouch_in};
use chain_side::signer::Short;
use chain_side::wire::{Form, Message};
use chain_side::{Config, Out, signer::Voter};
use common::{World, identities};
use rand::{SeedableRng, rngs::StdRng};

fn world() -> World {
    let mut world = <World>::plain(7, Config::default(), 1);
    world.nodes[0] = None;
    world
}

fn card(world: &World, signers: &[usize], change: fn(Terms) -> Terms) -> Vec<u8> {
    let terms = change(Terms { domain: world.domain(), coordinator: 0, generation: 0 });
    let key = Plain::generate(&[1; 32]).1.to_vec();
    Card { terms, members: 7, signers: signers.to_vec(), key }.encode().unwrap()
}

fn listed(world: &World, kind: u8, card: &[u8], by: &[usize]) -> Vec<u8> {
    let (committee, parsed) = (world.parties[0].voters().committee(), Card::decode(card).unwrap());
    let body = match kind {
        VOUCH => vouch_in(committee, parsed.signers.len(), &parsed).unwrap(),
        _ => endorsement(&card::on_batch(0, &card::digest(card))),
    };
    let signatures = by.iter().map(|i| Voter::sign(&world.parties[*i], &body).unwrap());
    signatures.fold(list::encode_head(7, by).unwrap(), |all, one| [all, one].concat())
}

#[test]
fn a_card_needs_the_vouches_of_its_own_signers_and_more_than_f() {
    let cases: [(&[usize], &[usize], bool); 4] = [
        (&[0, 1, 2], &[0, 1, 2], true),
        (&[0, 1], &[0, 1], false),
        (&[0, 1, 2], &[0, 1, 3], false),
        (&[0, 1, 2], &[0, 1], false),
    ];
    for (signers, vouchers, passes) in cases {
        let mut world = world();
        let card = card(&world, signers, |terms| terms);
        let vouches = listed(&world, VOUCH, &card, vouchers);
        let committee = world.parties[0].voters().committee();
        assert_eq!(card::vouched(committee, &world.domain(), 3, &card, &vouches), passes);
        assert!(!card::vouched(committee, &world.domain(), 2, &card, &vouches));
        assert!(!card::vouched(committee, &world.domain(), 4, &card, &vouches));
        let digest = card::digest(&card);
        world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate: vouches });
        world.wait(60);
        assert_eq!(world.cards.contains_key(&(digest, Form::Vouched)), passes);
    }
}

#[test]
fn a_card_of_a_larger_committee_is_refused() {
    let world = world();
    let terms = Terms { domain: world.domain(), coordinator: 0, generation: 0 };
    let card = Card { terms, members: 256, signers: vec![255], key: vec![0; 1952] }.encode().unwrap();
    assert!(!card::vouched(world.parties[0].voters().committee(), &world.domain(), 3, &card, &[]));
}

#[test]
fn a_node_keeps_cards_of_the_running_term_and_generation_alone() {
    let cases: [(fn(Terms) -> Terms, bool); 4] = [
        (|terms| Terms { generation: 1, ..terms }, true),
        (|terms| Terms { generation: 2, ..terms }, false),
        (|terms| Terms { domain: [3; 48], ..terms }, false),
        (|terms| Terms { coordinator: 4, ..terms }, false),
    ];
    for (change, passes) in cases {
        let mut world = world();
        let card = card(&world, &[0, 1, 2], change);
        let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
        world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
        world.wait(60);
        assert_eq!(world.cards.contains_key(&(digest, Form::Vouched)), passes);
    }
}

#[test]
fn endorsements_need_a_quorum() {
    let world = world();
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let (committee, domain) = (world.parties[0].voters().committee(), world.domain());
    let passes = |kind, by: &[usize]| {
        card::endorsed(committee, &domain, &card, &[vec![0; 3], listed(&world, kind, &card, by)].concat())
    };
    assert!(passes(ENDORSE, &[0, 1, 2, 3, 4]));
    assert!(!passes(ENDORSE, &[0, 1, 2, 3]) && !passes(VOUCH, &[0, 1, 2, 3, 4]));
}

#[test]
fn a_key_that_is_known_signs_inside_its_terms_alone() {
    let world = world();
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let secret = Plain::generate(&[1; 32]).0;
    let header = |height: u64, domain: Digest| Header { height, domain, ..world.chain[0].clone() };
    let cases = [
        (header(14, world.domain()), true),
        (header(15, world.domain()), false),
        (header(14, [3; 48]), false),
        (header(7 * 448, world.domain()), false),
    ];
    for (header, passes) in cases {
        let signature = Plain::sign(&secret, &on_header(&header.digest()));
        assert_eq!(card::signed(448, &card, &header, &signature), passes);
    }
}

#[test]
fn a_path_shows_one_card_at_one_place() {
    let (secret, root) = Plain::generate(&[2; 32]);
    for count in [1usize, 2, 3, 7, 8, 25] {
        let cards: Vec<Vec<u8>> = (0..count).map(|i| vec![i as u8; 10]).collect();
        let digests: Vec<Digest> = cards.iter().map(|card| card::digest(card)).collect();
        let top = card::climb(&digests, 0).unwrap().0;
        let signature = Plain::sign(&secret, &card::on_batch(card::depth(count), &top));
        for (index, card) in cards.iter().enumerate() {
            let mut certificate = card::certificate(&digests, index, &signature).unwrap();
            assert!(card::rooted(&root, card, &certificate));
            assert!(!card::rooted(&root, b"another card", &certificate));
            assert!(!card::rooted(&root, card, &certificate[..certificate.len() - 1]));
            certificate[1] ^= 1;
            assert!(!card::rooted(&root, card, &certificate));
        }
    }
}

/// Zero bytes pad the tree, so three cards and the same three with zero bytes give one message.
#[test]
fn a_node_takes_no_batch_that_is_padded_with_zero_bytes() {
    for padded in [false, true] {
        let mut world = <World>::rooted(7, Config { endorse: true, ..Config::default() }, 1);
        world.nodes[0] = None;
        let card = card(&world, &[0, 1, 2], |terms| terms);
        let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
        world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
        let mut cards = vec![digest, [1; 48], [2; 48]];
        let message = card::on_batch(2, &card::climb(&cards, 0).unwrap().0);
        let signature = Plain::sign(&Plain::generate(&[7; 32]).0, &message).to_vec();
        let endorsements = (0..5).map(|i| Voter::sign(&world.parties[i], &endorsement(&message)).unwrap());
        let head = list::encode_head(7, &[0, 1, 2, 3, 4]).unwrap();
        let list = endorsements.fold(head, |all, one| [all, one].concat());
        cards.extend(padded.then_some(NONE));
        world.inject(0, 5, &Message::Batch { window: 0, cards: cards.clone() });
        world.inject(0, 5, &Message::Sealed { window: 0, cards: cards.clone(), list });
        world.inject(0, 5, &Message::RootSigned { cards, signature });
        world.wait(120);
        let wants = |(_, message): &(usize, Message)| *message == Message::Want { card: [1; 48] };
        let has = |form| world.cards.contains_key(&(digest, form));
        let taken = [world.inbox.iter().any(wants), has(Form::Endorsed), has(Form::Rooted)];
        assert_eq!(taken, [!padded; 3]);
    }
}

#[test]
fn each_card_has_one_encoding() {
    let world = world();
    let card = card(&world, &[0, 1, 2], |terms| terms);
    assert_eq!(Card::decode(&card).unwrap().encode().unwrap(), card);
    let mut padded = card.clone();
    padded[card::TERMS + 2] |= 0x80;
    assert!(Card::decode(&padded).is_none());
    assert!((0..card.len()).all(|cut| Card::decode(&card[..cut]).is_none()));
}

#[test]
fn only_its_owner_pushes_a_card_out() {
    for (from, kept) in [(0, true), (3, false)] {
        let mut world = world();
        for k in 0..5 {
            let mut card = card(&world, &[0, 1, 2], |terms| terms);
            *card.last_mut().unwrap() = k;
            let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
            let sender = if k < 4 { 0 } else { from };
            world.inject(sender, 5, &Message::Card { form: Form::Vouched, card, certificate });
            world.wait(60);
            assert_eq!(world.cards.contains_key(&(digest, Form::Vouched)), k < 4 || kept);
        }
    }
}

#[test]
fn a_signature_is_reported_under_its_own_height_alone() {
    let mut world = world();
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
    world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
    world.run(15);
    let header = world.chain[7].digest();
    let signature = Plain::sign(&Plain::generate(&[1; 32]).0, &on_header(&header)).to_vec();
    for (height, reported) in [(14, false), (21, false), (7, true)] {
        world.inject(0, 5, &Message::Signed { height, header, card: digest, signature: signature.clone() });
        world.wait(60);
        assert_eq!(world.signed.iter().any(|signed| signed.card == digest), reported);
    }
}

#[test]
fn settings_must_fit_the_committee() {
    let fits = |config: Config| <World>::plain(7, config, 1).nodes[0].is_some();
    assert!(fits(Config { signers: chain_side::Signers::Fixed(5), ..Config::default() }));
    assert!(!fits(Config { signers: chain_side::Signers::Fixed(2), ..Config::default() }));
    assert!(!fits(Config { signers: chain_side::Signers::Fixed(6), ..Config::default() }));
    assert!(!fits(Config { window: 0, ..Config::default() }));
}

/// The key of the card signs the header of this height, and `from` shows the signature to member 5.
fn shows(world: &mut World, from: usize, card: Digest, height: u64, spoilt: bool) -> bool {
    let header = world.chain[height as usize].digest();
    let mut signature = Plain::sign(&Plain::generate(&[1; 32]).0, &on_header(&header)).to_vec();
    signature[0] ^= u8::from(spoilt);
    world.inject(from, 5, &Message::Signed { height, header, card, signature });
    world.wait(60);
    world.signed.iter().any(|signed| signed.card == card && signed.height == height)
}

#[test]
fn a_card_that_serves_stays() {
    for serves in [true, false] {
        let mut world = world();
        world.run(15);
        let live = card(&world, &[0, 1, 2], |terms| terms);
        for k in 0..5 {
            let mut card = live.clone();
            *card.last_mut().unwrap() ^= k;
            let certificate = listed(&world, VOUCH, &card, &[0, 1, 2]);
            world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
            world.wait(60);
            assert!(k != 3 || !serves || shows(&mut world, 0, card::digest(&live), 7, false));
        }
        assert_eq!(shows(&mut world, 0, card::digest(&live), 14, false), serves);
    }
}

#[test]
fn a_peer_has_a_budget_of_signatures_to_test() {
    let mut world = world();
    world.run(15);
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
    world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
    assert!((0..16).all(|_| !shows(&mut world, 0, digest, 14, true)));
    assert!(!shows(&mut world, 0, digest, 14, false));
    assert!(shows(&mut world, 3, digest, 14, false));
}

/// A peer brings three dead cards of member 0, and member 0 then sends a new one.
#[test]
fn cards_that_others_bring_go_first() {
    let mut world = world();
    world.run(15);
    let live = card(&world, &[0, 1, 2], |terms| terms);
    for (k, from) in [0, 3, 3, 3, 0].into_iter().enumerate() {
        let mut card = live.clone();
        *card.last_mut().unwrap() ^= k as u8;
        let certificate = listed(&world, VOUCH, &card, &[0, 1, 2]);
        world.inject(from, 5, &Message::Card { form: Form::Vouched, card, certificate });
        world.wait(60);
    }
    assert!(shows(&mut world, 0, card::digest(&live), 14, false));
}

/// A peer brings a new card of member 0 before member 0 does, and member 0 then sends one more.
#[test]
fn a_card_counts_as_used_when_its_owner_sends_it_second() {
    for owner_sends in [true, false] {
        let mut world = world();
        world.run(15);
        let live = card(&world, &[0, 1, 2], |terms| terms);
        let second = if owner_sends { 0 } else { 3 };
        for (k, from) in [(1, 0), (2, 0), (3, 0), (0, 3), (0, second), (4, 0)] {
            let mut card = live.clone();
            *card.last_mut().unwrap() ^= k;
            let certificate = listed(&world, VOUCH, &card, &[0, 1, 2]);
            world.inject(from, 5, &Message::Card { form: Form::Vouched, card, certificate });
            world.wait(60);
        }
        assert_eq!(shows(&mut world, 3, card::digest(&live), 14, false), owner_sends);
    }
}

/// The coordinator of the window shows a batch, and sends its card with false vouches.
#[test]
fn tests_for_a_batch_have_a_budget_in_a_window() {
    for (spoilt, heights, taken) in [(13, 8, true), (14, 8, false), (14, 30, true)] {
        let mut world = <World>::plain(7, Config { window: 30, ..Config::default() }, 1);
        world.nodes[0] = None;
        let card = card(&world, &[0, 1, 2], |terms| terms);
        let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
        world.inject(0, 5, &Message::Batch { window: 0, cards: vec![digest] });
        world.wait(60);
        let mut false_vouches = certificate.clone();
        *false_vouches.last_mut().unwrap() ^= 1;
        for _ in 0..spoilt {
            let (card, certificate) = (card.clone(), false_vouches.clone());
            world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
        }
        world.run(heights);
        world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
        world.wait(60);
        assert_eq!(world.cards.contains_key(&(digest, Form::Vouched)), taken);
    }
}

#[test]
fn a_member_with_no_key_is_not_released() {
    let mut world = world();
    let voters = world.parties[5].voters().clone();
    world.parties[5] = Party::member(voters, &identities(7)[5]).unwrap();
    world.restart(5);
    world.run(3);
    assert!(world.released.is_empty());
    world.turn(&[0, 1, 2, 3, 4, 6]);
    world.run(3);
    assert_eq!(world.released, [5]);
}

#[test]
fn a_card_for_which_a_signature_waits_comes_past_the_cap() {
    for spoilt in [false, true] {
        let mut world = world();
        world.run(15);
        let live = card(&world, &[0, 1, 2], |terms| terms);
        for k in [1, 2, 3, 4, 0] {
            let mut card = live.clone();
            *card.last_mut().unwrap() ^= k;
            assert!(k > 0 || !shows(&mut world, 3, card::digest(&live), 14, spoilt));
            let certificate = listed(&world, VOUCH, &card, &[0, 1, 2]);
            world.inject(
                if k > 0 { 0 } else { 3 },
                5,
                &Message::Card { form: Form::Vouched, card, certificate },
            );
            world.wait(60);
        }
        assert_eq!(world.cards.contains_key(&(card::digest(&live), Form::Vouched)), !spoilt);
    }
}

#[test]
fn signatures_outside_the_terms_and_headers_of_another_term_are_not_taken() {
    let mut world = world();
    world.run(15);
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
    world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
    let later = self::card(&world, &[0, 1, 2], |terms| Terms { generation: 1, ..terms });
    let (other, certificate) = (card::digest(&later), listed(&world, VOUCH, &later, &[0, 1, 2]));
    world.inject(0, 5, &Message::Card { form: Form::Vouched, card: later, certificate });
    assert!(!shows(&mut world, 0, other, 14, false) && shows(&mut world, 0, digest, 14, false));
    let mut rng = StdRng::seed_from_u64(1);
    let node = world.nodes[2].as_mut().unwrap();
    let asks = |out: Vec<Out>| out.iter().any(|out| matches!(out, Out::Send(_, Message::Request { .. })));
    assert!(!asks(node.finalized(16, [1; 48], &[0; 48], 5000, &mut rng)));
    let domain = *node.domain();
    assert!(asks(node.finalized(16, [1; 48], &domain, 5000, &mut rng)));
}

#[test]
fn the_root_names_only_a_turn_as_a_turn() {
    let (secret, root) = Plain::generate(&[2; 32]);
    let world = world();
    for (next, passes) in [([1; 48], true), (chain_core::NONE, false)] {
        let header = Header { next, ..world.chain[0].clone() };
        let signature = Plain::sign(&secret, &card::on_turn(&header.digest()));
        assert_eq!(card::turned(&root, &header, &signature), passes);
    }
}

#[test]
fn a_card_of_a_closed_generation_is_refused() {
    let mut world = <World>::plain(7, Config { slots: 2, ahead: 1, ..Config::default() }, 1);
    world.nodes[0] = None;
    world.run(40);
    for (generation, passes) in [(0, false), (2, true)] {
        let terms = Terms { domain: world.domain(), coordinator: 0, generation };
        let card = Card { terms, members: 7, signers: vec![0, 1, 2], key: vec![1; 1952] }.encode().unwrap();
        let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
        world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
        world.wait(60);
        assert_eq!(world.cards.contains_key(&(digest, Form::Vouched)), passes);
    }
}

/// The chain lists a vote key that a cheater has copied, so the signer must take such a committee.
#[test]
fn a_copied_vote_key_stops_nothing() {
    let members: Vec<u8> = (0..4u8).flat_map(|i| [vec![i; 48], vec![i.min(2); 1952]].concat()).collect();
    let committee = Committee::decode(&[vec![0, 4], members].concat()).unwrap();
    let setup = Setup::new([1; 32], &[1; 64]);
    assert!(Nilas::new(&setup, &committee, &[0; 48], 2).is_some());
}

#[test]
fn a_signature_that_waits_is_reported_whoever_brings_its_card() {
    let mut world = world();
    world.run(15);
    let card = card(&world, &[0, 1, 2], |terms| terms);
    let (digest, certificate) = (card::digest(&card), listed(&world, VOUCH, &card, &[0, 1, 2]));
    assert!(!shows(&mut world, 3, digest, 14, false));
    world.inject(0, 5, &Message::Card { form: Form::Vouched, card, certificate });
    world.wait(60);
    assert!(world.signed.iter().any(|signed| signed.card == digest && signed.height == 14));
}
