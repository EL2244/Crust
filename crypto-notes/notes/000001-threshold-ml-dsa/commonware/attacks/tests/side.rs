//! Attacks on the short-lived keys of the side signer and on its clients.
//!
//! Honest members are nodes of chain-side on a scripted chain, with real vote keys and Nilas. A forgery names the
//! clients that take a header although honest members hold another one as final at its height. The root is the ideal
//! stand-in of the crate here, and majority Moulin in side_root.rs. Most plays run among seven, where N - 2f = f + 1.
#![cfg(feature = "side")]

#[path = "../../side/tests/common/mod.rs"]
mod common;
#[path = "common-side/mod.rs"]
mod kit;

use chain_attacks::played;
use chain_core::client::Client;
use chain_core::committee::{faults, quorum};
use chain_core::header::Header;
use chain_core::vote::attestation;
use chain_core::{SIGNATURE, list};
use chain_scheme::{Party, Plain, Voters};
use chain_side::card::{self, Card, endorsement};
use chain_side::signer::Voter;
use chain_side::wire::{Form, Message};
use chain_side::{Config, Signers};
use common::{Fault, World, child, identities};
use commonware_utils::ordered::Map;
use kit::{
    Desk, LENGTH, Papers, Term, ending, invented, listed, misled, own_card, own_key, own_signature, terms,
};
use std::{cell::Cell, rc::Rc};

const ALL: &str = "vouched, endorsed, rooted";
/// The height at stake, the first of an epoch and a slot of member 3.
const HEIGHT: u64 = 10;

fn config(signers: usize) -> Config {
    Config {
        signers: Signers::Fixed(signers),
        endorse: true,
        window: 1000,
        life: 60_000,
        ..Config::default()
    }
}

/// Seven members with the chain just below the height at stake. The thief holds the vote keys of members 3 and 4 and
/// the links of member 3. Node 4 runs the honest code beside this.
fn seven(signers: usize) -> (World, Term) {
    let mut world = <World>::rooted(7, config(signers), 1);
    world.nodes[3] = None;
    world.run(HEIGHT - 1);
    world.wait(10);
    let term = Term::of(&world, &[3, 4]);
    (world, term)
}

/// Honest members endorse the card in a batch and the root signs it, if the card passes.
fn certify(world: &mut World, papers: &mut Papers) {
    papers.spread(world, 3);
    world.wait(8_000);
    papers.collect(world);
}

/// The coordinator writes a key of its own on the card, and may name it in the last request. No other member is
/// corrupt. As built, the vouches bind the key of the run, and the longer request is refused as malformed.
#[test]
fn a_coordinator_names_the_key() {
    for told in [false, true] {
        let (mut world, _) = seven(3);
        let term = Term::of(&world, &[3]);
        let terms = terms(&world, &term, 3, HEIGHT);
        let made = Desk::key(&mut world, &term, terms, &[1, 2, 3], Some((own_key().1, told)));
        let vouches =
            |papers: &Papers| (papers.certificates[&Form::Vouched].len() - list::head(7)) / SIGNATURE;
        let count = made.as_ref().map_or(0, |(_, papers)| vouches(papers));
        let mut papers = made.map_or_else(Papers::default, |(_, papers)| papers);
        certify(&mut world, &mut papers);
        world.run(1);
        let header = invented(&world, HEIGHT);
        let gave = misled(&world, &term, &papers, &header, &own_signature(&header));
        let wanted = if told { "0 vouches, nobody" } else { "3 vouches, nobody" };
        played(
            &format!("one coordinator, its key in the request: {told}"),
            &format!("{count} vouches, {gave}"),
            wanted,
        );
    }
}

/// So many members have erased their keys, and the thief reads all others. No honest member acts, so no turn is run.
/// It gives whether a vouched and an endorsed client take a header under a card of named signers on the thief's key.
fn old_keys(n: usize, chain: usize, erased: usize, named: usize) -> String {
    let mut world = <World>::plain(n, config(chain), 2);
    world.run(n as u64);
    let left: Vec<usize> = (erased..n).collect();
    let term = Term::of(&world, &left);
    world.secrets[..erased].iter().for_each(|secret| secret.erase());
    let signers: Vec<usize> = (n - named..n).collect();
    let height = n as u64 - 1;
    let mut papers = own_card(&world, &term, terms(&world, &term, n - 1, height), &signers);
    let batch = card::on_batch(0, &card::digest(&papers.card));
    let list = listed(n, quorum(n), &term.stolen(&endorsement(&batch)));
    papers.certificates.insert(Form::Endorsed, [&[0; 3][..], &list].concat());
    let header = invented(&world, height);
    misled(&world, &term, &papers, &header, &own_signature(&header))
}

/// All keys but f + 1, or f, are erased, and the card names their members.
#[test]
fn old_keys_vouch_for_a_card_of_fewer_signers() {
    for (n, chain) in [(7, 4), (7, 5), (10, 5), (10, 7), (25, 17)] {
        for named in [faults(n) + 1, faults(n)] {
            let gave = old_keys(n, chain, n - named, named);
            played(&format!("{named} old keys, T' = {chain} of {n}"), &gave, "nobody");
        }
    }
}

/// The most erasures after which old keys still mislead each client.
#[test]
fn old_keys_forge_while_enough_are_left() {
    for (n, chain) in [(7, 3), (7, 4), (7, 5), (10, 4), (10, 7)] {
        let works = |client, erased| old_keys(n, chain, erased, chain).contains(client);
        let last = |client| (0..=n).rev().find(|&erased| works(client, erased)).unwrap();
        let gave = format!("vouched {}, endorsed {}", last("vouched"), last("endorsed"));
        let wanted = format!("vouched {}, endorsed {}", n - chain, faults(n));
        played(&format!("most erasures with a forgery, T' = {chain} of {n}"), &gave, &wanted);
    }
}

/// Within the term the thief holds T' vote keys, or one fewer, and shows a card on its own key.
#[test]
fn vote_keys_of_all_signers_within_a_term() {
    for (read, wanted) in [(&[3, 4, 5][..], ALL), (&[3, 4], "nobody")] {
        let (mut world, _) = seven(3);
        let term = Term::of(&world, read);
        let mut papers = own_card(&world, &term, terms(&world, &term, 3, HEIGHT), &[3, 4, 5]);
        certify(&mut world, &mut papers);
        world.run(1);
        let header = invented(&world, HEIGHT);
        let gave = misled(&world, &term, &papers, &header, &own_signature(&header));
        played(&format!("{} vote keys in the term, T' = 3", read.len()), &gave, wanted);
    }
}

/// With T' = T, N - 2f keys finalize the skipped block at members 2, 5 and 6, while 0 and 1 hold the true block.
#[test]
fn a_fork_within_a_term_fills_a_key_of_a_quorum() {
    for (late, wanted) in [(&[5][..], ALL), (&[], "nobody")] {
        let (mut world, mut term) = seven(5);
        let skipped = ending(&mut world, &mut term, &[0, 1], late, false).skipped;
        let terms = terms(&world, &term, 3, HEIGHT);
        let (mut desk, mut papers) = Desk::key(&mut world, &term, terms, &[2, 3, 4, 5, 6], None).unwrap();
        certify(&mut world, &mut papers);
        [2, 5, 6].into_iter().for_each(|i| drop(term.show(&mut world, i, &skipped)));
        let signature = desk.sign(&mut world, &skipped.header).unwrap_or_default();
        let gave = misled(&world, &term, &papers, &skipped.header, &signature);
        played(&format!("{} vote keys in the term, T' = 5", term.read.len()), &gave, wanted);
    }
}

/// The thief takes the memories of signers of one key and runs them on a header of its own. The play erases their vote
/// keys and tells these nodes that the header is final, as a thief does with the copies that it runs.
#[test]
fn memories_of_all_signers_of_a_key() {
    for (taken, wanted) in [(3, ALL), (2, "nobody")] {
        let mut world = <World>::rooted(7, config(3), 3);
        world.run(HEIGHT - 1);
        world.wait(8_000);
        let term = Term::of(&world, &[]);
        let of_three =
            |(_, card, _): &&(u64, Vec<u8>, Vec<u8>)| Card::decode(card).unwrap().terms.coordinator == 3;
        let (_, card, vouches) = world.cards.values().find(of_three).unwrap().clone();
        let mut papers = Papers { card, certificates: [(Form::Vouched, vouches)].into() };
        papers.collect(&world);
        let others = Card::decode(&papers.card).unwrap().signers.into_iter().filter(|i| *i != 3);
        let held: Vec<usize> = [3].into_iter().chain(others).take(taken).collect();
        held.iter().for_each(|&i| world.secrets[i].erase());
        let header = invented(&world, HEIGHT);
        world.fooled = Some((header.clone(), held));
        world.run(1);
        world.wait(5_000);
        let signed = world.signed.iter().find(|signed| signed.header == header.digest());
        let signature = signed.map_or_else(Vec::new, |signed| signed.signature.clone());
        let gave = misled(&world, &term, &papers, &header, &signature);
        played(&format!("{taken} memories of a key, T' = 3"), &gave, wanted);
    }
}

/// A key is made and certified before the turn. Its honest signers lag, and are shown the skipped block.
fn lagging(signers: &[usize], pass: &[usize], late: &[usize], pause: u64) -> String {
    let (mut world, mut term) = seven(signers.len());
    let terms = terms(&world, &term, 3, HEIGHT);
    let (mut desk, mut papers) = Desk::key(&mut world, &term, terms, signers, None).unwrap();
    certify(&mut world, &mut papers);
    let end = ending(&mut world, &mut term, pass, late, true);
    world.wait(pause);
    [2, 5, 6].into_iter().for_each(|i| drop(term.show(&mut world, i, &end.skipped)));
    let signature = desk.sign(&mut world, &end.skipped.header).unwrap_or_default();
    format!("{} erased, {}", end.erased, misled(&world, &term, &papers, &end.skipped.header, &signature))
}

#[test]
fn a_signer_that_lags_signs_under_an_older_card() {
    let (few, many) = ([2, 3, 4], [2, 3, 4, 5, 6]);
    played("3 keys after the turn, T' = 3", &lagging(&few, &[0, 1, 6], &[5], 0), &format!("3 erased, {ALL}"));
    played("the same with 2 keys", &lagging(&few, &[0, 1, 6], &[], 0), "3 erased, nobody");
    played("the same 45 s later", &lagging(&few, &[0, 1, 6], &[5], 45_000), &format!("3 erased, {ALL}"));
    played(
        "the same after the life of the run (60 s)",
        &lagging(&few, &[0, 1, 6], &[5], 60_000),
        "3 erased, nobody",
    );
    played("3 keys after the turn, T' = 5", &lagging(&many, &[0, 1], &[5], 0), &format!("2 erased, {ALL}"));
    played("the same after f + 1 erasures", &lagging(&many, &[0, 1, 6], &[5], 0), "3 erased, nobody");
}

/// After the turn the thief holds three keys and makes a new key of four signers with member 2, if this one lags.
#[test]
fn fewer_old_keys_beside_a_member_that_lags() {
    for (pass, wanted) in [(&[0, 1, 6][..], "3 erased, vouched"), (&[0, 1, 2, 6], "4 erased, nobody")] {
        let (mut world, mut term) = seven(4);
        let end = ending(&mut world, &mut term, pass, &[5], true);
        let terms = terms(&world, &term, 3, HEIGHT);
        let header = &end.skipped.header;
        let gave = match Desk::key(&mut world, &term, terms.clone(), &[2, 3, 4, 5], None) {
            Some((mut desk, mut papers)) => {
                certify(&mut world, &mut papers);
                term.show(&mut world, 2, &end.skipped);
                let signature = desk.sign(&mut world, header).unwrap_or_default();
                misled(&world, &term, &papers, header, &signature)
            }
            None => {
                let papers = own_card(&world, &term, terms, &[2, 3, 4, 5]);
                misled(&world, &term, &papers, header, &own_signature(header))
            }
        };
        played("3 keys after the turn, a new key, T' = 4", &format!("{} erased, {gave}", end.erased), wanted);
    }
}

/// A signature under a card also passes on a turn. One client moves on it, and the other asks for T attestations.
/// Each is then shown a header that the thief's committee attests.
#[test]
fn a_signature_on_a_turn_is_no_passage() {
    let cases: [(&[usize], &[usize], bool); 2] = [(&[0, 1, 6], &[5], false), (&[0, 1], &[2, 5, 6], true)];
    for (pass, late, wanted) in cases {
        let (mut world, mut term) = seven(3);
        ending(&mut world, &mut term, pass, late, true);
        let thief = <World>::plain(4, Config::default(), 5);
        let next = thief.parties[0].voters().committee().encode();
        let turn = Header { next: thief.chain[0].next, ..invented(&world, HEIGHT + 1) };
        let listing =
            identities(4).into_iter().zip(thief.secrets.iter().map(|secret| secret.public().clone()));
        let voters = Voters::<_, Plain>::new(turn.digest(), &Map::from_iter_dedup(listing)).unwrap();
        let (header, ids) = (child(&turn, b"thief"), identities(4));
        let party = |i: usize| Party::signer(voters.clone(), &ids[i], thief.secrets[i].clone()).unwrap();
        let said = attestation(header.height, &header.digest());
        let shown = listed(4, 2, &(0..2).map(|i| (i, Voter::sign(&party(i), &said).unwrap())).collect());

        let papers = own_card(&world, &term, terms(&world, &term, 4, HEIGHT + 1), &[3, 4, 5]);
        let signed = misled(&world, &term, &papers, &turn, &own_signature(&turn)) == "vouched";
        let first = signed && Client::start(LENGTH, &turn, &next).unwrap().step_attested(&header, 2, &shown);
        let list = listed(7, 5, &term.stolen(&attestation(turn.height, &turn.digest())));
        let mut client = Client::start(LENGTH, &world.chain[0], &term.committee().encode()).unwrap();
        let second = client.turn(&turn, &list, &next) && client.step_attested(&header, 2, &shown);
        let said = |first, second| format!("on the signature: {first}, on attestations: {second}");
        let name = format!("{} old keys, clients in the thief's term", term.read.len());
        played(&name, &said(first, second), &said(true, wanted));
    }
}

/// All members are honest, keys are renewed each 1.2 s, and member 0 sees blocks final later than the others.
#[test]
fn members_far_ahead_refuse_an_invitation() {
    for (behind, wanted) in [(5, true), (3, false)] {
        let mut world = <World>::plain(4, Config { life: 1500, ..Config::default() }, 6);
        world.lag[0] = behind * world.block;
        let refused = Rc::new(Cell::new(0));
        for i in 1..4 {
            let refused = refused.clone();
            let count: Fault = Box::new(move |_, to, message| {
                refused.set(
                    refused.get() + u32::from(to == 0 && matches!(message, Message::Refuse { round: 0, .. })),
                );
                Some(message)
            });
            world.faults.insert(i, count);
        }
        world.run(200);
        let gave = format!("invitations refused: {}", refused.get() > 0);
        played(
            &format!("a coordinator {behind} heights behind, N = 4"),
            &gave,
            &format!("invitations refused: {wanted}"),
        );
    }
}

/// Three silent members of ten coordinate in a row or apart. It gives the longest wait for a covering signature.
#[test]
fn silent_coordinators_in_a_row_delay_a_signature() {
    for (silent, wanted) in [(&[0, 1, 2][..], 3), (&[1, 4, 7], 1), (&[], 0)] {
        let mut world = <World>::plain(10, Config::default(), 5);
        world.faults = silent.iter().map(|i| (*i, Box::new(|_, _, _| None) as Fault)).collect();
        world.run(60);
        world.wait(500);
        let longest = world.covered(20, 57).into_iter().map(Option::unwrap).max().unwrap();
        let gave =
            format!("blocks beyond three delays: {}", (longest - 3 * world.delay).div_ceil(world.block));
        played(
            &format!("silent members {silent:?}"),
            &gave,
            &format!("blocks beyond three delays: {wanted}"),
        );
    }
}
