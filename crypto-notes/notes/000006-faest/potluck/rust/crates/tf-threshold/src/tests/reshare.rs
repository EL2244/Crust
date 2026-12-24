use super::keygen::{check_sharing, reconstruct};
use super::*;
use crate::reshare::{Handover, Terms, confirm, hand_over};
use crate::session::agree_on_name;
use crate::{Access, PartySet};
use std::collections::HashSet;
use std::sync::{Arc, Mutex};
use tf_core::Gf128;
use tf_mpc::{Field, clear::Clear};
use tf_net::{Link, Net, memory};

fn terms(old: &[KeyShare], threshold: usize, holders: usize) -> Terms {
    Terms { public_key: old[0].public_key, access: threshold.into(), holders }
}

/// Step 1, where participant `i` offers `offered[i]`.
fn offer(terms: &Terms, offered: &[Option<&KeyShare>]) -> Vec<Result<Option<Handover>>> {
    memory::run(offered.len(), |mut net| {
        let old = offered[net.me()];
        hand_over(&mut net, terms, old)
    })
}

fn handovers(terms: &Terms, offered: &[Option<&KeyShare>]) -> Vec<Handover> {
    offer(terms, offered).into_iter().filter_map(Result::unwrap).collect()
}

/// Step 2. Also tells whether the box evaluated the one-way function, the only user of GF(4).
fn finish(handovers: Vec<Handover>) -> Vec<(Result<KeyShare>, bool)> {
    let handovers: Vec<_> = handovers.into_iter().map(|handover| Mutex::new(Some(handover))).collect();
    let coins = Prg::from_os().bytes();
    memory::run(handovers.len(), |net| {
        let handover = handovers[net.me()].lock().unwrap().take().unwrap();
        let mut abb = Clear::new(net, coins);
        (handover.finish(&mut abb), abb.products.keys().any(|(field, _)| *field == Field::Gf4))
    })
}

fn reshare(terms: &Terms, offered: &[Option<&KeyShare>]) -> Vec<KeyShare> {
    let new: Vec<_> =
        finish(handovers(terms, offered)).into_iter().map(|(share, _)| share.unwrap()).collect();
    check_sharing(&new);
    assert_eq!(
        (new[0].public_key, new[0].access, new.len()),
        (terms.public_key, terms.access, terms.holders)
    );
    new
}

fn fails_at_the_tag(terms: &Terms, offered: &[Option<&KeyShare>]) {
    for (share, evaluated) in finish(handovers(terms, offered)) {
        assert_eq!(failed_check(&share), "the tag of the key shares");
        assert!(!evaluated, "the one-way function was evaluated on a related key");
    }
}

#[test]
fn one_key_survives_refresh_loss_growth_and_a_move_to_strangers() {
    let first = shares(2, 3);
    let refreshed = reshare(&terms(&first, 2, 3), &[Some(&first[0]), Some(&first[1]), Some(&first[2])]);
    let repaired = reshare(&terms(&first, 2, 3), &[Some(&refreshed[0]), None, Some(&refreshed[2])]);
    let grown = reshare(&terms(&first, 3, 5), &[None, Some(&repaired[2]), None, None, Some(&repaired[1])]);
    reshare(&terms(&first, 2, 2), &[None, None, Some(&grown[4]), None, Some(&grown[0]), Some(&grown[2])]);
}

#[test]
fn a_helper_can_be_added_and_removed_but_only_with_everyone_agreeing() {
    let first = shares(2, 2);
    let (three, offered) = (terms(&first, 2, 3), [Some(&first[0]), Some(&first[1]), None]);
    let with_helper = Terms { access: Access { threshold: 2, helpers: 1 }, ..three };
    let helped = reshare(&with_helper, &offered);
    reshare(&terms(&first, 2, 2), &[Some(&helped[0]), Some(&helped[1]), Some(&helped[2])]);

    assert!(is_refused(&offer(&three, &[Some(&helped[0]), None, Some(&helped[2])])[0]));
    memory::run(3, |mut net| {
        let me = net.me();
        let result = hand_over(&mut net, if me == 0 { &with_helper } else { &three }, offered[me]);
        assert_eq!(failed_check(&result), "agreement on the session");
    });
}

#[test]
fn old_and_new_shares_do_not_combine() {
    let old = shares(2, 3);
    let terms = terms(&old, 2, 3);
    let new = reshare(&terms, &[Some(&old[0]), Some(&old[1]), None]);
    let secrets = |shares: &[KeyShare]| reconstruct(shares, PartySet::all(2));
    assert_ne!(secrets(&new)[1], secrets(&old)[1], "xi was not renewed");
    let mut pair_keys = HashSet::new();
    for shares in [&old, &new] {
        for (i, j) in [(0, 1), (0, 2), (1, 2)] {
            assert_eq!(shares[i].pair_keys[j], shares[j].pair_keys[i]);
            assert!(pair_keys.insert(shares[i].pair_keys[j]), "a pair key was used twice");
        }
    }
    assert_ne!(secrets(&[old[0].clone(), new[1].clone()])[0], secrets(&old)[0]);
    assert!(offer(&terms, &[Some(&old[0]), Some(&new[1]), None]).iter().all(is_refused));

    let mut relabelled = old[0].clone();
    relabelled.group = new[0].group;
    fails_at_the_tag(&terms, &[Some(&relabelled), Some(&new[1]), None]);
}

#[test]
fn a_dealer_cannot_shift_the_secrets() {
    let old = shares(2, 3);
    for shifted in 1..8 {
        let mut bad = old[0].clone();
        (0..3).filter(|i| shifted >> i & 1 == 1).for_each(|i| bad.secrets[i] ^= Gf128::ONE);
        fails_at_the_tag(&terms(&old, 2, 3), &[None, Some(&old[1]), None, Some(&bad)]);
    }
}

/// A false identity changes the honest dealer's Lagrange coefficient. The cheater can then cancel the
/// polynomial's other coefficient, so that the box receives a multiple of the secrets.
#[test]
fn a_dealer_cannot_scale_the_secrets() {
    let old = shares(2, 3);
    let mut bad = old[0].clone();
    (bad.me, *bad.secrets) = (2, old[0].secrets.map(|share| share * Gf128::new(3)));
    let [scaled, real] = [[&old[0], &old[1], &bad], [&old[0], &old[1], &old[2]]]
        .map(|shares| reconstruct(&shares.map(KeyShare::clone), PartySet::new([1, 2])));
    assert!(scaled != real && scaled[0] * real[1] == scaled[1] * real[0]);
    fails_at_the_tag(&terms(&old, 2, 3), &[Some(&bad), Some(&old[1]), None]);
}

#[test]
fn even_all_dealers_together_cannot_substitute_a_key() {
    let (real, mut other) = (shares(2, 3), shares(2, 3));
    other.iter_mut().for_each(|share| share.public_key = real[0].public_key);
    for (share, evaluated) in
        finish(handovers(&terms(&real, 2, 2), &[None, None, Some(&other[0]), Some(&other[1])]))
    {
        assert_eq!((failed_check(&share), evaluated), ("validation of the reshared key", true));
    }
}

#[test]
fn nothing_is_handed_over_on_bad_or_disputed_terms() {
    let (old, other) = (shares(2, 3), shares(2, 3));
    let good = terms(&old, 3, 3);
    let nobody_finishes =
        |terms: &Terms, offered: &[Option<&KeyShare>]| offer(terms, offered).iter().all(Result::is_err);
    assert!(nobody_finishes(&good, &[None, None, None]));
    assert!(nobody_finishes(&good, &[Some(&old[0]), None, None]));

    let offered = [Some(&old[0]), Some(&old[1]), None];
    for bad in [terms(&other, 2, 3), terms(&old, 1, 3), terms(&old, 4, 3), terms(&old, 2, 4)] {
        assert!(nobody_finishes(&bad, &offered));
    }
    for (ours, theirs) in
        [(good, terms(&other, 3, 3)), (good, terms(&old, 2, 3)), (terms(&old, 2, 3), terms(&old, 2, 2))]
    {
        memory::run(3, |mut net| {
            let me = net.me();
            let result = hand_over(&mut net, if me == 2 { &theirs } else { &ours }, offered[me]);
            assert_eq!(failed_check(&result), "agreement on the session");
        });
    }
}

#[test]
fn an_offer_must_name_an_old_holder_that_nobody_else_names() {
    let old =
        crate::keygen::split(&SecretKey::generate(SCHEME), Access { threshold: 2, helpers: 1 }, 3).unwrap();
    // Party 2 poses as a holder that is present, as itself although it is a helper, and as three strangers.
    for identity in [0, 2, 3, 32, 200] {
        memory::run(3, |mut net| {
            let me = net.me();
            if me < 2 {
                let result = hand_over(&mut net, &terms(&old, 2, 3), Some(&old[me]));
                return assert_eq!(failed_check(&result), "the identities of the old holders");
            }
            let offers = net.exchange(&[&[identity][..], &old[2].group_digest()].concat()).unwrap().concat();
            agree_on_name(&mut net, &[b"hand over", &old[2].public_key.label(), &[3, 2, 0], &offers])
                .unwrap();
        });
    }
}

#[test]
fn an_offer_made_to_only_some_parties_is_noticed() {
    let old = shares(2, 3);
    memory::run(3, |mut net| {
        let me = net.me();
        if me < 2 {
            let result = hand_over(&mut net, &terms(&old, 2, 3), Some(&old[me]));
            return assert_eq!(failed_check(&result), "agreement on the session");
        }
        net.send(0, &[&[2][..], &old[2].group_digest()].concat()).and(net.send(1, &[0; 33])).unwrap();
        net.recv(0, 33).and(net.recv(1, 33)).unwrap();
        net.exchange(&[0; 32]).unwrap();
        // Each honest party gets its own name for the session back.
        for peer in [0, 1] {
            net.recv(peer, 32).and_then(|message| net.send(peer, &message)).unwrap();
        }
    });
}

#[test]
fn only_all_new_holders_in_their_order_can_run_the_box() {
    let old = shares(2, 2);
    let three = || handovers(&terms(&old, 2, 3), &[Some(&old[0]), Some(&old[1]), None]);
    let (mut fewer, mut rotated) = (three(), three());
    fewer.pop();
    rotated.rotate_left(1);
    assert!([fewer, rotated].into_iter().flat_map(finish).all(|(share, _)| is_refused(&share)));
}

#[test]
fn pieces_of_two_attempts_do_not_mix() {
    let old = shares(2, 2);
    let [mut first, mut second] =
        [(); 2].map(|()| handovers(&terms(&old, 2, 2), &[Some(&old[0]), Some(&old[1])]));
    for (share, _) in finish(vec![first.remove(0), second.remove(1)]) {
        assert_eq!(failed_check(&share), "agreement on the session");
    }
}

/// A link that records the pieces sent over it.
struct Tapped(Box<dyn Link>, Arc<Mutex<Vec<Gf128>>>);

impl Link for Tapped {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        if message.len() == 48 {
            self.1
                .lock()
                .unwrap()
                .extend(message.as_chunks().0.iter().map(|&bytes| Gf128::from_bytes(bytes)));
        }
        self.0.send(depth, message)
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.0.recv(message)
    }
}

/// Over two attempts, a sum of pieces cancels their randomness only if it takes all pieces of a secret.
#[test]
fn pieces_are_fresh_and_all_are_needed() {
    let (old, pieces) = (shares(2, 2), Arc::new(Mutex::new(Vec::new())));
    let (terms, offered) = (terms(&old, 3, 3), [None, None, None, Some(&old[0]), Some(&old[1])]);
    for _ in 0..2 {
        let mut mesh = memory::mesh(5);
        for link in &mut mesh[3] {
            *link = link.take().map(|link| Box::new(Tapped(link, pieces.clone())) as _);
        }
        std::thread::scope(|scope| {
            for (links, old) in mesh.into_iter().zip(offered) {
                scope.spawn(move || hand_over(&mut memory::named(links), &terms, old).unwrap());
            }
        });
    }
    let (pieces, summands) = (pieces.lock().unwrap(), old[0].summands(PartySet::all(2)));
    let span = |elements: &[Gf128]| {
        elements
            .iter()
            .fold(vec![Gf128::ZERO], |sums, &next| sums.iter().flat_map(|&sum| [sum, sum ^ next]).collect())
    };
    let telling = span(&summands);
    assert_eq!(
        (pieces.len(), span(&pieces).iter().filter(|sum| telling.contains(sum)).count()),
        (18, 1 << 6)
    );
}

#[test]
fn old_shares_are_replaced_only_by_a_complete_new_sharing_of_the_same_key() {
    let (old, other) = (shares(2, 2), shares(2, 2));
    let [new, rival] = [(); 2].map(|()| reshare(&terms(&old, 2, 2), &[Some(&old[0]), Some(&old[1])]));
    // What a leaving party concludes from two holders. One without a share hangs up.
    let verdict = |saved: [Option<&KeyShare>; 2]| {
        let party = |mut net: Net| match saved.get(net.me()) {
            Some(Some(share)) => confirm(&mut net, &share.public_key, 2, Some(share)).ok(),
            Some(None) => None,
            None => confirm(&mut net, &old[0].public_key, 2, None).ok(),
        };
        memory::run(3, party).remove(2)
    };
    let confirmed = verdict([Some(&new[0]), Some(&new[1])]).unwrap();
    assert!(confirmed.replaces(&old[0]) && confirmed.replaces(&rival[0]));
    assert!(!confirmed.replaces(&new[0]) && !confirmed.replaces(&other[0]));
    assert!(verdict([Some(&new[0]), None]).is_none());
    assert!(verdict([Some(&new[0]), Some(&rival[1])]).is_none());
    assert!(verdict([Some(&other[0]), Some(&other[1])]).is_none());
}

/// Party 2 has no new share in any of these cases, so nobody may erase an old one.
#[test]
fn no_holder_can_be_left_out_of_the_confirmation() {
    let new = shares(2, 3);
    let confirmed = |holders: [usize; 3], last: Option<&KeyShare>| {
        memory::run(3, |mut net| {
            let me = net.me();
            let share = if me < 2 { Some(&new[me]) } else { last };
            confirm(&mut net, &new[0].public_key, holders[me], share).is_ok()
        })
    };
    assert_eq!(confirmed([3; 3], None), [false; 3]);
    assert_eq!(confirmed([3; 3], Some(&new[1])), [false; 3]);
    assert_eq!(confirmed([2; 3], None), [false; 3]);
    assert_eq!(confirmed([3, 3, 2], None), [false; 3]);
    let absent = memory::run(2, |mut net| {
        let share = &new[net.me()];
        confirm(&mut net, &share.public_key, 3, Some(share)).is_ok()
    });
    assert_eq!(absent, [false; 2]);
}

/// Otherwise it could erase its share without having heard from a holder that is not on its list.
#[test]
fn a_leaving_party_with_another_list_of_members_gets_no_confirmation() {
    let new = shares(2, 2);
    for list in [b"a, b, guest", b"a, c, guest"] {
        let confirmed = memory::run(3, |mut net| {
            let share = new.get(net.me());
            net.bind(if share.is_some() { b"a, b, guest" } else { list });
            confirm(&mut net, &new[0].public_key, 2, share).is_ok()
        });
        assert_eq!(confirmed, [true, true, list == b"a, b, guest"]);
    }
}

#[test]
fn an_unfinished_handover_is_wiped() {
    let old = shares(2, 2);
    for handover in handovers(&terms(&old, 2, 2), &[Some(&old[0]), Some(&old[1])]) {
        // No other field comes near the 48 bytes of the summands in zeros.
        assert!(remains::remains(handover).windows(48).any(|bytes| bytes == [0; 48]));
    }
}
