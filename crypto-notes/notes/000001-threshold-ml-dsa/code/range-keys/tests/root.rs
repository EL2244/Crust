//! A range key under a root. A stock signer stands in for the root.
mod common;
use common::{Committee, DOMAIN};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::Set;
use nilas::list::List;
use nilas_root::{Policy, plain, x509};
use range_keys::root::Approver;
use range_keys::{Abort, Group, Identity, PK_LEN, SIG_LEN, Shape, Terms, card};

const SHAPE: Shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 };

fn policy(suffix: &[u8]) -> Policy {
    Policy { longest: 1000, skew: 50, suffix: suffix.to_vec() }
}

/// A card that the first f + 1 parties of a committee sign by hand, for the list of a group.
fn card_by_hand(c: &Committee, group: &Group, pk: &[u8], terms: &Terms) -> Vec<u8> {
    let (d, string) = (group.f() + 1, card::statement(group, pk, terms));
    let mut out = [pk, &terms.encode(), &(1..=d as u8).collect::<Vec<_>>()].concat();
    for identity in &c.signers[..d] {
        out.extend(identity.sign(&card::VOUCH, &string, &[0; 32]).unwrap());
    }
    out
}

#[test]
fn a_client_needs_the_root_key_alone() {
    let c = common::committee(7, Seeds::Fixed("root"));
    let mut made = common::keygen(&mut Meter::new(7), &c, SHAPE, 0).unwrap();
    let (signature, _) = common::sign(&mut Meter::new(7), &c, &mut made, b"block").unwrap();

    // The approver gives the string that the parties vouched for.
    let string = Approver::new(&DOMAIN, &c.list, policy(b"")).unwrap().plain(&made.card, 990).unwrap();
    assert_eq!(string, card::statement(&c.group, &made.card[..PK_LEN], &common::terms()));
    let root = Identity::from_seed(Set::MlDsa65, &fixed("root", 0)).unwrap();
    let mut credential =
        plain::credential(&string, &root.sign(&plain::RANGE_KEYS, &string, &[0; 32]).unwrap());

    let certified =
        plain::check_under(&plain::RANGE_KEYS, Set::MlDsa65, root.public_key(), &credential).unwrap();
    assert!(
        certified.verify(1500, b"", b"block", &signature)
            && !certified.verify(2001, b"", b"block", &signature)
    );
    assert_eq!(credential.len() + SIG_LEN, 8651);
    credential[100] ^= 1;
    assert!(plain::check_under(&plain::RANGE_KEYS, Set::MlDsa65, root.public_key(), &credential).is_err());
}

#[test]
fn a_stock_validator_takes_the_certificate() {
    use rustls_pki_types::{CertificateDer, UnixTime};
    use webpki::aws_lc_rs::ML_DSA_65;
    let c = common::committee(4, Seeds::Fixed("x509"));
    let mut made = common::keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap();
    let (signature, _) = common::sign(&mut Meter::new(4), &c, &mut made, b"block").unwrap();
    let root = Identity::from_seed(Set::MlDsa65, &fixed("root", 0)).unwrap();
    let anchor = x509::Anchor::new(Set::MlDsa65, root.public_key()).unwrap();
    let approver = Approver::new(&DOMAIN, &c.list, policy(b"")).unwrap();
    let string = approver.x509(&anchor, &made.card, 990).unwrap();
    let holds = |part: &[u8]| string.windows(part.len()).any(|w| w == part);
    let lid: String = c.group.list().hash.iter().map(|x| format!("{x:02x}")).collect();
    assert!(holds(b"\x55\x04\x0b\x13\x0arange-keys") && holds(lid.as_bytes()));

    let leaf = x509::certificate(&anchor, &string, &root.sign(b"", &string, &[0; 32]).unwrap());
    let (top, leaf) = (CertificateDer::from(anchor.certificate()), CertificateDer::from(leaf));
    let anchors = [webpki::anchor_from_trusted_cert(&top).unwrap()];
    let leaf = webpki::EndEntityCert::try_from(&leaf).unwrap();
    let path = |now| {
        let now = UnixTime::since_unix_epoch(std::time::Duration::from_secs(now));
        let usage = webpki::KeyUsage::required(&[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 36]);
        leaf.verify_for_usage(&[ML_DSA_65], &anchors, &[], now, usage, None, None).is_ok()
    };
    assert_eq!([path(999), path(1000), path(2000), path(2001)], [false, true, true, false]);
    assert!(leaf.verify_signature(ML_DSA_65, b"block", &signature).is_ok());
    assert!(leaf.verify_signature(ML_DSA_65, b"other", &signature).is_err());
}

#[test]
fn the_approver_holds_list_domain_and_policy() {
    let c = common::committee(4, Seeds::Fixed("held"));
    let card = common::keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap().card;
    let root = Identity::from_seed(Set::MlDsa65, &fixed("root", 0)).unwrap();
    let anchor = x509::Anchor::new(Set::MlDsa65, root.public_key()).unwrap();
    // Both formats give one verdict.
    let verdict = |approver: &Approver, card: &[u8], now| {
        let refusal = approver.plain(card, now).err();
        assert_eq!(approver.x509(&anchor, card, now).err(), refusal);
        refusal
    };
    let approver = Approver::new(&DOMAIN, &c.list, policy(b"")).unwrap();
    assert_eq!(verdict(&approver, &card, 1000), None);

    // The same list on another domain. The vouches name no domain, so only the seed of the key tells.
    let elsewhere = Approver::new(&[8; 32], &c.list, policy(b"")).unwrap();
    assert_eq!(verdict(&elsewhere, &card, 1000), Some(Abort::List));
    let group = Group::new(&[8; 32], &c.list).unwrap();
    let pk = [&group.rho()[..], &card[32..PK_LEN]].concat();
    let moved = card_by_hand(&c, &group, &pk, &common::terms());
    assert_eq!(verdict(&elsewhere, &moved, 1000), None);
    assert_eq!(verdict(&approver, &moved, 1000), Some(Abort::List));

    // The same keys on a list with another last date, and other keys.
    let keys: Vec<_> = c.identities.iter().map(|i| i.public_key().to_vec()).collect();
    let later = List::encode(Set::MlDsa65, 2, 1 << 41, &keys);
    let other = common::committee(4, Seeds::Fixed("other"));
    for (parties, list) in [(&c, &later), (&other, &other.list)] {
        let theirs = Approver::new(&DOMAIN, list, policy(b"")).unwrap();
        let group = Group::new(&DOMAIN, list).unwrap();
        let own = card_by_hand(parties, &group, &card[..PK_LEN], &common::terms());
        assert_eq!(verdict(&theirs, &own, 1000), None);
        assert_eq!(verdict(&theirs, &card, 1000), Some(Abort::Vouch));
        assert_eq!(verdict(&approver, &own, 1000), Some(Abort::Vouch));
    }

    // Cards that are short, long or altered.
    for len in [0, PK_LEN - 1, PK_LEN + 16, card.len() - 1] {
        assert_eq!(verdict(&approver, &card[..len], 1000), Some(Abort::Malformed), "length {len}");
    }
    assert_eq!(verdict(&approver, &[&card[..], &[0]].concat(), 1000), Some(Abort::Malformed));
    for at in [40, PK_LEN, card.len() - 100] {
        let mut altered = card.clone();
        altered[at] ^= 1;
        assert_eq!(verdict(&approver, &altered, 1000), Some(Abort::Vouch), "place {at}");
    }

    // The clock, the length of the terms and the name.
    let clock = [949, 950, 1050, 1051].map(|now| verdict(&approver, &card, now));
    assert_eq!(clock, [Some(Abort::Terms), None, None, Some(Abort::Terms)]);
    let on = |terms: Terms| card_by_hand(&c, &c.group, &card[..PK_LEN], &terms);
    let long = on(Terms { not_after: 2001, ..common::terms() });
    assert_eq!(verdict(&approver, &long, 1000), Some(Abort::Terms));
    let named = on(Terms { note: b"a.example".to_vec(), ..common::terms() });
    let suffix = Approver::new(&DOMAIN, &c.list, policy(b".example")).unwrap();
    assert_eq!(verdict(&suffix, &named, 1000), None);
    assert_eq!(verdict(&suffix, &card, 1000), Some(Abort::Terms));
    assert_eq!(verdict(&approver, &named, 1000), Some(Abort::Terms));

    // A note that is no DNS name serves the plain format alone.
    let chain = on(Terms { note: b"Chain 1".to_vec(), ..common::terms() });
    let exact = Approver::new(&DOMAIN, &c.list, policy(b"Chain 1")).unwrap();
    assert!(exact.plain(&chain, 1000).unwrap().ends_with(b"\x07Chain 1"));
    assert_eq!(exact.x509(&anchor, &chain, 1000), Err(Abort::Terms));
}

#[test]
fn the_approver_refuses_the_lists_that_parties_refuse() {
    let c = common::committee(4, Seeds::Fixed("lists"));
    let keys: Vec<_> = c.identities.iter().map(|i| i.public_key().to_vec()).collect();
    let new = |t, keys: &[Vec<u8>]| {
        Approver::new(&DOMAIN, &List::encode(Set::MlDsa65, t, 1 << 40, keys), policy(b"")).err()
    };
    assert_eq!(new(2, &keys), None);
    assert_eq!(new(3, &keys), Some(Abort::List));
    assert_eq!(new(2, &keys[..3]), Some(Abort::List));
    assert_eq!(new(2, &[&keys[..3], &keys[..1]].concat()), Some(Abort::List));
    assert_eq!(Approver::new(&DOMAIN, &c.list[1..], policy(b"")).err(), Some(Abort::Malformed));
}
