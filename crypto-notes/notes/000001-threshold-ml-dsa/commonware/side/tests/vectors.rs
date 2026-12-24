//! The byte forms, pinned.

use chain_core::{Digest, committee::Committee};
use chain_side::card::{self, Card, ENROL, Terms};
use chain_side::nilas::vouch_in;
use chain_side::wire::{Form, Message};
use harness::Vectors;

#[test]
fn forms() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/forms.txt");
    let mut vectors = Vectors::open(
        path,
        "A card of members 0, 2 and 6 of 7 on the key of 1,952 bytes 7. Member i has the identity i and the vote key 16 + i in each byte.",
    );
    let terms = Terms { domain: [1; 48], coordinator: 2, generation: 5 };
    let card = Card { terms: terms.clone(), members: 7, signers: vec![0, 2, 6], key: vec![7; 1952] };
    let members: Vec<u8> = (0..7u8).flat_map(|i| [vec![i; 48], vec![i + 16; 1952]].concat()).collect();
    let committee = Committee::decode(&[vec![0, 7], members].concat()).unwrap();
    let vouch = vouch_in(&committee, 3, &card).unwrap();
    let card = card.encode().unwrap();
    let digest = card::digest(&card);
    vectors.bytes("terms", &terms.encode());
    vectors.bytes("card-head", &card[..card::TERMS + 3]);
    vectors.bytes("card-digest", &digest);
    vectors.bytes("vouch", &vouch);
    vectors.bytes("enrol", &card::statement(ENROL, &card::enrolment(1, b"key")));
    vectors.bytes("session", &chain_side::range::enrolment(&terms, 3, b"key"));
    vectors.bytes("own-context", chain_side::range::OWN);
    vectors.digest("blank", &chain_side::range::blank(&terms, 3, 1));
    vectors.bytes("on-header", &card::on_header(&[2; 48]));
    vectors.bytes("on-turn", &card::on_turn(&[2; 48]));
    let cards: Vec<Digest> = (0..3).map(|i| [i; 48]).collect();
    let (top, _) = card::climb(&cards, 2).unwrap();
    vectors.bytes("on-batch", &card::on_batch(card::depth(3), &top));
    vectors.bytes("endorse", &card::endorsement(&card::on_batch(2, &top)));
    vectors.bytes("certificate-head", &card::certificate(&cards, 2, &[]).unwrap());
    let signature = vec![9; 3309];
    let messages = [
        Message::Invite { serial: 1, slot: 4, keep: vec![2, 3] },
        Message::Request { serial: 1, round: 2, height: 3, body: vec![4] },
        Message::Reply { serial: 1, round: 2, vouch: None, body: vec![4] },
        Message::Reply { serial: 1, round: 2, vouch: Some(signature.clone()), body: vec![4] },
        Message::Refuse { serial: 1, round: 2 },
        Message::Opening { coordinator: 1, round: 2, body: vec![4] },
        Message::Piece { coordinator: 1, serial: 2, kind: 3, about: 4, total: 5, offset: 6, body: vec![4] },
        Message::Card { form: Form::Rooted, card, certificate: vec![4] },
        Message::Endorse { window: 1, signature: signature.clone() },
        Message::Sealed { window: 1, cards: cards.clone(), list: vec![4] },
        Message::Signed { height: 1, header: [2; 48], card: digest, signature: signature.clone() },
        Message::Want { card: digest },
        Message::Batch { window: 1, cards: cards.clone() },
        Message::Call { order: 1 },
        Message::Enrol { order: 1, signature: signature.clone(), body: vec![4] },
        Message::Move { order: 1, enrolments: vec![(signature.clone(), vec![4]); 2] },
        Message::Prove { window: 1 },
        Message::Notice { body: vec![4] },
        Message::RootRequest { window: 1, body: vec![4] },
        Message::RootReply { window: 1, body: vec![4] },
        Message::Repair { body: vec![4] },
        Message::RootSigned { cards, signature },
    ];
    for (k, message) in messages.iter().enumerate() {
        let bytes = message.encode(&terms.domain);
        assert_eq!(Message::decode(&terms.domain, &bytes).as_ref(), Some(message));
        assert_eq!(Message::decode(&[0; 48], &bytes), None);
        vectors.digest(&format!("message-{k}"), &bytes);
    }
    vectors.finish();
}
