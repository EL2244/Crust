//! Encodings, and the relay's cuts.

use bytes::Bytes;
use chain_core::{SIGNATURE, list};
use chain_locked::{
    Certificate, Cut, Vote,
    forms::{PLAIN, SIGNED, opened_size},
};
use chain_relay::{
    Layout, Settings,
    core::{Action, Relay},
    wire::Message,
};
use chain_scheme::List;
use commonware_codec::{Decode, DecodeExt, Encode, FixedSize};
use commonware_cryptography::Sha256;
use freshet::{FINAL_LEN, Setting};
use std::time::Duration;

fn certificates(n: usize) -> [Certificate; 3] {
    let t = n - (n - 1) / 3;
    let head = list::encode_head(n, &(0..t).collect::<Vec<_>>()).unwrap();
    let list = List::new([head, vec![7; t * SIGNATURE]].concat().into()).unwrap();
    let opened = Bytes::from(vec![1; opened_size(n)]);
    [
        Certificate::List(list.clone()),
        Certificate::Salted(list, opened),
        Certificate::Signed(vec![2; FINAL_LEN].into()),
    ]
}

#[test]
fn certificates_decode_from_their_one_encoding() {
    for n in [4, 25, 128] {
        for certificate in certificates(n) {
            let bytes = certificate.encode();
            assert!(bytes.len() <= Certificate::max_size(n as u32));
            assert_eq!(Certificate::decode_cfg(bytes.clone(), &n).unwrap(), certificate);
            for cut in [0, 1, 3, bytes.len() - 1] {
                assert!(Certificate::decode_cfg(bytes.slice(..cut), &n).is_err());
            }
            assert!(Certificate::decode_cfg(Bytes::from([&bytes[..], &[0]].concat()), &n).is_err());
            assert!(Certificate::decode_cfg(Bytes::from([&[3], &bytes[1..]].concat()), &n).is_err());
        }
        let mut padded = certificates(n)[1].encode().to_vec();
        *padded.last_mut().unwrap() = 1;
        assert!(Certificate::decode_cfg(Bytes::from(padded), &n).is_err());
    }
}

#[test]
fn the_largest_votes_fit_and_longer_content_is_refused() {
    for n in 4..=128 {
        let setting = Setting::new(n).unwrap();
        assert!(1 + SIGNATURE + setting.first_len() <= Vote::SIZE && setting.second_len() < Vote::SIZE);
    }
    assert_eq!(Vote::SIZE, 5756);
    let vote = Vote::new(2, &[&[5, 0, 6, 0, 0]]);
    assert_eq!(Vote::decode(vote.encode()).unwrap(), vote);
    assert_eq!((vote.content(5), vote.content(2)), (Some(vec![5, 0, 6, 0, 0]), None));
    assert_eq!(Vote::decode(Bytes::from(vec![0; Vote::SIZE])).unwrap().content(1), Some(vec![0]));
}

#[test]
fn the_relay_rebuilds_each_form_from_a_short_frame() {
    for n in [4, 25, 100] {
        for certificate in certificates(n) {
            let body = certificate.encode();
            let frame = Cut.frame(n, &body).unwrap();
            let shape = Cut.shape(n, &frame).unwrap();
            assert!(frame.len() <= 3 + n.div_ceil(8) && shape.tail == 0);
            let parts = &body[shape.head..];
            assert_eq!(parts.len(), shape.signers.len() * shape.part);
            assert_eq!([&frame[..shape.head], parts].concat(), body);
        }
    }
    for frame in [&[][..], &[0], &[1, 0], &[2, 0], &[3], &[1, 0, 5, 1]] {
        assert!(Cut.shape(4, frame).is_none());
    }
    assert!(Cut.frame(4, &[1]).is_none() && Cut.part(&[2; 4000]).is_none() && Cut.part(&[1; 4000]).is_some());
}

#[test]
fn false_offers_of_the_signed_form_do_not_pass_the_holder_of_a_list() {
    let (n, f, t, zero) = (25, 8, 17, Duration::ZERO);
    let subject = |block: u8| [&[0, 5, 3, 2][..], &[block; 32]].concat();
    let relay = |me| Relay::<_, Sha256>::new(Settings::default(), Cut, 5, n, Some(me), 32, [1; 32]);
    let (mut holder, mut asker) = (relay(f), relay(24));
    assert!(holder.broadcast(zero, [&subject(1)[..], &certificates(n)[0].encode()].concat().into()));
    let [Action::Broadcast(announced)] = &holder.take()[..] else { panic!("one announcement") };
    asker.receive(zero, f, announced.clone());
    // The first f signers show the asker a vote on another block, and announce a certificate for it.
    for signer in 0..t {
        let subject = subject(u8::from(signer >= f));
        asker.vote(zero, signer, &[&subject[..], &[signer as u8, PLAIN], &[7; SIGNATURE]].concat());
        if signer < f {
            let (subject, frame, digest) = (subject.into(), vec![SIGNED].into(), vec![9; 32].into());
            asker.receive(zero, signer, Message::Announce { subject, frame, digest }.encode());
        }
    }
    asker.tick(Settings::default().grace);
    assert!(matches!(asker.take()[0], Action::Send(to, _) if to == f));
}
