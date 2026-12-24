//! The bytes of one pull: a list of three parts over four validators, of which the asker holds two votes.

use chain_relay::{
    Lists, Settings,
    core::{Action, Relay},
};
use commonware_cryptography::Sha256;
use harness::vectors::Vectors;
use std::time::Duration;

#[test]
fn vectors_of_a_pull() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/pull.txt");
    let mut file =
        Vectors::open(path, "One pull with SHA-256, N = 4, parts of 8 bytes and block digests of 32 bytes.");
    let layout = Lists { before: 0, width: 2, after: 0, part: 8, offset: 0 };
    let relay =
        |me: u32| Relay::<_, Sha256>::new(Settings::default(), layout, 1, 4, Some(me), 32, [me as u8; 32]);
    let subject = [&[2, 1, 0xac, 0x02, 0xab, 0x02][..], &[0x55; 32]].concat();
    let vote = |signer: u8, byte: u8| [&subject[..], &[signer], &[byte; 8]].concat();
    let list = [&subject[..], &[0, 4, 0b1011], &[0xa0; 8], &[0xa1; 8], &[0xa3; 8]].concat();
    let (mut holder, mut asker) = (relay(0), relay(2));
    file.bytes("seed of the asker", &[2; 32]);
    file.bytes("certificate", &list);
    for (signer, byte) in [(0, 0xa0), (3, 0xff)] {
        file.bytes("vote", &vote(signer, byte));
        asker.vote(Duration::ZERO, signer.into(), &vote(signer, byte));
    }

    let late = Duration::from_secs(1);
    assert!(holder.broadcast(Duration::ZERO, list.clone().into()));
    let [Action::Broadcast(announce)] = &holder.take()[..] else { panic!("an announcement") };
    file.bytes("announce", announce);
    asker.receive(Duration::ZERO, 0, announce.clone());
    asker.tick(late);
    let [Action::Send(0, ask)] = &asker.take()[..] else { panic!("an ask") };
    file.bytes("ask", ask);
    holder.receive(late, 2, ask.clone());
    holder.tick(late);
    let [Action::Send(2, fill)] = &holder.take()[..] else { panic!("an answer") };
    file.bytes("fill", fill);
    asker.receive(late, 0, fill.clone());
    assert_eq!(asker.take(), [Action::Deliver(0, list.into())]);
    let mut stranger = relay(1);
    stranger.receive(late, 2, ask.clone());
    let [Action::Send(2, refuse)] = &stranger.take()[..] else { panic!("a refusal") };
    file.bytes("refuse", refuse);
    file.finish();
}
