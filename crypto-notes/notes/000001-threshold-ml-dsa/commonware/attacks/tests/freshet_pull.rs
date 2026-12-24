#![cfg(feature = "locked")]
//! Freshet under the relay: one member lacks a signed finalization that one honest member holds, while the chain stands
//! still. The cheaters announce false ones and answer no ask. They may also show a plain finalize vote, which ranks them
//! before the holder, since a vote with a share is no part of a certificate. Those that were asked may also take the
//! turns, by offers of higher finalizations just before two of them. The relay checks no signature, so filler
//! stands for true ones. Links take 20 ms, and the relay has its default settings.

#[path = "shared/freshet_stored.rs"]
mod stored;

use chain_core::SIGNATURE;
use chain_locked::forms::{PLAIN, SIGNED};
use chain_locked::{Certificate, Cut};
use chain_relay::core::{Action, Relay};
use chain_relay::{Settings, wire::Message};
use commonware_codec::Encode;
use commonware_cryptography::Sha256;
use freshet::FINAL_LEN;
use std::time::Duration;
use stored::stored;

/// The milliseconds until the finalization is given to the engine.
fn pull(n: u32, cheaters: u32, shown: bool, turns: bool, seed: u8) -> u128 {
    let (holds, asks, hop) = (n - 2, n - 1, Duration::from_millis(20));
    let subject = [&[2, 5, 3, 2][..], &[1; 32]].concat();
    let relay =
        |me| Relay::<_, Sha256>::new(Settings::default(), Cut, 5, n as usize, Some(me), 32, [seed; 32]);
    let (mut holder, mut asker) = (relay(holds), relay(asks));
    let whole = [&subject[..], &Certificate::Signed(vec![2; FINAL_LEN].into()).encode()].concat();
    assert!(holder.broadcast(Duration::ZERO, whole.clone().into()));
    let [Action::Broadcast(announced)] = &holder.take()[..] else { panic!("one announcement") };
    let mut mail = vec![(hop, asks, announced.clone())];
    for i in 0..cheaters {
        if shown {
            asker.vote(Duration::ZERO, i, &[&subject[..], &[i as u8, PLAIN], &[7; SIGNATURE]].concat());
        }
        let (subject, frame, digest) =
            (subject.clone().into(), vec![SIGNED].into(), vec![i as u8; 32].into());
        asker.receive(Duration::ZERO, i, Message::Announce { subject, frame, digest }.encode());
    }
    // The cheaters in the order in which they were first asked, and the highest view that they offered.
    let (mut asked, mut view): (Vec<u32>, u8) = (Vec::new(), 3);
    for now in (0..20_000).map(Duration::from_millis) {
        if turns && now.as_millis() % 200 == 199 {
            // One notes its goals in this turn, and the one before it takes both halves with the highest slots.
            let turn = now.as_millis() as usize / 200;
            let two = [Some(turn), turn.checked_sub(1)].into_iter().flatten().filter_map(|k| asked.get(k));
            for i in two.flat_map(|i| [*i; 2]) {
                view += 1;
                let subject = [&[2, 5, view, 2][..], &[1; 32]].concat().into();
                let (frame, digest) = (vec![SIGNED].into(), vec![view; 32].into());
                asker.receive(now, i, Message::Announce { subject, frame, digest }.encode());
            }
        }
        for (_, to, bytes) in mail.extract_if(.., |letter| letter.0 <= now) {
            if to == asks { asker.receive(now, holds, bytes) } else { holder.receive(now, asks, bytes) }
        }
        asker.tick(now);
        holder.tick(now);
        for action in asker.take().into_iter().chain(holder.take()) {
            match action {
                Action::Deliver(_, bytes) if bytes == whole => return now.as_millis(),
                Action::Send(to, bytes) if to >= holds => mail.push((now + hop, to, bytes)),
                Action::Send(to, _) if !asked.contains(&to) => asked.push(to),
                _ => {}
            }
        }
    }
    panic!("the pull ends")
}

#[test]
fn false_announcers_delay_a_pull() {
    let cases =
        [(25, 0, false), (25, 8, false), (25, 8, true), (100, 0, false), (100, 33, false), (100, 33, true)];
    for (n, cheaters, shown) in cases {
        let times: Vec<_> = (0..32).map(|seed| pull(n, cheaters, shown, false, seed)).collect();
        let (mean, most) = (times.iter().sum::<u128>() / 32, times.iter().max().unwrap());
        let name = format!("pull, N = {n}, {cheaters} cheaters, which show a plain vote: {shown}");
        stored(&name, &format!("{mean} ms in the mean of 32 seeds, {most} ms at most"));
    }
}

#[test]
fn cheaters_that_take_the_turns_keep_the_delay() {
    for (n, cheaters) in [(25, 8), (100, 33)] {
        let times: Vec<_> = (0..32).map(|seed| pull(n, cheaters, true, true, seed)).collect();
        let (least, most) = (times.iter().min().unwrap(), times.iter().max().unwrap());
        let name = format!("pull, N = {n}, {cheaters} cheaters, which show a plain vote and take the turns");
        stored(&name, &format!("{least} to {most} ms on 32 seeds"));
    }
}
