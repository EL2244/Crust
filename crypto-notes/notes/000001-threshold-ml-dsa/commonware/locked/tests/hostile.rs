//! Altered bytes, and cheaters that alter and invent pieces of a session.

mod four;
mod net;

use bytes::Bytes;
use chain_core::{SIGNATURE, list};
use chain_locked::prepare::wire::{CARD, HEAD, Head, PIECE, Pipe};
use chain_locked::{Certificate, Cut, Outbox, Trim, Vote, client::Keys, service::vouched};
use chain_relay::Layout;
use chain_scheme::Digest48;
use commonware_codec::{Decode, DecodeExt, FixedSize};
use commonware_cryptography::certificate::{Attestation, Scheme as _};
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Runner as _, deterministic::Runner};
use commonware_utils::{Participant, test_rng};
use four::{Four, Queue, passes};
use futures::FutureExt;
use harness::seed::fixed;
use net::{Change, EPOCH, Net};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::{sync::Arc, time::Duration};

/// One change from place `from` on, chosen by `n`.
fn alter(message: &[u8], from: usize, n: u64) -> Vec<u8> {
    let coins = fixed::<16>("chain-locked/alter", n);
    let room = message.len() - from;
    let pick = u32::from_be_bytes(coins[..4].try_into().unwrap()) as usize;
    let (mut out, place) = (message.to_vec(), from + pick % if coins[8] < 96 { room.min(80) } else { room });
    match coins[9] % 5 {
        0 => out[place] ^= 1 << (coins[10] % 8),
        1 => out[place] = out[place].wrapping_add(1 + coins[10] % 6),
        2 => out.truncate(place),
        3 => out.extend_from_slice(&coins[..1 + usize::from(coins[10] % 8)]),
        _ => out[place..].iter_mut().take(8).for_each(|byte| *byte = !*byte),
    }
    out
}

#[test]
fn altered_objects_pass_no_check_and_cause_no_panic() {
    let four = Four::new();
    let (subjects, voters) = (four.subjects(), four.parties[0].voters());
    let (committee, domain) = (voters.committee(), voters.domain());
    let (at, _) = vouched(committee, domain, 7, 3, &four.card).unwrap();
    let short = [&four.card[..at], &list::shorten(4, 3, 2, &four.card[at..]).unwrap()].concat();
    assert!(Keys::new(committee, domain, 7, &short).is_some());
    let (mut pipe, mut pieces) = (Pipe::default(), Vec::new());
    pipe.put(
        0,
        Head { term: [1; 8], epoch: 7, attempt: 0, kind: CARD, about: 0 },
        vec![5; PIECE + 90].into(),
    );
    pipe.pump(1000, 1000, 0, |_, piece| {
        pieces.push(piece);
        true
    });
    assert!(pieces.len() == 2 && pieces.iter().all(|piece| Head::read(piece).is_some()));
    for n in 0..600 {
        let scheme = four.scheme(0, Outbox::new(false).0);
        for (subject, whole) in subjects[1..].iter().zip(&four.certificates) {
            let bytes = alter(whole, 0, n);
            let shape = Cut.frame(4, &bytes).and_then(|frame| Cut.shape(4, &frame));
            assert!(shape.is_none_or(|shape| shape.signers.len() <= 5));
            let decoded = Certificate::decode_cfg(Bytes::from(bytes), &4);
            assert!(decoded.is_err() || !passes(&scheme, *subject, &decoded.unwrap()));
        }
        for (k, vote) in four.votes.iter().enumerate() {
            let mut bytes = alter(vote, 0, n);
            bytes.resize(Vote::SIZE, 0);
            let signed = bytes[..1 + SIGNATURE] == vote[..1 + SIGNATURE];
            let signature = Vote::decode(Bytes::from(bytes)).unwrap().into();
            let vote = [Attestation { signer: Participant::new(1), signature }];
            let verdict =
                scheme.verify_attestations::<_, Digest48, _>(&mut test_rng(), subjects[k], vote, &Sequential);
            assert!(k == 2 || signed || verdict.invalid.len() == 1);
        }
        let card = alter(&four.card, 0, n);
        assert!(card.starts_with(&four.card) || vouched(committee, domain, 7, 3, &card).is_none());
        assert!(Keys::new(committee, domain, 7, &alter(&short, 0, n)).is_none());
        for piece in &pieces {
            let altered = alter(piece, 0, n);
            let read = Head::read(&altered);
            assert!(read.is_none() || altered.len() == piece.len());
            assert!(read.is_none_or(|(_, total, at, data)| at % PIECE == 0 && at + data.len() <= total));
        }
    }
}

#[test]
fn a_short_vote_grows_to_its_size_at_most() {
    let four = Four::new();
    for (count, len) in [(Vote::SIZE, 1 + Vote::SIZE), (Vote::SIZE + 1, 3), (65535, 3)] {
        let message = [&[7][..], &(count as u16).to_be_bytes()].concat();
        let mut trim = Trim(Queue(four.who[1].clone(), vec![vec![1], message]));
        let mut next = || trim.recv().now_or_never().unwrap().unwrap().1.as_ref().len();
        assert_eq!((next(), next()), (len, 1));
    }
}

/// f members change a quarter of their pieces and send others of their own making. In half of the runs the first
/// coordinator is among them.
#[test]
fn sessions_end_with_a_card_beside_f_cheaters() {
    let cases = std::env::var("HOSTILE_CASES").map_or(12, |cases| cases.parse().unwrap());
    for seed in 0..cases {
        Runner::seeded(seed).start(|context| async move {
            let n = [4, 7][seed as usize % 2];
            let (f, count) = ((n - 1) / 3, Arc::new(AtomicU64::new(seed << 32)));
            let first = EPOCH as usize + if seed % 4 < 2 { 0 } else { f + 1 };
            let cheaters: Vec<usize> = (0..f).map(|k| (first + k) % n).collect();
            let next = count.clone();
            let change: Change = Arc::new(move |_, _, bytes| {
                let case = next.fetch_add(1, SeqCst);
                if case % 4 == 0 {
                    // The term and the epoch stay, and the stated length follows a short piece.
                    *bytes = alter(bytes, 16, case);
                    if (HEAD..HEAD + PIECE).contains(&bytes.len()) && bytes[23..HEAD] == [0; 4] {
                        let len = (bytes.len() - HEAD) as u32;
                        bytes[19..23].copy_from_slice(&len.to_be_bytes());
                    }
                }
                Head::read(bytes).is_some()
            });
            let mut net = Net::new(context, n).await;
            net.config.patience = Duration::from_secs(5);
            let cheats: Vec<_> = cheaters.iter().map(|i| (*i, change.clone())).collect();
            let mut net = net.begin(&[], &cheats).await;
            let term = net.parties[0].voters().domain()[..8].to_vec();
            for _ in 0..60 {
                for cheater in &cheaters {
                    let coins = fixed::<64>("chain-locked/invent", count.fetch_add(1, SeqCst));
                    let body: Vec<u8> =
                        coins[4..4 + usize::from(coins[3] % 60)].iter().map(|b| b % 9).collect();
                    let head = [coins[0] % 3, coins[1] % 35, coins[2] % 2 * (coins[2] % 9)];
                    let sizes = [(body.len() as u32).to_be_bytes(), [0; 4]].concat();
                    let piece = [&term[..], &EPOCH.to_be_bytes(), &head, &sizes, &body].concat();
                    net.raw[*cheater].as_mut().unwrap().send(Recipients::All, piece, false);
                }
                net.context.sleep(Duration::from_millis(50)).await;
            }
            net.context.sleep(Duration::from_secs(5 * f as u64 + 4)).await;
            let mut honest = (0..n).filter(|i| !cheaters.contains(i));
            assert!(honest.all(|i| net.desk(i).lock().cards.contains_key(&EPOCH)), "seed {seed}");
            let blocked = net.oracle.blocked().await.unwrap();
            assert!(blocked.iter().all(|(_, peer)| cheaters.iter().any(|i| net.who[*i] == *peer)));
        });
    }
}
