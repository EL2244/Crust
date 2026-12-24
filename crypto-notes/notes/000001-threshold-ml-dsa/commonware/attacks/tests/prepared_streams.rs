//! Losses, slow links and cheaters against the streams of chain-prepared, between one reader and its holders.
//! A tick is two network delays. The file of streams is the crate's own, laid by build.rs. Ideal, in the function link:
//! one window, a holder that serves each request in the next tick, and requests and confirmations that take no time
//! on the link. Its first chunk comes after a whole pace.
#![cfg(feature = "prepared")]

mod board {
    pub use chain_prepared::board::{Entry, max_entry};
}
mod coding {
    pub use chain_prepared::streams::{Shards, fragment, max_fragment};
}
include!(concat!(env!("OUT_DIR"), "/streams.rs"));

use bytes::Bytes;
use chain_attacks::played;
use std::collections::VecDeque;
use streams::*;

fn chunks(count: usize) -> Bytes {
    (0..count * CHUNK).map(|at| (at % 251) as u8).collect()
}

fn asked(requests: Vec<(u8, Message)>) -> Vec<(u8, Name, Asked)> {
    let read = |(peer, request)| match request {
        Message::Want(name, at, count, again) => (peer, name, (at, count, again)),
        _ => unreachable!("a request"),
    };
    requests.into_iter().map(read).collect()
}

/// So many copies of a piece open gap ticks apart. The link loses all that the holder sends up to the tick outage, and
/// all requests up to the tick deaf. It carries one chunk in pace ticks, or a window in each tick at pace 0. Gives the
/// delays until all are held, and the chunks sent.
fn link(count: usize, bytes: Bytes, gap: u64, pace: u64, (outage, deaf): (u64, u64)) -> (u64, usize) {
    let (mut reader, mut holder) = (Streams::<u8>::new(), Streams::<u8>::new());
    let want = |upto: usize, done: &[bool]| -> Wanted<u8> {
        (0..upto).filter(|k| !done[*k]).map(|k| ((0, (HEAD, [k as u8; 48])), (0, bytes.len()))).collect()
    };
    let (mut done, mut opened) = (vec![false; count], if gap == 0 { count } else { 1 });
    let (mut asks, mut link, mut sent) = (reader.keep(want(opened, &done)), VecDeque::new(), 0);
    for tick in 1.. {
        for (_, name, ask) in asked(std::mem::take(&mut asks)).into_iter().filter(|_| tick > deaf) {
            let mut out = holder.serve(&9, name, &bytes, ask);
            sent += out.len();
            if ask.1 == 0 {
                out.push(Message::Chunk(name, 0, 0, Bytes::new()));
            }
            link.extend(out.into_iter().filter(|_| tick > outage));
        }
        let mut room = if pace == 0 { WINDOW } else { usize::from(tick % pace == 0) };
        // A confirmation takes no time on the link.
        while let Some(Message::Chunk(_, total, ..)) = link.front()
            && (*total == 0 || room > 0)
        {
            room -= usize::from(*total > 0);
            let Some(Message::Chunk(name, total, at, chunk)) = link.pop_front() else { unreachable!() };
            let (requests, whole) = reader.take(&0, name, total as usize, at as usize, &chunk);
            asks.extend(requests.into_iter().map(|request| (0, request)));
            if whole.is_some() {
                done[usize::from(name.1[0])] = true;
                asks.extend(reader.keep(want(opened, &done)));
            }
        }
        if done.iter().all(|done| *done) {
            return (2 * tick, sent);
        }
        asks.extend(reader.tick());
        holder.tick();
        if gap > 0 && tick % gap == 0 && opened < count {
            opened += 1;
            asks.extend(reader.keep(want(opened, &done)));
        }
    }
    unreachable!()
}

#[test]
fn chunks_that_were_served_and_lost_return_one_in_each_wait() {
    for (outage, wanted) in [(0, (2, 16)), (1, (3144, 32)), (5, (3862, 33)), (20, (4508, 34))] {
        let line = |(delays, sent)| format!("held after {delays} delays, {sent} chunks sent");
        let name = format!("16 streams of one chunk after an outage of {} delays", 2 * outage);
        played(&name, &line(link(16, chunks(1), 0, 0, (outage, 0))), &line(wanted));
    }
}

#[test]
fn a_slow_link_carries_repeats() {
    let range = |gap| {
        let runs = (20..=80).map(|pace| (link(48, chunks(1), gap, pace, (0, 0)), 2 * pace));
        let (sent, took): (Vec<_>, Vec<_>) =
            runs.map(|((delays, sent), one)| (sent as u64, delays / one)).unzip();
        let ends = |all: Vec<u64>| format!("{} to {}", all.iter().min().unwrap(), all.iter().max().unwrap());
        format!("{} chunks, held after the time for {}", ends(sent), ends(took))
    };
    played(
        "48 pieces of one chunk, one chunk in 40, 42 and so on to 160 delays, opened at once",
        &range(0),
        "48 to 81 chunks, held after the time for 48 to 48",
    );
    for (gap, wanted) in [
        (1, "50 to 66 chunks, held after the time for 50 to 50"),
        (2, "50 to 67 chunks, held after the time for 50 to 51"),
        (3, "51 to 68 chunks, held after the time for 51 to 52"),
    ] {
        played(&format!("the same, opened {} delays apart", 2 * gap), &range(gap), wanted);
    }
    played(
        "the same, opened at once, one chunk in 2 delays",
        &format!("{} chunks", link(48, chunks(1), 0, 1, (0, 0)).1),
        "48 chunks",
    );
    for (pace, wanted) in
        [(100, "55, 105, 205"), (255, "72, 122, 222"), (256, "174, 499, 1617"), (400, "174, 499, 1617")]
    {
        let sent = [50, 100, 200].map(|size| link(1, chunks(size), 0, pace, (0, 0)).1.to_string()).join(", ");
        played(&format!("pieces of 50, 100 and 200 chunks, one chunk in {} delays", 2 * pace), &sent, wanted);
    }
}

/// Each mean runs over all outages from 4 ticks, which lose the first request of each piece, to 100, 300 or 1,000.
#[test]
fn lost_requests_of_different_ticks_return_together() {
    for (count, wanted) in [(1, "51, 149, 220"), (4, "51, 150, 220")] {
        let after = |deaf| link(count, chunks(1).slice(..600), 1, 0, (0, deaf)).0 - 2 * deaf;
        let mean =
            |last: u64| format!("{:.0}", (4..=last).map(after).sum::<u64>() as f64 / (last - 3) as f64);
        let name = format!(
            "{count} of 600 bytes, 2 delays apart, mean delays after requests were lost for 8 to 200, 600 or 2,000"
        );
        played(&name, &[100, 300, 1000].map(mean).join(", "), wanted);
    }
}

/// A stream of an older round has this bound and gets no answer. A newer one of a full chunk opens beside it.
fn beside_an_older_stream(bound: usize) -> String {
    let (mut reader, mut holder, bytes) = (Streams::<u8>::new(), Streams::<u8>::new(), chunks(1));
    let (old, new) = ((HEAD, [1; 48]), (HEAD, [2; 48]));
    let mut asks = reader.keep(Wanted::from([((0, old), (0, bound))]));
    asks.extend(reader.keep(Wanted::from([((0, old), (0, bound)), ((0, new), (1, CHUNK))])));
    for tick in 1..=10_000 {
        for (_, name, ask) in asked(std::mem::take(&mut asks)).into_iter().filter(|ask| ask.1 == new) {
            for chunk in holder.serve(&9, name, &bytes, ask) {
                let Message::Chunk(name, total, at, chunk) = chunk else { unreachable!() };
                if reader.take(&0, name, total as usize, at as usize, &chunk).1.is_some() {
                    return format!("held after {} delays", 2 * tick);
                }
            }
        }
        asks.extend(reader.tick());
        holder.tick();
    }
    "not held in 20,000 delays".into()
}

#[test]
fn an_older_stream_with_no_answer_keeps_the_window() {
    let name = |bound| format!("a full chunk beside an older stream of {bound} that gets no answer");
    played(&name("960 KiB and a byte"), &beside_an_older_stream(15 * CHUNK + 1), "not held in 20,000 delays");
    played(&name("960 KiB"), &beside_an_older_stream(15 * CHUNK), "held after 2 delays");
}

/// The reader drops a stream of 15 chunks from peer 0, which confirms this or not, and may send a short chunk that
/// nobody asked for in each third tick. Then the reader wants two chunks from peer 0 and two from peer 1. Gives the
/// chunks that it asks for.
fn room(confirms: bool, sends: bool) -> String {
    let name = |k| (HEAD, [k; 48]);
    let mut reader = Streams::<u8>::new();
    reader.keep(Wanted::from([((0, name(0)), (0, 15 * CHUNK))]));
    reader.keep(Wanted::new());
    if confirms {
        reader.take(&0, name(0), 0, 0, &[]);
    }
    for tick in 1..=2000 {
        if sends && tick % 3 == 0 {
            reader.take(&0, name(1), 9, 0, &[7; 9]);
        }
        reader.tick();
    }
    let asks = asked(reader.keep(Wanted::from([0, 1].map(|peer| ((peer, name(2)), (0, 2 * CHUNK))))));
    let of = |peer| asks.iter().filter(|ask| ask.0 == peer).map(|ask| ask.2.1).sum::<u8>();
    format!("{} from this peer, {} from another", of(0), of(1))
}

#[test]
fn a_peer_keeps_the_marks_of_its_own_window() {
    let name = |how| format!("chunks asked of two, 4,000 delays after a drop, {how}");
    played(&name("no confirmation, unasked chunks"), &room(false, true), "1 from this peer, 2 from another");
    played(&name("no confirmation, a silent peer"), &room(false, false), "2 from this peer, 2 from another");
    played(&name("a confirmation, unasked chunks"), &room(true, true), "2 from this peer, 2 from another");
}

/// The reader asks an honest holder, party 3 of 7, for its fragment of a cheater's head, and the link holds the chunk
/// until the next session. There the holder is party k of n, and the cheater posts a head under the same digest or
/// another. The play starts where the board wants the fragment, makes the actor's calls at the end of a session, and
/// runs the test of a fragment, on whose failure the actor blocks the sender.
fn late_chunk(again: bool, n: usize, k: u16) -> &'static str {
    let (mut reader, mut holder, head) = (Streams::<u8>::new(), Streams::<u8>::new(), chunks(1));
    let want = |digest, n| Wanted::from([((0, (HEAD | SHARD, [digest; 48])), (0, max_fragment(n, CHUNK)))]);
    let [(_, name, ask)] = asked(reader.keep(want(1, 7)))[..] else { panic!("one request") };
    let held = holder.serve(&9, name, &fragment(7, 3, &head), ask);
    reader.keep(Wanted::new());
    (0..1000).for_each(|_| drop(reader.tick()));
    reader.close();
    reader.keep(want(if again { 1 } else { 2 }, n));
    let [Message::Chunk(name, total, at, chunk)] = &held[..] else { panic!("one chunk") };
    match reader.take(&0, *name, *total as usize, *at as usize, chunk).1 {
        Some(bytes) if Shards::default().take(n, k, bytes.clone().into()).is_none() => {
            "the holder is blocked"
        }
        Some(_) => "the fragment passes",
        None => "the chunk is dropped",
    }
}

#[test]
fn a_digest_that_stands_again_in_the_next_session() {
    let name = |how| format!("a chunk comes one session late, {how}");
    played(
        &name("same digest, the holder at another place"),
        late_chunk(true, 7, 2),
        "the holder is blocked",
    );
    played(&name("same digest, a smaller committee"), late_chunk(true, 4, 3), "the holder is blocked");
    played(&name("same digest, committee and place"), late_chunk(true, 7, 3), "the fragment passes");
    played(&name("another digest"), late_chunk(false, 7, 2), "the chunk is dropped");
}
