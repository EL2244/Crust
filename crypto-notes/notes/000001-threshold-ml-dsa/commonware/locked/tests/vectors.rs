//! Pins the bytes of votes, certificates, records and pieces.

mod four;

use chain_locked::locks::{message, note};
use chain_locked::prepare::wire::{Head, PARCEL, PIECE, Pipe};
use chain_scheme::simplex;
use four::Four;
use harness::Vectors;

#[test]
fn vectors() {
    let mut v = Vectors::open(
        concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/locked.txt"),
        "Four validators in epoch 7, as tests/four makes them, vote in view 3.\n\
         Votes, certificates, records and the first piece stand as the first 32 bytes of their SHAKE256, all other values in full.",
    );
    let four = Four::new();
    let domain = four.parties[0].voters().domain();
    v.bytes("note", &note(domain, 7));
    v.bytes("message", &message(domain, &simplex::proposal(&four.proposal)));
    for (name, vote) in ["nullify vote", "notarize vote", "finalize vote"].into_iter().zip(&four.votes) {
        v.digest(name, vote);
    }
    v.digest("notarization", &four.certificates[0]);
    v.digest("finalization", &four.certificates[1]);
    v.digest("record of a card", &[&[1], &four.card[..]].concat());
    v.digest("record of a retirement", &[&[2], &four.calls[..]].concat());
    let mut pipe = Pipe::default();
    pipe.put(
        0,
        Head { term: [1; 8], epoch: 7, attempt: 2, kind: PARCEL, about: 0 },
        vec![9; PIECE + 3].into(),
    );
    let mut pieces = Vec::new();
    pipe.pump(1, 1 << 20, 0, |_, piece| {
        pieces.push(piece);
        true
    });
    v.digest("first piece", &pieces[0]);
    v.bytes("last piece", &pieces[1]);
    v.finish();
}
