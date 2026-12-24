//! The rate of the pipe at its edge.

use chain_locked::prepare::wire::{Head, PARCEL, Pipe};

/// The bytes that leave in the first millisecond at this rate.
fn sent(rate: u64) -> u64 {
    let (mut pipe, mut sent) = (Pipe::default(), 0);
    pipe.put(0, Head { term: [1; 8], epoch: 7, attempt: 0, kind: PARCEL, about: 0 }, vec![9; 100].into());
    pipe.pump(1, rate, 0, |_, piece| {
        sent += piece.len() as u64;
        true
    });
    sent
}

#[test]
fn a_piece_leaves_when_the_credit_just_covers_it() {
    let piece = sent(1000);
    assert!(piece > 100);
    assert_eq!((sent(piece), sent(piece - 1)), (piece, 0));
}
