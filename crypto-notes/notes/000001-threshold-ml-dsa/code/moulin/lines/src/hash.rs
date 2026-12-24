//! The three hashes of the coin, which the proof treats as random oracles.
use moulin_core::hash::g;
use moulin_core::secret::Secret;

/// The labels, after the prefix that all labels of Moulin share.
const SIGNS: &str = "lines/signs";
const PIECE: &str = "lines/piece";
const BIND: &str = "lines/bind";

/// The bytes of a dealer's piece of the coin.
pub const PIECE_BYTES: usize = 64;
/// The bytes of a binding hash. It is as long as a commitment to a dither seed, so that it fixes the piece.
pub const BIND_BYTES: usize = 192;

/// A dealer's piece of the coin. It follows from the dither seeds, so a replay of the dealer has it.
pub fn piece(session: &[u8], seeds: &[u8]) -> Secret<Vec<u8>> {
    ct::wiped!(131_072, {
        let mut out = Secret::new(vec![0; PIECE_BYTES]);
        g(PIECE, &[session, seeds]).fill(&mut out);
        out
    })
}

/// The binding hash of the piece of the dealer with this number.
pub fn bind(session: &[u8], number: [u8; 2], piece: &[u8]) -> Vec<u8> {
    let mut out = vec![0; BIND_BYTES];
    g(BIND, &[session, &number, piece]).fill(&mut out);
    out
}

/// The first count bytes of the public signs of one direction. In a batch the coin is the pieces of all dealers.
pub fn signs(session: &[u8], coin: &[u8], direction: u16, count: usize) -> Vec<u8> {
    let mut out = vec![0; count];
    g(SIGNS, &[session, coin, &direction.to_le_bytes()]).fill(&mut out);
    out
}
