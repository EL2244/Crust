//! What a party can share on its own, using streams that it has in common with one peer each.

use crate::code::Code;
use tf_core::bits::{bytes, bytes_mut, xor_into};
use tf_core::{BitMatrix, Prg, prg::Seed};
use tf_net::{Net, Result, cheat};

/// Secrets are dealt this many words at a time. The shares of one such *strip* are laid out plane
/// after plane. Not being a power of two, the length spreads the planes over the cache.
pub const STRIP: usize = 136;

/// The seeds of a pair of parties: two for the streams of the lower-numbered one as a dealer, two for
/// those of the other, and one that goes into the random bits that each of them deals.
pub const PAIR_SEEDS: usize = 5;

/// The streams that a dealer has in common with one peer.
struct Streams {
    /// The peer's shares, if it is outside the dealer's court.
    shares: Prg,
    /// The peer's additive shares.
    pads: Prg,
}

/// One party, as a dealer and as a receiver of the others' dealings.
pub struct Dealings {
    /// By party. This party's own entries are not used.
    outgoing: Vec<Streams>,
    incoming: Vec<Streams>,
    matrix: BitMatrix,
}

impl Dealings {
    /// Takes the seeds that this party has in common with each party.
    pub fn new(code: &Code, pairs: &[[Seed; PAIR_SEEDS]]) -> Self {
        let streams = |peer: usize, outgoing: bool| {
            let seeds = &pairs[peer][if (code.me < peer) == outgoing { 0 } else { 2 }..];
            Streams { shares: Prg::new(seeds[0]), pads: Prg::new(seeds[1]) }
        };
        let [outgoing, incoming] =
            [true, false].map(|outgoing| (0..code.parties).map(|peer| streams(peer, outgoing)).collect());
        Self { outgoing, incoming, matrix: code.dealing() }
    }

    /// Shares each bit of `secret`, an even number of words, and returns this party's own share.
    /// The `t` shares that make the polynomial random come from streams; only the court's are sent.
    pub fn deal(&mut self, net: &mut Net, code: &Code, secret: &[u64]) -> Result<Vec<u64>> {
        let (court, rest) = code.court_and_rest();
        let mut shares: Vec<_> =
            court.iter().map(|_| Vec::with_capacity(code.planes() * secret.len())).collect();
        for strip in secret.chunks(STRIP) {
            let length = code.planes() * strip.len();
            let mut known = BitMatrix::zero(self.matrix.lanes(), 64 * strip.len());
            for (&party, share) in rest.iter().zip(known.words_mut().chunks_mut(length)) {
                self.outgoing[party].shares.fill(bytes_mut(share));
                cheat::pad_words(share, "shamir: the shares outside a court");
            }
            known.row_mut(self.matrix.lanes() - 1).copy_from_slice(strip);
            for (share, part) in shares.iter_mut().zip(known.mix_rows(&self.matrix).words().chunks(length)) {
                share.extend_from_slice(part);
            }
        }
        let mut own = Vec::new();
        for (party, mut share) in court.into_iter().zip(shares) {
            cheat::point_words("shamir: dealt share", &mut share);
            if party == code.me {
                own = share;
            } else {
                net.send(party, bytes(&share))?;
            }
        }
        Ok(own)
    }

    /// This party's share of the next secret that another party has dealt.
    pub fn receive(&mut self, net: &mut Net, code: &Code, dealer: usize, share: &mut [u64]) -> Result<()> {
        if code.in_court(dealer, code.me) {
            return net.recv_into(dealer, bytes_mut(share));
        }
        self.incoming[dealer].shares.fill(bytes_mut(share));
        cheat::pad_words(share, "shamir: the shares outside a court");
        Ok(())
    }

    /// Every party shares its `secret` additively, with no messages. `shares` has a place for each.
    pub fn deal_additively<'a>(
        &mut self,
        code: &Code,
        secret: &[u64],
        shares: impl Iterator<Item = &'a mut [u64]>,
    ) {
        for (dealer, share) in shares.enumerate() {
            if dealer == code.me {
                share.copy_from_slice(secret);
                let (before, after) = self.outgoing.split_at_mut(code.me);
                add_pads(share, before.iter_mut().chain(&mut after[1..]));
            } else {
                self.incoming[dealer].pads.fill(bytes_mut(share));
                cheat::pad_words(share, "shamir: the pads of additive shares");
            }
        }
    }

    /// Adds an additive share of zero to `words`, from one stream for each pair of parties.
    pub fn add_zero(&mut self, code: &Code, words: &mut [u64]) {
        add_pads(words, self.incoming[..code.me].iter_mut().chain(&mut self.outgoing[code.me + 1..]));
    }
}

fn add_pads<'a>(words: &mut [u64], streams: impl Iterator<Item = &'a mut Streams>) {
    let mut pad = vec![0; words.len()];
    for stream in streams {
        stream.pads.fill(bytes_mut(&mut pad));
        cheat::pad_words(&mut pad, "shamir: the pads of additive shares");
        xor_into(words, &pad);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// If only a few peers padded a share, a coalition of those peers could read it.
    #[test]
    fn additive_shares_are_padded_with_a_stream_of_every_peer() {
        const PARTIES: usize = crate::MAX_PARTIES;
        let coins = &mut Prg::new([3; 32]);
        let pairs = [[(); PAIR_SEEDS]; PARTIES].map(|pair| pair.map(|()| coins.bytes()));
        for code in [0, PARTIES / 2, PARTIES - 1].map(|me| Code::new(me, PARTIES)) {
            let own_shares = |pairs: &[_]| {
                let (mut dealings, mut zero, mut dealt) = (Dealings::new(&code, pairs), [0], [0; PARTIES]);
                dealings.add_zero(&code, &mut zero);
                dealings.deal_additively(&code, &[0], dealt.chunks_mut(1));
                [zero[0], dealt[code.me]]
            };
            for peer in (0..PARTIES).filter(|&peer| peer != code.me) {
                let mut changed = pairs;
                changed[peer].fill_with(|| coins.bytes());
                assert!(
                    std::iter::zip(own_shares(&pairs), own_shares(&changed)).all(|(a, b)| a != b),
                    "{peer}"
                );
            }
        }
    }
}
