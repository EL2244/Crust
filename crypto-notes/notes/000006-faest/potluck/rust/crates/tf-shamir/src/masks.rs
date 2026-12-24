//! The supply of *masks*: random bits, each with a Shamir sharing and an independent additive one.
//!
//! A cheater can spoil either sharing but learns nothing from doing so. Additive shares never need
//! a message, so a party can use them in the same round in which the Shamir shares are dealt.

use crate::code::Code;
use crate::dealing::{Dealings, PAIR_SEEDS, STRIP};
use crate::seeds::{self, Set, contains};
use crate::{Planes, Randomness};
use std::collections::VecDeque;
use tf_check::Vector;
use tf_core::bits::{bytes_mut, xor_into};
use tf_core::{BitMatrix, Prg, ct};
use tf_net::{Net, Result};

/// The words that are drawn from each stream at a time in pseudorandom secret sharing.
const SEEDED_STRIP: usize = 520;

enum Source {
    /// Every set of `n - t` parties has a stream, and a mask is the sum of one bit from each.
    Seeded {
        streams: Vec<Prg>,
        /// From the bits of this party's streams to its planes.
        to_planes: BitMatrix,
    },
    /// Everybody deals `k` strips, read as one strip of elements of GF(2^k). From these `n` the
    /// matrix extracts `t + 1` that are uniform whichever `t` dealers are corrupt.
    Dealt {
        secrets: Box<Prg>,
        extraction: BitMatrix,
        /// This party's shares of its own dealings, until it has received the others'.
        pending: Vec<Vec<u64>>,
    },
}

/// Shares in the order in which they were made.
struct Queue {
    planes: usize,
    /// The words of each batch are strips of this length, plane after plane.
    strip: usize,
    batches: VecDeque<BitMatrix>,
    /// The words of each plane that have been taken from the first batch.
    taken: usize,
}

impl Queue {
    fn words(&self) -> usize {
        self.batches.iter().map(|batch| batch.words().len() / self.planes).sum::<usize>() - self.taken
    }

    fn take(&mut self, count: usize) -> Planes {
        let mut planes: Planes = (0..self.planes).map(|_| Vector::zeros(count)).collect();
        let mut done = 0;
        while done < Vector::WORDS * count {
            let (batch, offset) = (self.batches[0].words(), self.taken % self.strip);
            let length = (Vector::WORDS * count - done).min(self.strip - offset);
            for (plane, strip) in
                planes.iter_mut().zip(batch[(self.taken - offset) * self.planes..].chunks(self.strip))
            {
                Vector::words_mut(plane)[done..][..length].copy_from_slice(&strip[offset..][..length]);
            }
            (done, self.taken) = (done + length, self.taken + length);
            if self.taken * self.planes == batch.len() {
                self.batches.pop_front();
                self.taken = 0;
            }
        }
        planes
    }
}

/// One party's unused masks, and the means to make more.
pub struct Masks {
    pub dealings: Dealings,
    source: Source,
    additive: Queue,
    shamir: Queue,
}

impl Masks {
    /// Agrees on fresh seeds, in one round.
    pub fn setup(net: &mut Net, code: &Code, randomness: Randomness) -> Result<Self> {
        let is_mine =
            |&set: &Set| set.count_ones() as usize == code.parties - code.degree && contains(set, code.me);
        let majorities: Vec<_> = match randomness {
            Randomness::Seeded => (0..1 << code.parties).filter(is_mine).collect(),
            Randomness::Dealt => Vec::new(),
        };
        // The seeds of this party's pair with itself are its own secret.
        let pairs = (0..code.parties).flat_map(|peer| [1 << code.me | 1 << peer; PAIR_SEEDS]);
        let mut seeds = seeds::agree(net, &majorities.iter().copied().chain(pairs).collect::<Vec<_>>())?;
        let pairs = seeds[majorities.len()..].as_chunks().0;

        let dealings = Dealings::new(code, pairs);
        let (source, strip) = match randomness {
            Randomness::Seeded => {
                let streams = seeds[..majorities.len()].iter().map(|&seed| Prg::new(seed)).collect();
                let ones: Vec<_> =
                    majorities.iter().map(|&set| code.one(|party| contains(set, party))).collect();
                let to_planes = BitMatrix::from_fn(code.planes(), ones.len(), |plane, set| ones[set][plane]);
                (Source::Seeded { streams, to_planes }, SEEDED_STRIP)
            }
            Randomness::Dealt => {
                let secrets = Prg::new(pairs.iter().map(|&[.., last]| last).fold([0; 32], seeds::xor)).into();
                (Source::Dealt { secrets, extraction: code.extraction(), pending: Vec::new() }, STRIP)
            }
        };
        ct::wipe(&mut seeds);
        let [additive, shamir] =
            [1, code.planes()].map(|planes| Queue { planes, strip, batches: VecDeque::new(), taken: 0 });
        Ok(Self { dealings, source, additive, shamir })
    }

    /// The additive shares of the next `count` vectors of masks. This may send but never waits.
    /// [`finish`](Self::finish) must follow before anything else is received.
    /// If masks have to be made, `spare` more vectors are made with them.
    pub fn start(&mut self, net: &mut Net, code: &Code, count: usize, spare: usize) -> Result<Vec<Vector>> {
        let missing = (Vector::WORDS * count).saturating_sub(self.additive.words());
        if missing > 0 {
            let previous = net.meter().activity("masks");
            let mut made = 0;
            while made < missing + Vector::WORDS * spare {
                let batch = self.start_batch(net, code)?;
                made += batch.words().len();
                self.additive.batches.push_back(batch);
            }
            net.meter().activity(previous);
        }
        Ok(self.additive.take(count).remove(0))
    }

    /// The Shamir shares of the same masks.
    pub fn finish(&mut self, net: &mut Net, code: &Code, count: usize) -> Result<Planes> {
        if let Source::Dealt { extraction, pending, .. } = &mut self.source {
            for own in pending.drain(..) {
                let previous = net.meter().activity("masks");
                let mut dealt = Contributions::new(code, code.planes() * STRIP);
                for (dealer, share) in dealt.by_dealer(own.len()).enumerate() {
                    if dealer == code.me {
                        share.copy_from_slice(&own);
                    } else {
                        self.dealings.receive(net, code, dealer, share)?;
                    }
                }
                self.shamir.batches.push_back(dealt.extract(extraction));
                net.meter().activity(previous);
            }
        }
        Ok(self.shamir.take(count))
    }

    /// Returns the additive shares of a new batch.
    fn start_batch(&mut self, net: &mut Net, code: &Code) -> Result<BitMatrix> {
        match &mut self.source {
            Source::Seeded { streams, to_planes } => {
                let mut bits = BitMatrix::zero(streams.len(), 64 * SEEDED_STRIP);
                streams
                    .iter_mut()
                    .enumerate()
                    .for_each(|(row, stream)| stream.fill(bytes_mut(bits.row_mut(row))));
                let planes = bits.mix_rows(to_planes);
                // A bit is its own square, so it is the XOR of all planes of all parties.
                let mut additive = BitMatrix::zero(1, planes.lanes());
                (0..planes.rows()).for_each(|plane| xor_into(additive.words_mut(), planes.row(plane)));
                self.dealings.add_zero(code, additive.words_mut());
                self.shamir.batches.push_back(planes);
                Ok(additive)
            }
            Source::Dealt { secrets, extraction, pending } => {
                let secret = secrets.matrix(code.planes(), 64 * STRIP);
                pending.push(self.dealings.deal(net, code, secret.words())?);
                let mut dealt = Contributions::new(code, STRIP);
                self.dealings.deal_additively(code, secret.words(), dealt.by_dealer(secret.words().len()));
                Ok(dealt.extract(extraction))
            }
        }
    }
}

/// `k` rows from each of the first `t + 1` dealers, and from each of the others.
struct Contributions([BitMatrix; 2]);

impl Contributions {
    fn new(code: &Code, words_per_row: usize) -> Self {
        let first = code.degree + 1;
        Self(
            [first, code.parties - first]
                .map(|dealers| BitMatrix::zero(dealers * code.planes(), 64 * words_per_row)),
        )
    }

    fn by_dealer(&mut self, words: usize) -> impl Iterator<Item = &mut [u64]> {
        self.0.iter_mut().flat_map(move |rows| rows.words_mut().chunks_mut(words))
    }

    fn extract(self, extraction: &BitMatrix) -> BitMatrix {
        let [first, others] = self.0;
        first ^ &others.mix_rows(extraction)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    /// Extraction has no entropy to spare, but it would hide a shortage from anyone but a coalition.
    #[test]
    fn every_strip_that_a_party_deals_is_random() {
        for parties in [5, 21, 32] {
            let dealer = parties - 1;
            let shares = tf_net::memory::run(parties, |mut net| {
                let code = &Code::new(net.me(), parties);
                let mut masks = Masks::setup(&mut net, code, Randomness::Dealt).unwrap();
                masks.start(&mut net, code, 1, 0).unwrap();
                let Source::Dealt { mut pending, .. } = masks.source else { unreachable!() };
                if code.me != dealer {
                    masks.dealings.receive(&mut net, code, dealer, &mut pending[0]).unwrap();
                }
                // The channels stay open for the dealings that are still to come.
                (pending.remove(0), net)
            });
            let k = Code::new(0, parties).planes();
            let mut secret = BitMatrix::zero(k, 64 * STRIP);
            for (index, plane) in shares.iter().flat_map(|(share, _)| share.chunks(STRIP).enumerate()) {
                xor_into(secret.row_mut(index / k), plane);
            }
            assert_eq!(secret.words().iter().collect::<HashSet<_>>().len(), k * STRIP);
        }
    }
}
