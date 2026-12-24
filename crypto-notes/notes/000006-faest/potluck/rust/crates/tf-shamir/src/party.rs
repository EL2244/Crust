//! The steps that make new sharings, and the test that all of them are sharings of bits.

use crate::code::Code;
use crate::dealing::STRIP;
use crate::masks::Masks;
use crate::open::Opener;
use crate::{Planes, Tuning};
use std::ops::Range;
use std::sync::Arc;
use tf_check::{Vector, dot};
use tf_core::bits::{bytes, bytes_mut, xor_into};
use tf_core::{BitMatrix, Gf128, ct, shake::Shake128, tally};
use tf_mpc::Input;
use tf_net::{Error, Net, Result, cheat, ensure};

/// Sending a message takes about as long as sending this many more bytes in it.
const MESSAGE_COST: usize = 16 << 10;

/// [`Party::certify`] sums blocks of `2^BLOCK_COINS` elements at a time.
const BLOCK_COINS: usize = 8;

/// The most coins in one certification. The error bound assumes this.
const MAX_COINS: usize = 32;

/// The most vectors of masks that a certification draws for its coins and its own mask.
pub const COIN_VECTORS: usize = (1 + MAX_COINS).div_ceil(Vector::LANES / 128);

/// One party's channels, masks and record of what a cheater may have spoiled.
pub struct Party {
    pub net: Net,
    pub code: Code,
    pub opener: Opener,
    pub masks: Masks,
    /// This party's planes in the sharing of the constant 1.
    pub one: Vec<bool>,
    /// By king, the same for the sharing that is zero outside its court.
    court_ones: Vec<Vec<bool>>,
    direct_bytes: usize,
    /// The next king.
    turn: usize,
    /// The new sharings since the last [`certify`](Self::certify).
    pub fresh: Vec<Arc<Planes>>,
    /// A running hash of the values that every party should have been told alike.
    pub heard: Shake128,
}

impl Party {
    pub fn new(mut net: Net, tuning: Tuning) -> Result<Self> {
        let code = Code::new(net.me(), net.parties());
        Ok(Self {
            masks: Masks::setup(&mut net, &code, tuning.randomness)?,
            opener: Opener::new(&code),
            one: code.one(|_| true),
            court_ones: (0..code.parties).map(|king| code.one(|party| code.in_court(king, party))).collect(),
            direct_bytes: tuning.direct_bytes,
            turn: 0,
            fresh: Vec::new(),
            heard: Shake128::new(),
            net,
            code,
        })
    }

    /// Keeps an input, a mask or a reshared value for the next [`certify`](Self::certify).
    fn record(&mut self, planes: Planes) -> Arc<Planes> {
        let planes = Arc::new(planes);
        self.fresh.push(Arc::clone(&planes));
        planes
    }

    /// Shamir shares and additive shares of `count` vectors of random bits.
    /// For `spare`, see [`Masks::start`].
    pub fn random(&mut self, count: usize, spare: usize) -> Result<(Arc<Planes>, Vec<Vector>)> {
        let additive = self.masks.start(&mut self.net, &self.code, count, spare)?;
        let planes = self.masks.finish(&mut self.net, &self.code, count)?;
        Ok((self.record(planes), additive))
    }

    /// Each owner deals the words of its input.
    pub fn input(&mut self, inputs: &[Input]) -> Result<Vec<Arc<Planes>>> {
        let (me, k) = (self.code.me, self.code.planes());
        let mut shares = Vec::new();
        for &Input { owner, shape: (rows, lanes), value } in inputs {
            assert!(owner < self.code.parties);
            assert_eq!(
                value.map(|value| (value.rows(), value.lanes())),
                (owner == me).then_some((rows, lanes))
            );
            let words = (rows * lanes.div_ceil(64)).next_multiple_of(Vector::WORDS);
            shares.push(match value {
                Some(value) => {
                    let padded = [value.words(), &[0; Vector::WORDS]].concat();
                    self.masks.dealings.deal(&mut self.net, &self.code, &padded[..words])?
                }
                None => vec![0; k * words],
            });
        }
        let finish = |(input, mut share): (&Input, Vec<u64>)| {
            if input.owner != me {
                self.masks.dealings.receive(&mut self.net, &self.code, input.owner, &mut share)?;
            }
            let mut planes: Planes = (0..k).map(|_| Vector::zeros(share.len() / k / Vector::WORDS)).collect();
            for (index, strip) in share.chunks(k * STRIP).enumerate() {
                for (plane, words) in planes.iter_mut().zip(strip.chunks(strip.len() / k)) {
                    Vector::words_mut(plane)[index * STRIP..][..words.len()].copy_from_slice(words);
                }
            }
            Ok(self.record(planes))
        };
        inputs.iter().zip(shares).map(finish).collect()
    }

    /// Turns additive shares of `count` vectors, which `add_shares` XORs into its argument, into
    /// Shamir shares (Damgård and Nielsen). A court learns each masked bit and adds it to the mask.
    ///
    /// A narrow layer goes straight to one court. A wide one is cut into slices, each of which a
    /// king sums and passes on to its court. `clear_padding` writes zeros to the bits that hold no
    /// product. These are sent as zeros and ignored when received, so their masks stay as they are.
    pub fn reshare(
        &mut self,
        count: usize,
        add_shares: impl FnOnce(&mut [Vector]),
        clear_padding: impl Fn(&mut [u64]),
    ) -> Result<Arc<Planes>> {
        let Self { net, code, masks, .. } = self;
        let mut masked = masks.start(net, code, count, 0)?;
        cheat::pad_words(Vector::words_mut(&mut masked), "shamir: the mask of a reshare");
        add_shares(&mut masked);
        let masked = Vector::words_mut(&mut masked);
        clear_padding(masked);
        cheat::point_words("shamir: product share", masked);

        let direct = size_of_val(masked) * code.degree <= self.direct_bytes;
        // More kings share the work better, but need more messages.
        let kings = if direct {
            1
        } else {
            (size_of_val(masked) * code.parties / MESSAGE_COST).isqrt().clamp(1, code.parties)
        };
        let boundary = |slice: usize| slice * count / kings * Vector::WORDS;
        let slices: Vec<(usize, Range<usize>)> = (0..kings)
            .map(|slice| ((self.turn + slice) % code.parties, boundary(slice)..boundary(slice + 1)))
            .collect();
        self.turn = (self.turn + kings) % code.parties;
        let sums =
            |king: usize, party: usize| if direct { code.in_court(king, party) } else { party == king };

        for (king, slice) in &slices {
            for peer in net.peers().filter(|&peer| sums(*king, peer)) {
                net.send(peer, bytes(&masked[slice.clone()]))?;
            }
        }
        let mut planes = masks.finish(net, code, count)?;
        for plane in &mut planes {
            cheat::pad_words(Vector::words_mut(plane), "shamir: the mask of a reshare");
        }
        if let Some((king, slice)) = slices.iter().find(|(king, _)| sums(*king, code.me)) {
            add_peers(net, &mut masked[slice.clone()])?;
            clear_padding(masked);
            let sum = &mut masked[slice.clone()];
            cheat::point_words("shamir: masked product", sum);
            for peer in net.peers().filter(|&peer| !direct && code.in_court(*king, peer)) {
                net.send(peer, bytes(sum))?;
            }
        }
        for (king, slice) in slices.into_iter().filter(|&(king, _)| code.in_court(king, code.me)) {
            if !sums(king, code.me) {
                net.recv_into(king, bytes_mut(&mut masked[slice.clone()]))?;
                clear_padding(masked);
            }
            for (plane, _) in planes.iter_mut().zip(&self.court_ones[king]).filter(|(_, one)| **one) {
                xor_into(&mut Vector::words_mut(plane)[slice.clone()], &masked[slice.clone()]);
            }
        }
        Ok(self.record(planes))
    }

    /// Replaces additive shares, which must be masked, by their sum at every party. The hash takes
    /// whole blocks of 128 bits.
    pub fn publish(&mut self, shares: &mut BitMatrix) -> Result<()> {
        shares.clear_padding();
        self.net.peers().try_for_each(|peer| self.net.send(peer, bytes(shares.words())))?;
        add_peers(&mut self.net, shares.words_mut())?;
        shares.clear_padding();
        self.heard.absorb(bytes(shares.words())).absorb(&[0; 8][..8 * (shares.words().len() % 2)]);
        Ok(())
    }

    /// Compares everything published so far. This is also a barrier: once it returns, every honest
    /// party has received all earlier messages.
    pub fn compare(&mut self) -> Result<()> {
        let own = self.heard.finish().bytes::<32>();
        ensure(
            self.net.exchange(&own)?.iter().all(|theirs| ct::eq(theirs, &own)),
            "shamir: equal published values",
        )
    }

    /// Opens words to everybody, and returns them followed by some zeros.
    pub fn open(&mut self, planes: &[&[u64]]) -> Result<BitMatrix> {
        if self.opens_in_parts(size_of_val(planes[0])) {
            self.opener.in_parts(&mut self.net, planes)
        } else {
            self.opener.directly(&mut self.net, planes)
        }
    }

    /// Opening in parts adds a round and saves about `n - 5` times the length.
    pub fn opens_in_parts(&self, bytes: usize) -> bool {
        bytes * self.code.parties.saturating_sub(5) > self.direct_bytes
    }

    /// Opens elements to everybody. Each share combines consecutive elements, bit by bit.
    pub fn open_elements(&mut self, planes: &[&[Gf128]], in_parts: bool) -> Result<Vec<Gf128>> {
        let runs = self.code.planes() * if in_parts { self.code.degree + 1 } else { 1 };
        let length = planes[0].len().div_ceil(runs);
        let place = |at: usize| at % runs * length + at / runs;
        let spread = |plane: &&[Gf128]| {
            let mut spread = vec![Gf128::ZERO; runs * length];
            plane.iter().enumerate().for_each(|(at, &element)| spread[place(at)] = element);
            BitMatrix::from_elements(&spread)
        };
        let spread: Vec<_> = planes.iter().map(spread).collect();
        let words: Vec<_> = spread.iter().map(BitMatrix::words).collect();
        let opened = if in_parts {
            self.opener.in_parts(&mut self.net, &words)?
        } else {
            self.opener.directly(&mut self.net, &words)?
        };
        let opened = opened.reshape(runs * length, 128).to_elements();
        Ok((0..planes[0].len()).map(|at| opened[place(at)]).collect())
    }

    /// Runs [`compare`](Self::compare) and aborts unless the honest parties hold proper sharings of
    /// bits in everything recorded. It reveals nothing even if they do not, so it comes first.
    ///
    /// Any 128 such sharings are an element of GF(2^128) per plane, and stay proper under linear
    /// combinations over that field. One random combination is masked and opened.
    pub fn certify(&mut self) -> Result<()> {
        let fresh = std::mem::take(&mut self.fresh);
        let blocks = |plane: usize| {
            fresh.iter().flat_map(move |planes| Vector::elements(&planes[plane]).chunks(1 << BLOCK_COINS))
        };

        // The mask and the coins are shared before the barrier, or a cheater could adapt them.
        let count = coins(blocks(0).count())?;
        tally::note("certify coins", count as u64);
        let (random, _) = self.random((1 + count).div_ceil(Vector::LANES / 128), 0)?;
        self.fresh.clear();
        self.compare()?;
        let coins: Vec<_> = random.iter().map(|plane| &Vector::elements(plane)[1..][..count]).collect();
        let coins = self.open_elements(&coins, false)?;

        // The weight 1 is the mask's alone, so that an error in it cannot cancel another.
        let (within, across) = (monomials(&coins[..BLOCK_COINS]), monomials(&coins[BLOCK_COINS..]));
        let combine = |plane: usize| {
            let terms = blocks(plane)
                .zip(&across[1..])
                .map(|(block, &weight)| weight * dot(block, &within[..block.len()]));
            let mut mask = [Vector::elements(&random[plane])[0]];
            cheat::pad_elements(&mut mask, "shamir: the mask of a certificate");
            terms.fold(mask[0], |sum, term| sum ^ term)
        };
        let sums = BitMatrix::from_elements(&(0..self.code.planes()).map(combine).collect::<Vec<_>>());
        self.opener.test_bits(&mut self.net, &sums.words().chunks(2).collect::<Vec<_>>())
    }
}

/// The number of coins that certify this many blocks. It is public, so all honest parties refuse alike.
fn coins(blocks: usize) -> Result<usize> {
    let count = BLOCK_COINS + (1 + blocks).next_power_of_two().ilog2() as usize;
    if count > MAX_COINS {
        return Err(Error::Refused("too many new sharings for one certification"));
    }
    Ok(count)
}

fn add_peers(net: &mut Net, words: &mut [u64]) -> Result<()> {
    let mut theirs = vec![0; words.len()];
    for peer in net.peers() {
        net.recv_into(peer, bytes_mut(&mut theirs))?;
        xor_into(words, &theirs);
    }
    Ok(())
}

/// The products of all subsets of `coins`, starting with the empty one.
fn monomials(coins: &[Gf128]) -> Vec<Gf128> {
    coins
        .iter()
        .fold(vec![Gf128::ONE], |products, &coin| products.iter().flat_map(|&p| [p, p * coin]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Randomness;
    use tf_net::adversary::{Attack, simulate};

    /// Whether everybody certifies when bit `k * i + p` of `shares` is plane `p` of party `i` in
    /// the given lanes of two recorded sharings.
    fn certifies(parties: usize, shares: usize, lanes: &[usize]) -> bool {
        const LENGTH: usize = 1 << 17;
        let results = tf_net::memory::run(parties, |net| {
            let mut party = Party::new(net, Tuning::new(parties))?;
            let (me, k) = (party.code.me, party.code.planes());
            let mut sharings = vec![vec![Vector::zeros(LENGTH / Vector::LANES); k]; 2];
            for lane in lanes {
                for (index, plane) in sharings[lane / LENGTH].iter_mut().enumerate() {
                    Vector::words_mut(plane)[lane % LENGTH / 64] ^=
                        (shares as u64 >> (k * me + index) & 1) << (lane % 64);
                }
            }
            sharings.into_iter().for_each(|planes| drop(party.record(planes)));
            party.certify()
        });
        assert!(results.iter().all(|result| result.is_ok() == results[0].is_ok()));
        results[0].is_ok()
    }

    /// Of the 64 triples over GF(4), 16 lie on a line and 8 of those lines pass through a bit.
    #[test]
    fn only_sharings_of_bits_are_certified() {
        assert_eq!((0..64).filter(|&shares| certifies(3, shares, &[0])).count(), 8);
    }

    #[test]
    fn a_certification_with_33_coins_is_refused_before_any_message() {
        assert!(matches!(coins((1 << 24) - 1), Ok(32)));
        let run = simulate(3, &Attack::default(), |net, probe| {
            let tuning = Tuning { randomness: Randomness::Dealt, ..Tuning::new(3) };
            let mut party = Party::new(net, tuning).unwrap();
            // Each sharing starts a new block.
            party.fresh = vec![Arc::new(vec![Vector::zeros(1); party.code.planes()]); 1 << 24];
            probe.step(1);
            party.certify()
        });
        assert!(run.honest.iter().all(|(_, result)| matches!(result, Err(Error::Refused(_)))));
        assert!(run.log.messages.iter().all(|sent| sent.step == 0));
    }

    #[test]
    fn the_hash_takes_whole_blocks() {
        tf_net::memory::run(3, |net| {
            let mut party = Party::new(net, Tuning::new(3)).unwrap();
            [64, 128, 192]
                .into_iter()
                .for_each(|lanes| party.publish(&mut BitMatrix::zero(1, lanes)).unwrap());
            assert_eq!(party.heard.finish().bytes::<32>(), Shake128::new().absorb(&[0; 64]).finish().bytes());
        });
    }

    /// Seven parties have three planes. An opening in parts has four parts.
    #[test]
    fn a_share_combines_consecutive_elements() {
        for (in_parts, together) in [(false, 3), (true, 12)] {
            let run = simulate(7, &Attack::default(), |net, probe| {
                probe.record();
                let mut party = Party::new(net, Tuning::new(7)).unwrap();
                let values: Vec<_> = (0..=together).map(|at| Gf128::new(u128::from(at < together))).collect();
                let plane =
                    |&one| values.iter().map(|&value| if one { value } else { Gf128::ZERO }).collect();
                let planes: Vec<Vec<_>> = party.one.iter().map(plane).collect();
                let planes: Vec<_> = planes.iter().map(Vec::as_slice).collect();
                assert_eq!(party.open_elements(&planes, in_parts).unwrap(), values);
            });
            let ones = [1u128, 0].map(u128::to_le_bytes).concat().repeat(3);
            assert_eq!(run.log.wire[&(0, 1)].last().unwrap(), &ones);
        }
    }

    #[test]
    fn equal_errors_in_two_places_do_not_cancel() {
        assert!((0..18).all(|distance| !certifies(5, 1 << (distance % 15), &[0, 1 << distance])));
        assert!(!certifies(5, 1, &[(1 << 18) - 1]));
    }
}
