//! The messages of the product check, whose arithmetic is in [`tf_check`].

use crate::party::{COIN_VECTORS, Party};
use tf_check::{Committee, Shares, Transcript, Vector};
use tf_core::{BitMatrix, Gf128};
use tf_net::{Result, cheat};

/// The number of masks in GF(2^128) that is certified at a time. It is enough for most checks.
const STOCK: usize = 4096;

/// Certified masks in GF(2^128): the planes of the Shamir shares, then the additive shares.
#[derive(Default)]
pub struct Stock(Shares);

/// Verifies that all sharings so far are proper and that every gate in `transcripts` is right.
pub fn verify(party: &mut Party, stock: &mut Stock, transcripts: Vec<Transcript>) -> Result<()> {
    tf_check::admit(&transcripts[0])?;
    let mut checker = Checker { party, stock };
    checker.restock(STOCK)?;
    tf_check::verify(&mut checker, transcripts)
}

struct Checker<'a> {
    party: &'a mut Party,
    stock: &'a mut Stock,
}

impl Checker<'_> {
    /// Tops the stock up to `count` masks, and certifies them along with everything else.
    fn restock(&mut self, count: usize) -> Result<()> {
        let Stock(stock) = self.stock;
        stock.resize(self.party.code.planes() + 1, Vec::new());
        let missing = count.saturating_sub(stock[0].len());
        // If masks have to be dealt, those for the certification's own coins are dealt in the same round.
        let (planes, additive) = self.party.random(missing.div_ceil(Vector::LANES / 128), COIN_VECTORS)?;
        for (stock, new) in stock.iter_mut().zip(planes.iter().chain([&additive])) {
            stock.extend_from_slice(Vector::elements(new));
        }
        self.party.certify()
    }

    fn masks(&mut self, count: usize) -> Result<(Shares, Vec<Gf128>)> {
        if self.stock.0[0].len() < count {
            self.restock(count + STOCK)?;
        }
        let mut planes: Shares =
            self.stock.0.iter_mut().map(|stock| stock.split_off(stock.len() - count)).collect();
        let additive = planes.pop().expect("the additive shares come last");
        Ok((planes, additive))
    }

    fn reveal(&mut self, shares: &Shares) -> Result<Vec<Gf128>> {
        let in_parts = self.party.opens_in_parts(size_of_val(&shares[0][..]));
        self.party.open_elements(&shares.iter().map(Vec::as_slice).collect::<Vec<_>>(), in_parts)
    }
}

impl Committee for Checker<'_> {
    fn random(&mut self, count: usize) -> Result<Shares> {
        Ok(self.masks(count)?.0)
    }

    fn toss(&mut self, count: usize) -> Result<Vec<Gf128>> {
        let shares = self.random(count)?;
        self.reveal(&shares)
    }

    /// Everybody hears the masked values, so the errors are fixed by the time that any honest party
    /// sends its share of the next coin, provided that all heard the same.
    fn reshare(&mut self, additive: Vec<Gf128>) -> Result<Shares> {
        let (mut shares, mut mask) = self.masks(additive.len())?;
        for part in shares.iter_mut().chain([&mut mask]) {
            cheat::pad_elements(part, "shamir: the mask of a check share");
        }
        let mut masked = BitMatrix::from_elements(&additive) ^ &BitMatrix::from_elements(&mask);
        cheat::point_words("shamir: check share", masked.words_mut());
        self.party.publish(&mut masked)?;
        for (plane, _) in shares.iter_mut().zip(&self.party.one).filter(|(_, one)| **one) {
            plane.iter_mut().zip(masked.to_elements()).for_each(|(share, masked)| *share ^= masked);
        }
        Ok(shares)
    }

    fn open(&mut self, shares: Shares) -> Result<Vec<Gf128>> {
        self.party.compare()?;
        self.reveal(&shares)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Randomness, Tuning};
    use std::collections::HashSet;
    use tf_net::adversary::{Attack, Damage, Fault, simulate};

    /// Only a very large check gets this far.
    #[test]
    fn a_stock_that_runs_out_is_refilled_with_new_certified_masks() {
        let run = |attack| {
            simulate(5, &attack, |net, probe| -> Result<()> {
                let tuning = Tuning { randomness: Randomness::Dealt, ..Tuning::new(5) };
                let (party, stock) = (&mut Party::new(net, tuning)?, &mut Stock::default());
                let (mut checker, mut seen) = (Checker { party, stock }, HashSet::new());
                checker.restock(STOCK)?;
                probe.step(1);
                for count in [STOCK - 1, 2, STOCK] {
                    let (planes, additive) = checker.masks(count)?;
                    let pads =
                        (0..count).map(|i| planes.iter().fold(additive[i], |pad, plane| pad ^ plane[i]));
                    assert!(pads.chain(planes.concat()).all(|element| seen.insert(element.to_u128())));
                }
                Ok(())
            })
        };
        let honest = run(Attack::default());
        assert!(honest.honest.iter().all(|(_, result)| result.is_ok()));
        let dealing = honest.log.messages.iter().find(|sent| (sent.from, sent.step) == (0, 1)).unwrap();
        let spoiled =
            run(Attack { corrupt: vec![0], fault: Fault::Wire(vec![dealing.slot], Damage::Flip(0)) });
        assert!(spoiled.honest.iter().all(|(_, result)| result.is_err()));
    }

    /// With five parties, a batch holds masks for 612 elements. A check with the most coins needs 36 more.
    #[test]
    fn a_refill_and_its_certification_deal_in_one_round() {
        for (count, batches) in [(576, 1), (580, 2), (612, 2)] {
            let run = simulate(5, &Attack::default(), |net, _| {
                let tuning = Tuning { randomness: Randomness::Dealt, ..Tuning::new(5) };
                let (party, stock) = (&mut Party::new(net, tuning).unwrap(), &mut Stock::default());
                Checker { party, stock }.restock(count).unwrap();
                party.net.meter().take().iter().map(|cost| cost.rounds).sum::<u32>()
            });
            assert!(run.honest.iter().all(|&(_, rounds)| rounds == 5));
            let dealings = run.log.messages.iter().filter(|sent| (sent.from, sent.slot.0) == (0, 1));
            assert_eq!(dealings.filter(|sent| sent.length == 9 * 136 * 8).count(), batches);
        }
    }

    #[test]
    fn a_check_of_six_folds_is_refused_before_any_message() {
        let run = simulate(5, &Attack::default(), |net, probe| {
            let tuning = Tuning { randomness: Randomness::Dealt, ..Tuning::new(5) };
            let (party, stock) = (&mut Party::new(net, tuning).unwrap(), &mut Stock::default());
            let hollow = |_| Transcript::hollow(&tf_check::gates::product::GATE, (1 << 20) + 1);
            let transcripts = party.one.iter().map(hollow).collect();
            probe.step(1);
            verify(party, stock, transcripts)
        });
        assert!(run.honest.iter().all(|(_, result)| matches!(result, Err(tf_net::Error::Refused(_)))));
        assert!(run.log.messages.iter().all(|sent| sent.step == 0));
    }

    #[test]
    fn a_check_uses_each_mask_once_and_publishes_under_its_padded_share() {
        let run = simulate(5, &Attack::default(), |net, _| {
            let (party, stock) = (&mut Party::new(net, Tuning::new(5)).unwrap(), &mut Stock::default());
            Checker { party, stock }.restock(STOCK).unwrap();
            let before = stock.0.clone();
            let mut transcripts: Vec<_> = party.one.iter().map(|_| Transcript::default()).collect();
            transcripts.iter_mut().for_each(|plane| plane.large_products.push([Gf128::ZERO; 3]));
            verify(party, stock, transcripts).unwrap();
            assert!(before.iter().zip(&stock.0).all(|(before, left)| before.starts_with(left)));

            let before = stock.0.clone();
            let used = Checker { party, stock }.random(STOCK / 4).unwrap();
            assert!(used[0].iter().all(|mask| !stock.0[0].contains(mask)));
            assert!(before.iter().zip(&used).all(|(before, used)| before.ends_with(used)));

            let padded = *stock.0.concat().last().unwrap();
            Checker { party, stock }.reshare(vec![Gf128::ZERO]).unwrap();
            padded
        });
        for (party, padded) in run.honest {
            let published = run.log.messages.iter().rfind(|sent| sent.from == party).unwrap();
            assert_eq!(published.prefix, padded.to_bytes());
        }
    }
}
