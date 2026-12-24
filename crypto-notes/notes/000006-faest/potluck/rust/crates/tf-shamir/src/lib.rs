//! Honest-majority MPC for 3 to 63 parties, secure with abort against `t = (n - 1) / 2` of them.
//!
//! In this crate `t` counts corruptions, so a signing threshold can be at most `t + 1`.
//!
//! Each secret bit has a Shamir sharing of degree `t` over the smallest binary field with enough
//! points. A cheater can spoil sharings and products but learns nothing by it, and both are
//! verified before anything is opened. `docs/protocols/shamir.md` has the protocol and its analysis.

mod check;
mod code;
mod dealing;
mod field;
mod gates;
mod masks;
mod open;
mod party;
mod seeds;

use party::Party;
use tf_check::{Transcript, Vector};
use tf_core::BitMatrix;
use tf_mpc::{Abb, Error, Input, Product, Result, Security, Shared};
use tf_net::Net;

/// The largest committee.
pub const MAX_PARTIES: usize = 63;
/// The largest committee that may use [`Randomness::Seeded`].
pub const MAX_SEEDED_PARTIES: usize = 15;

/// One party's shares of a string of bits, plane by plane.
type Planes = Vec<Vec<Vector>>;

/// Where the random sharings that mask products come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Randomness {
    /// From a seed for each set of `n - t` parties: no messages, but work exponential in `n`.
    Seeded,
    /// From sharings that every party deals: about `log2(n)` bits sent per party and mask.
    Dealt,
}

/// Performance settings, which all parties must choose alike.
#[derive(Clone, Copy, Debug)]
pub struct Tuning {
    /// The source of masks.
    pub randomness: Randomness,
    /// A layer of products or an opening takes one round instead of two if that makes each party
    /// send at most about this much more.
    pub direct_bytes: usize,
    /// Everything is verified as soon as the record of it takes more than this much memory.
    pub record_bytes: usize,
}

impl Tuning {
    /// The defaults for a committee of this size.
    pub fn new(parties: usize) -> Self {
        let randomness = if parties <= 9 { Randomness::Seeded } else { Randomness::Dealt };
        Self { randomness, direct_bytes: 48 << 10, record_bytes: 112 << 20 }
    }
}

/// One party of the black box.
pub struct Shamir {
    party: Party,
    checked: bool,
    record_bytes: usize,
    /// The unverified gates, plane by plane.
    transcripts: Vec<Transcript>,
    stock: check::Stock,
    /// The vectors of random bits that have been asked for since the last input or gate.
    drawn_in_a_row: usize,
    failed: bool,
}

impl Shamir {
    /// Agrees on fresh seeds with the other parties, in one round.
    pub fn new(net: Net, security: Security) -> Result<Self> {
        let tuning = Tuning::new(net.parties());
        Self::with_tuning(net, security, tuning)
    }

    /// [`new`](Self::new) with other than the default settings.
    pub fn with_tuning(mut net: Net, security: Security, tuning: Tuning) -> Result<Self> {
        let most = if tuning.randomness == Randomness::Seeded { MAX_SEEDED_PARTIES } else { MAX_PARTIES };
        if !(3..=most).contains(&net.parties()) {
            return Err(Error::Refused(
                "the committee must have 3 to 63 parties, or at most 15 with seeded masks",
            ));
        }
        net.bind(format!("tf-shamir {security:?} {tuning:?}").as_bytes());
        let party = Party::new(net, tuning)?;
        Ok(Self {
            checked: security == Security::Malicious128,
            record_bytes: tuning.record_bytes,
            transcripts: party.one.iter().map(|_| Transcript::default()).collect(),
            stock: check::Stock::default(),
            drawn_in_a_row: 0,
            failed: false,
            party,
        })
    }

    /// Runs `step` unless an earlier one failed.
    fn guarded<T>(&mut self, step: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if std::mem::replace(&mut self.failed, true) {
            return Err(Error::Refused("the session has already failed"));
        }
        step(self).inspect(|_| self.failed = false)
    }

    /// Runs a step that adds to the record, and verifies early if that has grown too large.
    fn recorded<T>(&mut self, step: impl FnOnce(&mut Party, &mut [Transcript]) -> Result<T>) -> Result<T> {
        self.guarded(|this| {
            this.drawn_in_a_row = 0;
            let output = step(&mut this.party, &mut this.transcripts)?;
            let fresh: usize = this.party.fresh.iter().map(|planes| size_of_val(&planes[0][..])).sum();
            if !this.checked
                || (fresh + this.transcripts[0].bytes()) * this.transcripts.len() > this.record_bytes
            {
                this.verify()?;
            }
            Ok(output)
        })
    }

    /// Verifies and forgets everything so far.
    fn verify(&mut self) -> Result<()> {
        let transcripts: Vec<_> = self.transcripts.iter_mut().map(std::mem::take).collect();
        let previous = self.party.net.meter().activity("check");
        if !self.checked {
            self.party.fresh.clear();
        } else if transcripts[0].bytes() > 0 {
            check::verify(&mut self.party, &mut self.stock, transcripts)?;
        } else if !self.party.fresh.is_empty() {
            self.party.certify()?;
        }
        self.party.net.meter().activity(previous);
        Ok(())
    }
}

impl Abb for Shamir {
    fn net(&mut self) -> &mut Net {
        &mut self.party.net
    }

    fn corruptions(&self) -> usize {
        self.party.code.degree
    }

    fn one(&self) -> &[bool] {
        &self.party.one
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        let count = (rows * lanes.div_ceil(64)).div_ceil(Vector::WORDS);
        // Dealing takes a round, so a long series of calls deals more and more at a time.
        let drawn = self.drawn_in_a_row;
        let (planes, _) = self.recorded(|party, _| party.random(count, drawn))?;
        self.drawn_in_a_row = drawn + count;
        Ok(shared(&planes, 0, rows, lanes))
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        let shares = self.recorded(|party, _| party.input(inputs))?;
        Ok(shares
            .iter()
            .zip(inputs)
            .map(|(planes, input)| shared(planes, 0, input.shape.0, input.shape.1))
            .collect())
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.recorded(|party, transcripts| gates::products(party, transcripts, products))
    }

    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        self.recorded(|party, transcripts| gates::masked_product(party, transcripts, &product, mask))
    }

    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.recorded(|party, transcripts| gates::inverse(party, transcripts, bytes))
    }

    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.recorded(|party, transcripts| gates::chi(party, transcripts, rows))
    }

    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.recorded(|party, transcripts| gates::large_products(party, transcripts, x, y))
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.guarded(|this| {
            this.verify()?;
            let words = |plane: usize| {
                values.iter().map(|value| value.planes()[plane].words()).collect::<Vec<_>>().concat()
            };
            let planes: Vec<_> = (0..this.party.code.planes()).map(words).collect();
            let opened = this.party.open(&planes.iter().map(Vec::as_slice).collect::<Vec<_>>())?;
            let mut rest = opened.words();
            let next = |value: &&Shared| {
                let value = matrix(rest, value.rows(), value.lanes());
                rest = &rest[value.words().len()..];
                value
            };
            Ok(values.iter().map(next).collect())
        })
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.guarded(|this| {
            this.verify()?;
            let planes: Vec<_> = value.planes().iter().map(BitMatrix::words).collect();
            let opened = this.party.opener.privately(&mut this.party.net, receiver, &planes)?;
            Ok(opened.map(|opened| matrix(opened.words(), value.rows(), value.lanes())))
        })
    }
}

/// The matrix at the start of `words`.
fn matrix(words: &[u64], rows: usize, lanes: usize) -> BitMatrix {
    let mut matrix = BitMatrix::zero(rows, lanes);
    matrix.words_mut().copy_from_slice(&words[..rows * lanes.div_ceil(64)]);
    matrix.clear_padding();
    matrix
}

/// The shared matrix that starts at word `start` of `planes`.
fn shared(planes: &Planes, start: usize, rows: usize, lanes: usize) -> Shared {
    Shared::from_planes(
        planes.iter().map(|plane| matrix(&Vector::words(plane)[start..], rows, lanes)).collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_mpc::Field;

    /// The bytes of unverified sharings and gates, in one plane, after a draw and a product.
    fn record(security: Security, record_bytes: usize) -> [usize; 2] {
        tf_net::memory::run(3, |net| {
            let mut abb =
                Shamir::with_tuning(net, security, Tuning { record_bytes, ..Tuning::new(3) }).unwrap();
            let x = &abb.random(1, Vector::LANES).unwrap();
            abb.mul(&[Product { field: Field::Gf2, scalar: x, vector: x }]).unwrap();
            [
                abb.party.fresh.iter().map(|planes| size_of_val(&planes[0][..])).sum(),
                abb.transcripts[0].bytes(),
            ]
        })[0]
    }

    #[test]
    fn the_record_is_verified_as_soon_as_it_exceeds_the_limit() {
        let [fresh, gates] = record(Security::Malicious128, usize::MAX);
        assert!(fresh > 1 && gates > 1);
        // Three parties have two planes.
        assert_eq!(record(Security::Malicious128, 2 * (fresh + gates)), [fresh, gates]);
        assert_eq!(record(Security::Malicious128, 2 * (fresh + gates) - 1), [0, 0]);
        assert_eq!(record(Security::Malicious128, fresh + gates), [0, 0]);
        assert_eq!(record(Security::SemiHonest, usize::MAX), [0, 0]);
    }

    #[test]
    fn a_gate_ends_a_series_of_draws_and_a_failure_ends_the_session() {
        tf_net::memory::run(3, |net| {
            let plain = net.name();
            let mut abb = Shamir::new(net, Security::SemiHonest).unwrap();
            assert_ne!(abb.net().name(), plain);
            let x = &abb.random(1, Vector::LANES).unwrap();
            assert_eq!(abb.drawn_in_a_row, 1);
            abb.mul(&[Product { field: Field::Gf2, scalar: x, vector: x }]).unwrap();
            assert_eq!(abb.drawn_in_a_row, 0);
            assert!(abb.guarded(|_| Err::<(), _>(Error::Abort("a check"))).is_err());
            assert!(matches!(abb.random(1, 1), Err(Error::Refused(_))));
        });
    }
}
