//! Three-party MPC on replicated shares, secure with abort against one corruption.
//!
//! A secret is `x_0 + x_1 + x_2`, and party `i` holds `x_i` and `x_(i+1)`. A product costs each
//! party one bit of traffic per output bit. Before anything is opened, the parties check
//! together that all their messages were right. See `docs/protocols/three-party.md`.
//!
//! Inputs and products travel from a party to its predecessor. Soundness relies on this: the statement
//! is fixed once the predecessor has those messages and the successor has its seeds. Masked products
//! also go to the successor, who aborts at the start of the check if its copy differs.
//!
//! The honest parties must run the same version of this crate and of the circuit.

mod check;
mod gates;
mod ring;

use ring::{Buffers, Ring, element_bytes, element_bytes_mut};
use tf_check::Transcript;
use tf_core::{BitMatrix, Gf128, bits};
use tf_mpc::{Abb, Error, Input, Product, Result, Security, Shared};
use tf_net::{Net, cheat};

/// The plane `x_i`, which the previous party also holds.
const PREV: usize = 0;
/// The plane `x_(i+1)`, which the next party also holds.
const NEXT: usize = 1;

/// A check runs early whenever a layer leaves more than this many bytes of unverified gates in
/// memory. That is about 67 million inversions.
pub const DEFAULT_TRANSCRIPT_LIMIT: usize = 256 << 20;

/// One party's end of the three-party black box.
pub struct Rep3 {
    ring: Ring,
    buffers: [Buffers; 2],
    checked: bool,
    one: [bool; 2],
    /// Whether the previous party has been heard from since the setup, and so has its seeds.
    seeds_fixed: bool,
    /// Whether both peers have been heard from since the last input.
    inputs_fixed: bool,
    unverified: Transcript,
    transcript_limit: usize,
    failed: bool,
}

impl Rep3 {
    /// Sets up fresh pairwise randomness, which takes one round.
    pub fn new(mut net: Net, security: Security) -> Result<Self> {
        net.bind(format!("tf-rep3 {security:?} {DEFAULT_TRANSCRIPT_LIMIT}").as_bytes());
        // A constant is shared as x_0.
        let one = [net.me() == 0, net.me() == 2];
        Ok(Self {
            ring: Ring::new(net)?,
            buffers: Default::default(),
            checked: security == Security::Malicious128,
            one,
            seeds_fixed: false,
            inputs_fixed: false,
            unverified: Transcript::default(),
            transcript_limit: DEFAULT_TRANSCRIPT_LIMIT,
            failed: false,
        })
    }

    /// Replaces [`DEFAULT_TRANSCRIPT_LIMIT`]. Honest parties with different limits can reveal secrets.
    #[cfg(feature = "testing")]
    pub fn set_transcript_limit(&mut self, bytes: usize) {
        self.ring.net.bind(format!("tf-rep3 limit {bytes}").as_bytes());
        self.transcript_limit = bytes;
    }

    /// Ends the session and returns its channels.
    pub fn into_net(self) -> Net {
        self.ring.net
    }

    /// Runs one command, unless an earlier one has failed.
    fn command<T>(&mut self, run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if std::mem::replace(&mut self.failed, true) {
            return Err(Error::Refused("the session has already failed"));
        }
        let output = run(self)?;
        self.failed = false;
        Ok(output)
    }

    /// Runs a command that evaluates and records gates.
    fn layer<T>(&mut self, evaluate: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.command(|this| {
            // A cheater must not see any coins while it can still choose its part of a seed. So each
            // party tells the next that its setup is over, in the same round as the first gates.
            let announce = this.checked && !std::mem::replace(&mut this.seeds_fixed, true);
            if announce {
                this.ring.send_elements(this.ring.next(), &[])?;
            }
            let output = evaluate(this)?;
            if announce {
                this.ring.recv_elements(this.ring.prev(), 0)?;
            }
            if !this.checked || this.unverified.bytes() > this.transcript_limit {
                this.verify()?;
            }
            Ok(output)
        })
    }

    /// Returns once all gates are verified and all inputs are fixed. A corrupt party's inputs are
    /// fixed once both peers have been heard from, since one of them has then received those inputs.
    fn verify(&mut self) -> Result<()> {
        let transcript = std::mem::take(&mut self.unverified);
        if !self.checked || (self.inputs_fixed && transcript.bytes() == 0) {
            return Ok(());
        }
        let activity = self.ring.net.meter().activity("check");
        if transcript.bytes() == 0 {
            self.ring.net.exchange(&[])?;
        } else {
            tf_check::verify(&mut self.ring, vec![transcript])?;
        }
        self.ring.net.meter().activity(activity);
        (self.seeds_fixed, self.inputs_fixed) = (true, true);
        Ok(())
    }

    /// Verifies, then reveals `values`. A party that does not receive them gets an empty list.
    fn reveal(&mut self, values: &[&Shared], receives: impl Fn(usize) -> bool) -> Result<Vec<BitMatrix>> {
        self.verify()?;
        let pack = |plane: usize| {
            let words = values.iter().map(|value| value.planes()[plane].words()).collect::<Vec<_>>().concat();
            let mut elements = vec![Gf128::ZERO; words.len().div_ceil(2)];
            element_bytes_mut(&mut elements)[..8 * words.len()].copy_from_slice(bits::bytes(&words));
            elements
        };
        let Some(opened) = self.ring.reveal([PREV, NEXT].map(pack), self.checked, receives)? else {
            return Ok(Vec::new());
        };
        let mut rest = element_bytes(&opened);
        let unpack = |value: &&Shared| {
            let mut matrix = BitMatrix::zero(value.rows(), value.lanes());
            let bytes = bits::bytes_mut(matrix.words_mut());
            bytes.copy_from_slice(rest.split_off(..bytes.len()).expect("packed above"));
            matrix.clear_padding();
            matrix
        };
        Ok(values.iter().map(unpack).collect())
    }

    /// Owner `i` draws `x_(i+1)` with the next party, sets `x_(i+2) = 0` and sends `x_i` to the
    /// previous party. Whatever it sends, the other two hold a valid sharing.
    fn share_inputs(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.inputs_fixed = false;
        let ring = &mut self.ring;
        let (me, prev, next) = (ring.net.me(), ring.prev(), ring.next());
        let mut shares = Vec::new();
        for &Input { owner, shape: (rows, lanes), value } in inputs {
            assert!(owner < 3 && value.is_some() == (owner == me));
            let mut share = Shared::zero(2, rows, lanes);
            if let Some(value) = value {
                let mask = ring.pad_matrix(NEXT, rows, lanes, "rep3: the pad of an input");
                let mut masked = value.clone() ^ &mask;
                cheat::point_words("input share", masked.words_mut());
                masked.clear_padding();
                ring.send_matrix(&masked)?;
                share = Shared::from_planes(vec![masked, mask]);
            } else if owner == prev {
                share.planes_mut()[PREV] = ring.pad_matrix(PREV, rows, lanes, "rep3: the pad of an input");
            }
            shares.push(share);
        }
        for (share, _) in shares.iter_mut().zip(inputs).filter(|(_, input)| input.owner == next) {
            share.planes_mut()[NEXT] = ring.recv_matrix(next, share.rows(), share.lanes())?;
        }
        Ok(shares)
    }
}

impl Abb for Rep3 {
    fn net(&mut self) -> &mut Net {
        &mut self.ring.net
    }

    fn corruptions(&self) -> usize {
        1
    }

    fn one(&self) -> &[bool] {
        &self.one
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.command(|Self { ring, .. }| {
            let share = |side| ring.pad_matrix(side, rows, lanes, "rep3: a share of random bits");
            Ok(Shared::from_planes([PREV, NEXT].map(share).into()))
        })
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.command(|this| this.share_inputs(inputs))
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.layer(|this| gates::product::evaluate(&mut this.ring, &mut this.unverified, products))
    }

    fn mul_masked(&mut self, product: Product, mask: &Shared) -> Result<BitMatrix> {
        // This layer waits for the previous party anyway.
        self.seeds_fixed = true;
        self.layer(|this| {
            gates::product::evaluate_masked(
                &mut this.ring,
                &mut this.unverified,
                this.checked,
                &product,
                mask,
            )
        })
    }

    fn gf256_inverse(&mut self, bytes: &Shared) -> Result<Shared> {
        self.layer(|this| {
            gates::inverse::evaluate(&mut this.ring, &mut this.buffers, &mut this.unverified, bytes)
        })
    }

    fn chi(&mut self, rows: &Shared) -> Result<Shared> {
        self.layer(|this| {
            gates::chi::evaluate(&mut this.ring, &mut this.buffers[0], &mut this.unverified, rows)
        })
    }

    fn gf128_mul(&mut self, x: &Shared, y: &Shared) -> Result<Shared> {
        self.layer(|this| gates::product::evaluate_large(&mut this.ring, &mut this.unverified, x, y))
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.command(|this| this.reveal(values, |_| true))
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.command(|this| Ok(this.reveal(&[value], |party| party == receiver)?.pop()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_net::adversary::{Attack, simulate};

    #[test]
    fn a_check_of_six_folds_is_refused_before_any_message() {
        let run = simulate(3, &Attack::default(), |net, probe| {
            let mut abb = Rep3::new(net, Security::Malicious128).unwrap();
            let secret = abb.random(1, 128).unwrap();
            abb.unverified = Transcript::hollow(&tf_check::gates::product::GATE, (1 << 20) + 1);
            probe.step(1);
            [abb.open(&[&secret]), abb.open(&[&secret])]
        });
        let mut calls = run.honest.iter().flat_map(|(_, calls)| calls);
        assert!(calls.all(|call| matches!(call, Err(Error::Refused(_)))));
        assert!(run.log.messages.iter().all(|sent| sent.step == 0));
    }

    /// The unverified bytes after one product, and the rounds of checks up to then and in an opening.
    fn costs(security: Security, limit: usize) -> [usize; 3] {
        tf_net::memory::run(3, |net| {
            let mut abb = Rep3::new(net, security).unwrap();
            assert_eq!(abb.corruptions(), 1);
            abb.set_transcript_limit(limit);
            let checks = |abb: &mut Rep3| {
                let costs = abb.net().meter().take();
                costs.iter().filter(|cost| cost.activity == "check").map(|cost| cost.rounds as usize).sum()
            };
            let x = &abb.random(1, 512).unwrap();
            abb.mul(&[Product { field: tf_mpc::Field::Gf2, scalar: x, vector: x }]).unwrap();
            let [left, early] = [abb.unverified.bytes(), checks(&mut abb)];
            abb.open(&[x]).unwrap();
            [left, early, checks(&mut abb)]
        })[0]
    }

    #[test]
    fn gates_are_checked_once_and_as_soon_as_they_exceed_the_limit() {
        let [bytes, _, rounds] = costs(Security::Malicious128, usize::MAX);
        assert!(bytes > 0 && rounds > 0);
        assert_eq!(costs(Security::Malicious128, bytes), [bytes, 0, rounds]);
        assert_eq!(costs(Security::Malicious128, bytes - 1), [0, rounds, 0]);
        assert_eq!(costs(Security::SemiHonest, usize::MAX), [0, 0, 0]);
    }
}
