//! The backend suite must accept a correct box and find each planted flaw.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use tf_core::{BitMatrix, Prg};
use tf_mpc::clear::Clear;
use tf_mpc::testing::Backend;
use tf_mpc::{Abb, Error, Input, Product, Result, Shared};
use tf_net::{Net, cheat, ensure};

#[derive(Clone, Copy, PartialEq)]
enum Flaw {
    None,
    TrustsThePeer,
    OpensBeforeChecking,
    IgnoresErrorsOnZeros,
    TrustsOpeningsAfterZeros,
    ForgetsFailures,
    OpensToThePeerAfterFailures,
    TalksAfterFailures,
    AdoptsOperands,
    AcknowledgesOpenings,
}

/// Two parties that both know every value. They compare operands, products and opened values.
/// What is not opened to both travels under a common pad.
struct Toy {
    clear: Clear,
    pads: Prg,
    flaw: Flaw,
    consistent: bool,
    all_zero: bool,
    failed: bool,
    /// Which a cheater never does.
    failed_a_check: bool,
    unread: bool,
    panicked: Arc<AtomicBool>,
}

impl Drop for Toy {
    fn drop(&mut self) {
        self.panicked.fetch_or(std::thread::panicking(), Relaxed);
    }
}

impl Toy {
    fn command<T>(&mut self, command: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let peer = 1 - self.net().me();
        if self.failed_a_check && self.flaw == Flaw::TalksAfterFailures {
            self.net().send(peer, &[])?;
        }
        if std::mem::take(&mut self.unread) {
            self.net().recv(peer, 0)?;
        }
        if self.failed && self.flaw != Flaw::ForgetsFailures {
            return Err(Error::Refused("failed earlier"));
        }
        command(self).inspect_err(|error| {
            self.failed = true;
            self.failed_a_check = matches!(error, Error::Abort("products agree"));
        })
    }

    fn compare(&mut self, value: &mut BitMatrix) -> Result<()> {
        let own = value.to_bytes();
        self.all_zero &= own.iter().all(|&byte| byte == 0);
        let theirs = self.exchange(&own, true)?;
        match self.flaw {
            Flaw::TrustsThePeer => *value = BitMatrix::from_bytes(value.rows(), value.lanes(), &theirs),
            Flaw::IgnoresErrorsOnZeros => self.consistent &= own.iter().zip(theirs).all(|(a, b)| a & b == *a),
            _ => self.consistent &= own == theirs,
        }
        Ok(())
    }

    /// Both parties go on with party 0's copy. Only a change of that copy, and no hook, shows this.
    fn unite(&mut self, value: &mut BitMatrix) -> Result<()> {
        *value =
            BitMatrix::from_bytes(value.rows(), value.lanes(), &self.net().exchange(&value.to_bytes())?[0]);
        Ok(())
    }

    fn exchange(&mut self, own: &[u8], padded: bool) -> Result<Vec<u8>> {
        let (mut pad, peer) = (vec![0; own.len()], 1 - self.net().me());
        if padded {
            self.pads.fill(&mut pad);
        }
        let xor = |bytes: &[u8]| -> Vec<u8> { bytes.iter().zip(&pad).map(|(a, b)| a ^ b).collect() };
        let mut sent = xor(own);
        cheat::point("comparison", &mut sent);
        Ok(xor(&self.clear.net().exchange(&sent)?[peer]))
    }

    fn reveal(&mut self, values: &[&Shared], private: bool) -> Result<Vec<BitMatrix>> {
        self.command(|toy| {
            // A message of the opening that is no share of the opened values.
            toy.net().exchange(&[])?;
            ensure(toy.consistent || toy.flaw == Flaw::OpensBeforeChecking, "products agree")?;
            let opened = toy.clear.open(values)?;
            for own in opened.iter().map(BitMatrix::to_bytes) {
                let unchecked = toy.flaw == Flaw::TrustsThePeer
                    || (toy.flaw == Flaw::TrustsOpeningsAfterZeros && toy.all_zero);
                ensure(toy.exchange(&own, private)? == own || unchecked, "openings agree")?;
            }
            ensure(toy.consistent, "products agree")?;
            if toy.flaw == Flaw::AcknowledgesOpenings {
                let peer = 1 - toy.net().me();
                toy.net().send(peer, &[])?;
                toy.unread = true;
            }
            Ok(opened)
        })
    }
}

impl Abb for Toy {
    fn net(&mut self) -> &mut Net {
        self.clear.net()
    }

    fn corruptions(&self) -> usize {
        1
    }

    fn one(&self) -> &[bool] {
        self.clear.one()
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.command(|toy| toy.clear.random(rows, lanes))
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.command(|toy| {
            let pads: Vec<_> =
                inputs.iter().map(|input| toy.pads.matrix(input.shape.0, input.shape.1)).collect();
            let padded = inputs.iter().zip(&pads).map(|(input, pad)| Some(input.value?.clone() ^ pad));
            let padded: Vec<_> = padded.collect();
            let sent =
                inputs.iter().zip(&padded).map(|(input, value)| Input { value: value.as_ref(), ..*input });
            let mut values = toy.clear.input(&sent.collect::<Vec<_>>())?;
            values.iter_mut().zip(&pads).for_each(|(value, pad)| value.planes_mut()[0] ^= pad);
            Ok(values)
        })
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.command(|toy| {
            let mut operands: Vec<_> =
                products.iter().map(|product| [product.scalar.clone(), product.vector.clone()]).collect();
            for operand in operands.as_flattened_mut().iter_mut().map(|operand| &mut operand.planes_mut()[0])
            {
                if toy.flaw == Flaw::AdoptsOperands && products.len() > 1 {
                    toy.unite(operand)?;
                } else {
                    toy.compare(&mut operand.clone())?;
                }
            }
            let products = products.iter().zip(&operands);
            let products = products.map(|(product, [scalar, vector])| Product { scalar, vector, ..*product });
            let mut results = toy.clear.mul(&products.collect::<Vec<_>>())?;
            results.iter_mut().try_for_each(|result| toy.compare(&mut result.planes_mut()[0]))?;
            Ok(results)
        })
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.reveal(values, false)
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        if self.failed && self.flaw == Flaw::OpensToThePeerAfterFailures && receiver == 1 - self.net().me() {
            return Ok(None);
        }
        Ok(self.reveal(&[value], true)?.pop().filter(|_| receiver == self.net().me()))
    }
}

fn toy(flaw: Flaw) -> Backend {
    watched_toy(flaw, Arc::default())
}

fn watched_toy(flaw: Flaw, panicked: Arc<AtomicBool>) -> Backend {
    Backend::new(2, 1, move |net| {
        let (clear, pads, panicked) = (Clear::new(net, [7; 32]), Prg::new([8; 32]), panicked.clone());
        Ok(Toy {
            clear,
            pads,
            flaw,
            consistent: true,
            all_zero: true,
            failed: false,
            failed_a_check: false,
            unread: false,
            panicked,
        })
    })
}

#[test]
fn a_correct_box_passes() {
    let panicked = Arc::default();
    let backend = watched_toy(Flaw::None, Arc::clone(&panicked));
    backend.conformance();
    backend.wire_faults();
    backend.insider_faults();
    assert!(!panicked.load(Relaxed), "a cheater that panics tests nothing");
}

/// Zeroing the message that shows an opened value is noticed only if the value is not zero.
#[test]
fn aborting_may_depend_on_opened_values() {
    toy(Flaw::None).selective_failure();
}

#[test]
#[should_panic(expected = "share of register")]
fn values_held_in_the_clear_are_found() {
    toy(Flaw::None).privacy();
}

#[test]
#[should_panic(expected = "wrong value accepted")]
fn a_missing_check_is_found() {
    toy(Flaw::TrustsThePeer).insider_faults();
}

#[test]
#[should_panic(expected = "wrong value accepted")]
fn unchecked_equivocation_is_found() {
    Backend::new(3, 1, |net| Ok(Clear::new(net, [7; 32]))).selective_failure();
}

#[test]
#[should_panic(expected = "only after the opening share")]
fn a_late_check_is_found() {
    toy(Flaw::OpensBeforeChecking).wire_faults();
}

#[test]
#[should_panic(expected = "aborting depends on the secrets")]
fn selective_failure_is_found() {
    toy(Flaw::IgnoresErrorsOnZeros).selective_failure();
}

#[test]
#[should_panic(expected = "aborting depends on the secrets")]
fn selective_failure_in_an_opening_is_found() {
    toy(Flaw::TrustsOpeningsAfterZeros).selective_failure();
}

#[test]
#[should_panic(expected = "panicked under")]
fn carrying_on_after_a_failure_is_found() {
    toy(Flaw::ForgetsFailures).wire_faults();
}

#[test]
#[should_panic(expected = "panicked under")]
fn a_message_left_unread_is_found() {
    let connect = |mut net: Net| net.send(1 - net.me(), &[0; 24]).map(|()| Clear::new(net, [7; 32]));
    Backend::new(2, 1, connect).conformance();
}

#[test]
#[should_panic(expected = "panicked under")]
fn a_message_left_for_the_next_call_is_found() {
    toy(Flaw::AcknowledgesOpenings).conformance();
}

#[test]
#[should_panic(expected = "was sent after a failure")]
fn talking_after_a_failure_is_found() {
    toy(Flaw::TalksAfterFailures).wire_faults();
}

#[test]
#[should_panic(expected = "only after the opening share")]
fn unchecked_operands_are_found() {
    toy(Flaw::AdoptsOperands).insider_faults();
}

#[test]
#[should_panic(expected = "panicked under")]
fn a_private_opening_after_a_failure_is_found() {
    toy(Flaw::OpensToThePeerAfterFailures).wire_faults();
}
