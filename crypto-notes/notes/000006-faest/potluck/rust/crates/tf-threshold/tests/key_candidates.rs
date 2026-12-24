//! Key generation tries 64 candidates, as the proofs assume.

use faest::{EM_128F, Scheme, Variant};
use tf_core::BitMatrix;
use tf_mpc::{Abb, Input, Product, Shared, clear::Clear};
use tf_net::{Error, Net, Result, memory};
use tf_threshold::keygen::generate;

/// A box that returns forbidden keys on its first draws and an allowed key on the next.
struct Unlucky {
    inner: Clear,
    forbidden: usize,
    draws: usize,
}

impl Abb for Unlucky {
    fn net(&mut self) -> &mut Net {
        self.inner.net()
    }

    fn corruptions(&self) -> usize {
        self.inner.corruptions()
    }

    fn one(&self) -> &[bool] {
        self.inner.one()
    }

    fn random(&mut self, rows: usize, lanes: usize) -> Result<Shared> {
        self.draws += 1;
        if self.draws > self.forbidden + 1 {
            return self.inner.random(rows, lanes);
        }
        let low_bits = if self.draws > self.forbidden { 1 } else { 3 };
        Ok(Shared::from_planes(vec![BitMatrix::from_bytes(rows, lanes, &[low_bits; 16])]))
    }

    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.inner.input(inputs)
    }

    fn mul(&mut self, products: &[Product]) -> Result<Vec<Shared>> {
        self.inner.mul(products)
    }

    fn open(&mut self, values: &[&Shared]) -> Result<Vec<BitMatrix>> {
        self.inner.open(values)
    }

    fn open_to(&mut self, receiver: usize, value: &Shared) -> Result<Option<BitMatrix>> {
        self.inner.open_to(receiver, value)
    }
}

#[test]
fn the_last_candidate_is_number_64() {
    let scheme = Scheme { params: EM_128F, variant: Variant::Prime };
    for forbidden in [0, 63, 64, 1000] {
        memory::run(3, |net| {
            let mut abb = Unlucky { inner: Clear::new(net, [1; 32]), forbidden, draws: 0 };
            match generate(&mut abb, scheme, 2) {
                Ok(_) => assert!(forbidden < 64),
                Err(Error::Refused(_)) => assert!(forbidden >= 64 && abb.draws == 64),
                Err(other) => panic!("{other}"),
            }
        });
    }
}
