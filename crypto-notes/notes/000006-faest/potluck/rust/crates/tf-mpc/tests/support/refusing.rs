//! A box that fails at the first input and keeps what it was given. Tests include this file by its path.

use std::sync::Mutex;
use tf_core::BitMatrix;
use tf_mpc::{Abb, Error, Input, Product, Result, Shared};
use tf_net::Net;

pub struct Refusing<'a>(pub Net, pub &'a Mutex<Vec<Vec<u8>>>);

impl Abb for Refusing<'_> {
    fn net(&mut self) -> &mut Net {
        &mut self.0
    }
    fn corruptions(&self) -> usize {
        self.0.parties()
    }
    fn input(&mut self, inputs: &[Input]) -> Result<Vec<Shared>> {
        self.1.lock().unwrap().extend(inputs.iter().flat_map(|input| input.value).map(BitMatrix::to_bytes));
        Err(Error::Abort("refused"))
    }
    fn one(&self) -> &[bool] {
        unreachable!()
    }
    fn random(&mut self, _: usize, _: usize) -> Result<Shared> {
        unreachable!()
    }
    fn mul(&mut self, _: &[Product]) -> Result<Vec<Shared>> {
        unreachable!()
    }
    fn open(&mut self, _: &[&Shared]) -> Result<Vec<BitMatrix>> {
        unreachable!()
    }
    fn open_to(&mut self, _: usize, _: &Shared) -> Result<Option<BitMatrix>> {
        unreachable!()
    }
}
