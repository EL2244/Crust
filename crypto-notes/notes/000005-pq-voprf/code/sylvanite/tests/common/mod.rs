#![allow(dead_code)]
use sylvanite_core::params::HW;
use core::convert::Infallible;
use sylvanite_core::xof::{Stream, Xof};
use sylvanite::rand_core::TryRng;

/// A deterministic generator for tests.
pub struct Rng(Stream);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(Stream::new(0, &[seed; HW], 0))
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.0.word() % n as u64) as usize
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.0.word() as u8).collect()
    }
}

impl TryRng for Rng {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.0.word() as u32)
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(self.0.word())
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Infallible> {
        out.iter_mut().for_each(|b| *b = self.0.word() as u8);
        Ok(())
    }
}

impl sylvanite::vectors::Unmixed for Rng {}
impl sylvanite::Coins for Rng {
    fn coins(&mut self, out: &mut [u8]) -> Result<(), sylvanite::Error> {
        self.try_fill_bytes(out).map_err(|_| sylvanite::Error::Rng)
    }
}

/// Hands out the given bytes, and fails if too few are left.
pub struct Fixed(pub Vec<u8>);

impl TryRng for Fixed {
    type Error = core::fmt::Error;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Err(core::fmt::Error)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        Err(core::fmt::Error)
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Self::Error> {
        if self.0.len() < out.len() {
            return Err(core::fmt::Error);
        }
        out.copy_from_slice(&self.0.drain(..out.len()).collect::<Vec<_>>());
        Ok(())
    }
}

impl sylvanite::vectors::Unmixed for Fixed {}
impl sylvanite::Coins for Fixed {
    fn coins(&mut self, out: &mut [u8]) -> Result<(), sylvanite::Error> {
        self.try_fill_bytes(out).map_err(|_| sylvanite::Error::Rng)
    }
}

pub fn refs(v: &[Vec<u8>]) -> Vec<&[u8]> {
    v.iter().map(|x| &x[..]).collect()
}

/// One test per suite for a generic function.
#[macro_export]
macro_rules! each_suite {
    ($($f:ident),*) => {$(
        mod $f {
            #[test] fn p192t() { super::$f::<sylvanite::P192T>() }
            #[test] fn v192() { super::$f::<sylvanite::V192>() }
            #[test] fn v192t() { super::$f::<sylvanite::V192T>() }
            #[test] fn b192() { super::$f::<sylvanite::B192>() }
        }
    )*};
}
