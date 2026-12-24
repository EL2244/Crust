//! The translation to Lean reads this file in place of the one of the same path under src. Each item keeps its name
//! and its signature less async, and has no body: translate.toml lists it as opaque, and Lean models it by hand.
use std::sync::Arc;

use ml_kem::DecapsulationKey1024;

use super::runs::{Done, Duty};
use super::{Disk, Filled};
use crate::End;
use crate::engine::DrawKey;
use crate::hash::{Digest, Stream};
use crate::link::line::Stand;
use crate::link::{Got, Sent};
use crate::secret::Secret;

pub struct Process {
    pub host: Arc<DecapsulationKey1024>,
    pub disk: Arc<dyn Disk>,
}

impl Process {
    pub fn sound(&self) -> Result<(), End> {
        unimplemented!()
    }

    pub fn fresh(&self, _purpose: u64) -> Result<Stream, End> {
        unimplemented!()
    }

    pub fn filled(&self, _draws: DrawKey) -> Result<DrawKey, End> {
        unimplemented!()
    }
}

pub fn host_key(_seed: &[u8; 64]) -> Vec<u8> {
    unimplemented!()
}

pub fn kem_valid(_key: &[u8]) -> bool {
    unimplemented!()
}

pub fn encapsulate(_key: &[u8], _fresh: &[u8; 32]) -> Option<(Secret<Vec<u8>>, Secret<[u8; 32]>)> {
    unimplemented!()
}

pub fn decapsulate(_host: &DecapsulationKey1024, _ciphertext: &[u8]) -> Secret<[u8; 32]> {
    unimplemented!()
}

pub struct Host(core::marker::PhantomData<Arc<Process>>);

impl Host {
    pub fn new<F: Filled>(
        _seed: &[u8],
        _disk: Arc<dyn Disk>,
        _source: impl FnMut(&mut [u8]) -> F + Send + 'static,
    ) -> Option<Self> {
        unimplemented!()
    }

    pub fn process(&self) -> Arc<Process> {
        unimplemented!()
    }

    pub fn sound(&self) -> Result<(), End> {
        unimplemented!()
    }

    pub fn fail(&mut self) {
        unimplemented!()
    }

    pub fn lacks(&self, _committee: &Digest) -> bool {
        unimplemented!()
    }

    pub fn read(&self, _committee: &Digest) -> Option<Secret<Vec<u8>>> {
        unimplemented!()
    }

    pub fn mark(&self, _report: &[u8]) -> bool {
        unimplemented!()
    }

    pub fn marked(&self, _report: &[u8]) -> bool {
        unimplemented!()
    }

    pub fn own_key(&self) -> Vec<u8> {
        unimplemented!()
    }

    pub fn count_from(&mut self, _calls: u64) {
        unimplemented!()
    }
}

pub struct Chain<Done>(core::marker::PhantomData<Done>);

impl Chain<Done> {
    pub fn new(_host: &Host, _duty: Duty) -> Self {
        unimplemented!()
    }
}

impl<Done> Chain<Done> {
    pub fn run(&mut self, _host: &mut Host, _got: Option<Got>) -> Result<Stand<Sent, Done>, End> {
        unimplemented!()
    }

    pub fn left(&mut self) -> Option<Sent> {
        unimplemented!()
    }
}
