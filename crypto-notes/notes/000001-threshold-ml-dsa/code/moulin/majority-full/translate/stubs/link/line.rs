//! The translation to Lean reads this file in place of src/link/line.rs. `Stand` is whole and is translated.
//! The rest keeps names and signatures less async, with no bodies. Lean models by hand what the code calls.
use std::sync::Arc;

use crate::End;
use crate::engine::DrawKey;
use crate::hash::{Digest, Stream};
use crate::link::{Got, Sent};
use crate::participant::host::Process;
use crate::secret::Secret;

pub struct Port<Out, In>(core::marker::PhantomData<(Out, In)>);

impl<Out, In> Port<Out, In> {
    pub fn trade(&self, _out: Out) -> In {
        unimplemented!()
    }

    pub fn leave(&self, _out: Out) {
        unimplemented!()
    }
}

pub struct Steps<Out, In, Done>(core::marker::PhantomData<(Out, In, Done)>);

pub enum Stand<Out, Done> {
    Waiting(Out),
    Done(Done),
}

impl<Out, In, Done> Steps<Out, In, Done> {
    pub fn new<F: Into<Result<Done, End>>>(_steps: impl FnOnce(Port<Out, In>) -> F) -> Self {
        unimplemented!()
    }

    pub fn run(&mut self, _answer: Option<In>) -> Result<Stand<Out, Done>, End> {
        unimplemented!()
    }

    pub fn left(&mut self) -> Option<Out> {
        unimplemented!()
    }
}

pub struct Line(core::marker::PhantomData<Arc<Process>>);

impl Line {
    pub fn new(_port: Port<Sent, Got>, _process: Arc<Process>) -> Self {
        unimplemented!()
    }

    pub fn bare(_port: Port<Sent, Got>) -> Self {
        unimplemented!()
    }

    pub fn trade(&mut self, _message: Sent) -> Result<Got, End> {
        unimplemented!()
    }

    pub fn leave(&mut self, _word: Sent) {
        unimplemented!()
    }

    pub fn fresh(&mut self, _purpose: u64) -> Result<Stream, End> {
        unimplemented!()
    }

    pub fn filled(&mut self, _draws: DrawKey) -> Result<DrawKey, End> {
        unimplemented!()
    }

    pub fn lacks(&mut self, _committee: &Digest) -> bool {
        unimplemented!()
    }

    pub fn create(&mut self, _committee: &Digest, _key_share: &[u8]) -> bool {
        unimplemented!()
    }

    pub fn decapsulate(&mut self, _ciphertext: &[u8]) -> Secret<[u8; 32]> {
        unimplemented!()
    }
}
