//! The translation to Lean reads this file in place of the one of the same path under src. Each item keeps its name
//! and its signature less async, and has no body: translate.toml lists it as opaque, and Lean models it by hand.
use std::sync::Arc;

use super::{Outbound, Inbound, Relay, Finished, Job, Coordinator};
use crate::End;
use crate::quorum::Quorum;
use crate::hash::Digest;
use crate::link::{Got, Sent, Stand};
use crate::packed::deal::PackedDeals;
use crate::plan::Finding;
use crate::secret::Secret;
use crate::task::Task;

pub struct Channel(core::marker::PhantomData<Finding>);

impl Channel {
    pub fn trade(&mut self, _outbound: Outbound) -> Result<Inbound, End> {
        unimplemented!()
    }

    pub fn leave(&mut self, _found: Finding) {
        unimplemented!()
    }
}

pub struct Course(core::marker::PhantomData<Finished>);

impl Course {
    pub fn new(_quorum: Arc<Quorum>, _start: [Digest; 2], _job: Job) -> Self {
        unimplemented!()
    }

    pub fn on<F: Into<Result<Finished, End>>>(_quorum: Arc<Quorum>, _start: [Digest; 2], _steps: impl FnOnce(Relay) -> F) -> Self {
        unimplemented!()
    }

    pub fn run(&mut self, _inbound: Option<Inbound>) -> Result<Stand<Outbound, Finished>, End> {
        unimplemented!()
    }

    pub fn left(&mut self) -> Finding {
        unimplemented!()
    }
}

pub struct Flag(core::marker::PhantomData<bool>);

impl Flag {
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        unimplemented!()
    }

    pub fn raise(&mut self) {
        unimplemented!()
    }

    pub fn raised(&self) -> bool {
        unimplemented!()
    }

    pub fn raised_apart(&self) -> bool {
        unimplemented!()
    }

    pub fn share(&self) -> Self {
        unimplemented!()
    }
}

pub struct Replay(core::marker::PhantomData<Got>);

impl Replay {
    pub fn new(
        _task: Task,
        _quorum: Arc<Quorum>,
        _params: usize,
        _place: usize,
        _nonce: Vec<u8>,
        _seeds: Secret<Vec<u8>>,
        _keys: Vec<u8>,
        _deals: Option<Arc<PackedDeals>>,
    ) -> Self {
        unimplemented!()
    }

    pub fn run(&mut self, _answer: Option<Got>) -> Result<Stand<Sent, ()>, End> {
        unimplemented!()
    }
}

pub type Work<'a> = &'a (dyn Fn() + Sync);

impl Coordinator {
    pub fn finding_by(&mut self, _late: bool, _side_by_side: &dyn Fn(Work)) -> Finding {
        unimplemented!()
    }
}
