//! The public tables that all blocks of a suite read.
use core::marker::PhantomData;
use std::sync::Arc;

use moulin_mpc::crs::Crs;
use moulin_mpc::error::Abort;
use moulin_unaided::{Committee, GroupKey};

use crate::maps::Mixer;
use crate::placement::Placement;
use crate::suite::{Suite, serving};

/// The reference string, the layout and the mixer. The caller keeps one value and lends it to each call.
pub struct Tables<S> {
    pub(crate) crs: Crs,
    pub(crate) placement: Placement,
    pub(crate) mixer: Arc<Mixer>,
    suite: PhantomData<S>,
}

impl<S: Suite> Tables<S> {
    /// The tables on this reference string, which other sessions may have expanded in part.
    pub fn new(crs: Crs) -> Self {
        let (placement, mixer) = (Placement::new(&S::PROFILE, S::STACKS), Arc::new(Mixer::new(&S::PROFILE)));
        Self { crs, placement, mixer, suite: PhantomData }
    }

    /// Expands what a block on these signers reads of the reference string, if they are a quorum of the key's committee
    /// that its key set serves. Only signers need it.
    pub fn prepare(&mut self, committee: &Committee, key: &GroupKey, signers: &[u8]) -> Result<(), Abort> {
        serving(committee, key, signers)?;
        self.crs.expand_for(Some(*key.crs_seed()), signers, self.placement.layout());
        Ok(())
    }

    /// The reference string, for the other sessions of unaided Moulin.
    pub fn crs(&mut self) -> &mut Crs {
        &mut self.crs
    }
}
