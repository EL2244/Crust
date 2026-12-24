//! A helper's part in a batch for signing, from its key to its sender. One stored key gives the helper's number, its
//! pair keys with the other helpers and kid, the public data gives the geometry, and the same key then hands the
//! outputs off. With the feature testing off no other call makes a sender, since outputs that leave under
//! another helper's key, or that were made on the pair keys of another key or on a lower bound, give the
//! signing key away in one attempt. A key refuses public data other than its own.
use crate::circuit::{Attempts, Ready};
use crate::engine::{Helper, Step};
use crate::hand_off::{Sender, shown};
use crate::hash::Digest;
use crate::key::{HelperKey, Public};
use crate::pack::Geometry;
use crate::shows::{Many, View};
use crate::wire::Abort;
use alloc::vec::Vec;

/// The most groups that fit the cap of a batch, at one lane. With more lanes 61 fit, and the helper refuses more.
pub const MOST_GROUPS: usize = 70;

/// A helper that prepares groups of attempts under its own key. Sender::new is private to this crate:
///
/// ~~~compile_fail,E0624
/// let _ = gyre_helped::hand_off::Sender::new;
/// ~~~
pub struct Preparer {
    geo: Geometry,
    engine: Helper<Many<Attempts>>,
    key: HelperKey,
}

impl Preparer {
    /// The helper that holds this key, in a batch of this many groups named task on a fresh seed and the geometry of the
    /// public data. None if the key serves other public data, its number lies past the helpers, there is one helper
    /// alone, or the groups are more than any batch holds.
    pub fn for_key(
        public: &Public,
        key: HelperKey,
        task: [u8; 32],
        seed: &[u8; 32],
        groups: usize,
    ) -> Option<Preparer> {
        if !key.serves(public) || key.me >= public.helpers || groups > MOST_GROUPS {
            return None;
        }
        let geo = Geometry::new(public.helpers, public.corrupt, public.lanes)?;
        let mut parts = Vec::with_capacity(groups);
        for _ in 0..groups {
            parts.push(Attempts::for_key(View::of(geo.to_points[key.me].clone()), public));
        }
        let engine = Helper::new(&geo, key.me, key.peers.clone(), key.kid, task, seed, Many::of(parts));
        Some(Preparer { geo, engine, key })
    }

    /// Where the helper stands.
    pub fn step(&self) -> Step {
        self.engine.step()
    }

    /// The batch's name, which hashes kid, the task and all nonces.
    pub fn rid(&self) -> Digest {
        self.engine.rid()
    }

    /// One round of the batch, as Helper::round.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        self.engine.round(&self.geo, incoming)
    }

    /// The sender of the batch's outputs under the helper's own key, with the public part of all groups in order, or
    /// None if the batch has not passed or the public data names another key.
    pub fn sender(self, public: &Public) -> Option<(Sender, Vec<u8>)> {
        ct::wiped!(crate::STACK, {
            let Preparer { geo: _, mut engine, key } = self;
            let (kid, rid, shape) = (engine.kid(), engine.rid(), engine.shape());
            let groups = match engine.program_mut() {
                Some(program) => outputs(program),
                None => return None,
            };
            let open = public_part(&groups);
            let sender = Sender::new(public, key, kid, rid, shape, groups)?;
            Some((sender, open))
        })
    }
}

/// The public parts of the groups, one after the other.
fn public_part(groups: &[Ready]) -> Vec<u8> {
    let mut open = Vec::new();
    for g in 0..groups.len() {
        open.extend_from_slice(&shown(&groups[g]));
    }
    open
}

/// The outputs of each group, in order.
fn outputs(program: &mut Many<Attempts>) -> Vec<Ready> {
    let mut groups = Vec::with_capacity(program.parts.len());
    for g in 0..program.parts.len() {
        groups.push(program.parts[g].ready());
    }
    groups
}
