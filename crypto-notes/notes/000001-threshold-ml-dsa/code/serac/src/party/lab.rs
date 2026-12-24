//! What a cheater reads of its own memory.
use super::Party;
use crate::attempts::Attempt;
use crate::attempts::Block;
use crate::items::Blinds;
use crate::items::Kit;
use crate::items::Nonce;
use crate::order::Name;
use crate::pool::Item;
use crate::release;
use crate::rule;
use crate::sign::Step;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;

impl Party {
    pub(super) fn keep_kit(&mut self, name: &Name, kit: &Kit) {
        if !self.limits.holds(rule::KIT_ONCE) {
            self.pool.kits.push((*name, Box::new(Kit { factors: kit.factors.clone(), ..*kit })));
        }
    }

    /// A nonce that it holds.
    pub fn nonce(&self, name: &Name) -> Option<&Nonce> {
        if let Item::Nonce(y, _) = &self.pool.items[self.pool.find(name)?].item { Some(y) } else { None }
    }

    /// A block that it holds.
    pub fn block(&self, name: &Name) -> Option<&Block> {
        if let Item::Block(b) = &self.pool.items[self.pool.find(name)?].item { Some(b) } else { None }
    }

    /// The blinds of a pool that it holds.
    pub fn blinds(&self, pool: &Digest) -> Option<&Blinds> {
        Some(&self.pool.pools[self.pool.pool(pool)?].2)
    }

    /// The points of xi' - 16 c s_2 of an attempt in flight.
    pub fn rest(&self, (batch, k): (Digest, usize)) -> Option<&[u32]> {
        Some(&self.pool.attempts[self.pool.attempt(&batch, k)?].flight.as_ref()?.rest)
    }

    /// A kit that it holds.
    pub fn kit(&self, name: &Name) -> Option<&Kit> {
        Some(&self.pool.kits[self.pool.kit(&name.batch[..8], name.index)?].1)
    }

    /// An open attempt, and the kit with the point of D once Mask was sent.
    pub fn attempt(&self, (batch, k): (Digest, usize)) -> Option<(&Attempt, Option<(&Kit, u64)>)> {
        let open = &self.pool.attempts[self.pool.attempt(&batch, k)?];
        Some((&open.data, open.flight.as_ref().and_then(|f| Some((&*f.kit.as_ref()?.1, f.point)))))
    }

    /// Its own key.
    pub fn own(&self) -> &Key {
        &self.share.own
    }

    /// The bytes of its four keys as a keeper in the release on a view.
    pub fn release_bytes(&self, signers: Set, view: &Digest, slot: usize) -> Vec<u8> {
        release::own_bytes(&Step { signers, d: *view }, &self.share.group.kid, &self.keys, slot)
    }

    /// Its points of the fourth key and blind of each keeper in the release on a view.
    pub fn release_points(&self, signers: Set, view: &Digest, slot: usize) -> Vec<(K, K)> {
        release::own_points(&Step { signers, d: *view }, &self.share.group.kid, &self.keys, slot)
    }
}
