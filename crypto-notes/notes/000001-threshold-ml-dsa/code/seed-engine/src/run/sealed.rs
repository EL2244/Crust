//! A party's seals and tags (section 12).
use super::Run;
use crate::Abort;
use crate::hash;
use crate::keys::Keys;
use crate::sealed;
use zeroize::Zeroize;

impl Run {
    /// Seals the message of the next round if this party has a sealed place, and appends its tags if it is a guard.
    pub(super) fn seal(&mut self, keys: &Keys, out: &mut Vec<u8>) {
        let (r, guards) = (self.done + 1, self.plan.guards());
        let (all, lists) = self.plan.sealers(r);
        if (all >> self.me) & 1 == 1 {
            let tags = keys.tags_in(r, &self.g, guards);
            let read = if self.holds(sealed::rule::TAGS) { tags.len() } else { 0 };
            sealed::add_stream(guards, r, &self.g, self.me, &tags[..read], out);
            if (lists >> self.me) & 1 == 1 {
                self.sum.copy_from_slice(&sealed::sum(&tags));
            }
        }
        if (guards >> self.me) & 1 == 1 {
            keys.tags_out(r, &self.g, all, out);
        }
    }

    /// Wipes the own lists, which are secret until their seal opens, and makes room for the next ones.
    pub(super) fn room_for_lists(&mut self) {
        self.lists.zeroize();
        #[cfg(valgrind)]
        drop(core::mem::take(&mut self.lists));
        if (self.plan.sealers(self.done + 1).1 >> self.me) & 1 == 1 {
            self.lists = Vec::with_capacity(self.plan.sent(self.done + 1, self.me));
        }
        // Lists in the clear may grow. For ct.sh they get room for one round, so that a freed list was under a seal.
        #[cfg(valgrind)]
        if (self.plan.sealers(self.done + 1).0 >> self.me) & 1 == 0 {
            self.lists.reserve(self.plan.sent(self.done + 1, self.me));
        }
    }

    /// Tests the sum of tags at the end of a reply of the right length, and gives the rest.
    pub(super) fn unsealed<'a>(&self, reply: &'a [u8]) -> Result<&'a [u8], Abort> {
        let rest = reply.len() - self.plan.sum_replied(self.done + 1, self.me);
        if rest < reply.len() && !hash::same(&reply[rest..], &self.sum[..]) && self.holds(sealed::rule::SUM) {
            return Err(Abort::Test);
        }
        Ok(&reply[..rest])
    }
}
