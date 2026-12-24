//! The coordinator takes seals off (section 12).
use super::Relay;
use crate::hash::Key;
use crate::program::members;
use crate::sealed;

/// Appends the sums of tags to the replies.
pub(super) fn append(sums: &[Option<Key>], replies: &mut [Vec<u8>]) {
    for j in 0..sums.len() {
        if let Some(sum) = &sums[j] {
            replies[j].extend_from_slice(sum);
        }
    }
}

impl Relay {
    /// The plain messages of the next round, from messages of the right lengths, and the sum of tags for each target
    /// whose message holds a list.
    pub(super) fn unseal(&self, messages: &[Vec<u8>]) -> (Vec<Vec<u8>>, Vec<Option<Key>>) {
        let (r, t, guards) = (self.next, self.targets.len(), self.plan.guards());
        if guards == 0 {
            return (Vec::new(), vec![None; t]);
        }
        let (all, lists) = self.plan.sealers(r);
        let (mut out, mut tags, mut sums) = (Vec::with_capacity(t), vec![Vec::new(); 32], vec![None; t]);
        for i in 0..t {
            let (l, len) = (self.targets[i], messages[i].len());
            let (at, to) = (len - self.plan.tags_sent(r, l), members(all & !(1 << l)));
            for k in 0..(len - at) / 32 {
                tags[to[k]].extend_from_slice(&messages[i][at + 32 * k..at + 32 * (k + 1)]);
            }
            out.push(messages[i][..at].to_vec());
        }
        for i in 0..t {
            let j = self.targets[i];
            if (all >> j) & 1 == 1 {
                let read = if self.bare { 0 } else { tags[j].len() };
                sealed::add_stream(guards, r, &self.g, j, &tags[j][..read], &mut out[i]);
            }
            if (lists >> j) & 1 == 1 {
                sums[i] = Some(sealed::sum(&tags[j]));
            }
        }
        (out, sums)
    }

    /// Serves parties that leave out the rule TAGS.
    #[cfg(feature = "lab")]
    pub fn without_tags(&mut self) {
        self.bare = true;
    }

    /// The plain messages of the next round, as far as the tags in these messages open them.
    #[cfg(feature = "lab")]
    pub fn opened(&self, messages: &[Vec<u8>]) -> Vec<Vec<u8>> {
        if self.plan.guards() == 0 { messages.to_vec() } else { self.unseal(messages).0 }
    }
}
