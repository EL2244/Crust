//! Identification before the commit point. All parties disclose their seeds and session keys. The coordinator tests
//! these against their commitments and against each other, and then replays each party on the replies that it sent. An
//! honest party's messages follow from its secrets and these replies, so its replay never differs.
use crate::Step;
use crate::channel::{COMMITMENT, key_commitments};
use crate::committee::KEY;
use crate::coordinator::{Messages, Preparing, blames, complaints, digest, heard};
use crate::group::{has, position};
use crate::prepare::{Prepare, Program};
use crate::rounding::{candidates, seed_commitment};
use crate::select::Findings;
use crate::wire::Cut;

impl<P: Program> Preparing<P> {
    /// The bytes of seeds in the disclosure of place i.
    pub fn seed_bytes(&self, i: usize) -> usize {
        if has(&self.task.group.rounders(), i) { KEY * candidates(&self.task) } else { 0 }
    }

    /// Whether the disclosed seeds of place i meet their commitments.
    pub fn seeds_hold(&self, i: usize, seeds: &[u8]) -> bool {
        let (number, mut bound) = (self.task.group.number(i), true);
        for c in 0..seeds.len() / KEY {
            let due = &self.seeds[i][COMMITMENT * c..COMMITMENT * (c + 1)];
            bound = bound
                && seed_commitment(&seeds[KEY * c..KEY * (c + 1)], &self.nonces[i], number, c)[..] == *due;
        }
        bound
    }

    /// Whether the disclosed seeds and keys of place i meet their commitments.
    fn bound(&self, i: usize, shown: &[u8]) -> bool {
        let (group, (seeds, keys)) = (&self.task.group, shown.split_at(self.seed_bytes(i)));
        key_commitments(group, &self.channel().session, i, keys) == self.commitments[i]
            && self.seeds_hold(i, seeds)
    }

    /// The session key that place i disclosed for its partner j.
    fn key<'a>(&self, shown: &'a [u8], i: usize, j: usize) -> &'a [u8] {
        let at = self.seed_bytes(i) + KEY * position(&self.task.group.partners(i), j);
        &shown[at..at + KEY]
    }

    /// Whether the replayed party gives the message that it sent after reply number n.
    fn repeats(&self, party: &mut Prepare<P>, i: usize, n: usize) -> bool {
        let Ok(Step::Send(message)) = party.round(&self.replies[n].to(i)) else { return false };
        let fields = party.early().ch.fields();
        match Cut::message(fields, i, &message) {
            Some(cut) => digest(&cut, fields.len()) == self.digests[n + 1][i],
            None => false,
        }
    }

    /// The parties that differ from their replay in the first round in which any differs. They run one at a time, since
    /// each holds as much as a live party.
    pub fn replay(&self, mut parties: Vec<Prepare<P>>) -> Vec<u8> {
        let (mut named, mut first) = (Vec::new(), self.replies.len());
        while let Some(mut party) = parties.pop() {
            let (i, mut n) = (parties.len(), 0);
            while n < self.replies.len() && n <= first && self.repeats(&mut party, i, n) {
                n += 1;
            }
            if n < first {
                (named, first) = (Vec::new(), n);
            }
            if n == first && n < self.replies.len() {
                named.push(self.task.group.point(i));
            }
        }
        named.reverse();
        named
    }

    /// Whether the coordinator holds the messages of one round more than it has answered, as after an early failure.
    fn failed_early(&self) -> bool {
        self.digests.len() == self.replies.len() + 1
    }

    /// The findings from the disclosures. They are empty only if an honest batch failed by chance.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        let (group, mut shown) = (&self.task.group, Vec::new());
        let mut found = complaints(group, &group.old, disclosures);
        for i in 0..group.size() {
            let (bytes, came) = heard(disclosures, i);
            if !came {
                found.silent.push(group.point(i));
            } else if bytes.len() == self.seed_bytes(i) + KEY * group.partners(i).len() {
                shown.push(bytes);
            } else if !blames(&group.old, group.point(i), &bytes) {
                found.cheaters.push(group.point(i));
            }
        }
        if shown.len() < group.size() || self.commitments.len() < group.size() || !self.failed_early() {
            return found;
        }
        for i in 0..group.size() {
            if !self.bound(i, &shown[i]) {
                found.cheaters.push(group.point(i));
            }
            for j in i + 1..group.size() {
                if has(&group.partners(i), j) && self.key(&shown[i], i, j) != self.key(&shown[j], j, i) {
                    found.disputes.push((group.point(i), group.point(j)));
                }
            }
        }
        if found.cheaters.is_empty() && found.disputes.is_empty() {
            let mut parties = Vec::new();
            for i in 0..shown.len() {
                let (seeds, keys) = shown[i].split_at(self.seed_bytes(i));
                parties.push(Prepare::replay(&self.task, &self.on.key, i, &self.nonces[i], seeds, keys));
            }
            found.cheaters = self.replay(parties);
        }
        found
    }
}
