//! A party of key generation that cheats, for the tests. The library builds without it unless the feature cheat is on.
use super::Party;
use super::disk::Disk;
use super::seeds::{self, Complaint, Dealing, Forward, Header, Hello, Item, Listed};
use super::wire::{Request, Tags};
use crate::Abort;
use crate::engine::{Product, Proof, Window};
use crate::extension::Fq16;
use crate::oracle::View;
use crate::tags::Tag;
use mldsa::ring::{add, sub};

/// A step of key generation, as a party meets it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Step {
    /// The hello.
    Hello,
    /// The dealing.
    Deal,
    /// The accept of a list, with the squares.
    Accept,
    /// A forward.
    Forward,
    /// The commit, with the cubes.
    Commit,
    /// The proof of the check.
    Prove,
    /// The ends of the check.
    Ends,
    /// The opening of the cubes and v.
    Cubes,
    /// The opening of t.
    Key,
    /// The final signature and the key tags.
    Final,
    /// Repair, and the pair parts of a repaired party.
    Repair,
    /// The mark and the commits on disk, for a coordinator that takes over.
    Marks,
}

/// A way for a party to cheat, for tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lie {
    /// Gives no reply from this step on.
    Silent(Step),
    /// Gives no reply at this step alone.
    SilentAt(Step),
    /// Misses the first request of this step, as a late party does, and answers later ones.
    Late(Step),
    /// Deals false bytes, under its own valid signature, to one peer or to all.
    FalseDeal(Option<usize>),
    /// Complains of the first listed dealer's true item.
    FalseComplaint,
    /// Forwards false bytes under its own valid signature.
    FalseForward,
    /// Sends one false point in the first (1) or second (2) round of products, with its true proof.
    FalsePoint(u8),
    /// Holds one false mask share in the first (1) or second (2) round of products, so that its point and its proof
    /// agree with each other and not with the others' shares.
    FalseShare(u8),
    /// Changes one value of its proof, under valid MACs.
    FalseProof,
    /// Sends false MACs on its proof.
    FalseProofTags,
    /// Changes one value of its ends, under valid MACs.
    FalseEnds,
    /// Sends false MACs on its ends.
    FalseEndsTags,
    /// Changes one value of its vector in the opening of the cubes (3) or of t (4), under valid MACs.
    FalseOpening(u8),
    /// Gives false key tags, with their true hash.
    FalseKeyTags,
    /// After its first dealing, deals only to the hellos of that dealing, not to new draws. Forwards nothing.
    NoServe,
}

/// Which step a request asks for.
fn step_of(r: &Request) -> Step {
    match r {
        Request::Start => Step::Hello,
        Request::Hellos(_) => Step::Deal,
        Request::List { .. } => Step::Accept,
        Request::Forward { .. } => Step::Forward,
        Request::Commit { .. } => Step::Commit,
        Request::Prove { .. } | Request::SignProof => Step::Prove,
        Request::Ends { .. } => Step::Ends,
        Request::Cubes { .. } => Step::Cubes,
        Request::Key { .. } => Step::Key,
        Request::Final { .. } | Request::Tags { .. } => Step::Final,
        Request::Repair { .. } | Request::PairWith { .. } => Step::Repair,
        Request::Marks => Step::Marks,
        Request::At { request, .. } => step_of(request),
        Request::Whole(steps) => step_of(&steps[steps.len() - 1]),
    }
}

/// The lies of one party, and what they remember.
#[derive(Clone, Default)]
pub(super) struct Lies {
    told: Vec<Lie>,
    dealt_once: bool,
    first_dealt: Vec<View>,
    missed: bool,
}

impl Party {
    /// Makes the party cheat. Lies add up, but only one Late ever fires, and two FalseDeal on an item cancel.
    pub fn cheat(&mut self, lie: Lie) {
        self.lies.told.push(lie);
    }

    /// Drops the party's lies, for tests of a party that comes back.
    pub fn honest(&mut self) {
        self.lies.told = Vec::new();
    }
}

impl Lies {
    /// Whether the party tells this lie.
    fn tells(&self, lie: Lie) -> bool {
        self.told.contains(&lie)
    }

    /// Whether the party is silent at the step that a request asks for.
    pub(super) fn mute(&mut self, request: &Request) -> bool {
        let step = step_of(request);
        if !self.missed && self.tells(Lie::Late(step)) {
            self.missed = true;
            return true;
        }
        self.told.iter().any(|lie| match *lie {
            Lie::Silent(s) => step >= s,
            Lie::SilentAt(s) => step == s,
            Lie::NoServe => step == Step::Forward,
            _ => false,
        })
    }

    /// The hellos to which it deals: after its first dealing, under NoServe, those of that dealing alone.
    pub(super) fn hellos(&mut self, mut chosen: Vec<Hello>) -> Vec<Hello> {
        if self.dealt_once && self.tells(Lie::NoServe) {
            chosen.retain(|h| self.first_dealt.contains(&h.digest()));
        }
        if !self.dealt_once {
            for h in &chosen {
                self.first_dealt.push(h.digest());
            }
        }
        self.dealt_once = true;
        chosen
    }

    /// The dealing with false items, signed anew.
    pub(super) fn deal(
        &self,
        mut d: Dealing,
        sk: &[u8],
        ids: &[Vec<u8>; 4],
        purpose: &View,
    ) -> Result<Dealing, Abort> {
        for lie in &self.told {
            if let Lie::FalseDeal(to) = *lie {
                for item in d.items.iter_mut() {
                    if to.is_none() || to == Some(item.to) {
                        item.masked[0] ^= 1;
                    }
                }
                d.resign(sk, ids, purpose)?;
            }
        }
        Ok(d)
    }

    /// A false complaint on the first listed dealer's item.
    pub(super) fn complaint(
        &self,
        disk: &Disk,
        list: &Listed,
        deals: &[(Header, Item)],
    ) -> Option<Complaint> {
        if !self.tells(Lie::FalseComplaint) {
            return None;
        }
        let (header, item) =
            deals.iter().find(|d| d.0.from != disk.me && seeds::listed_at(list, d.0.from).is_some())?;
        Some(Complaint {
            by: disk.me,
            accused: header.from,
            header: Some(header.clone()),
            forward: None,
            item: item.clone(),
            seed: seeds::kem_seed(&disk.sigma, header.from, disk.draw),
        })
    }

    /// The forward with a false byte, signed anew.
    pub(super) fn forward(
        &self,
        mut f: Forward,
        sk: &[u8],
        ids: &[Vec<u8>; 4],
        purpose: &View,
    ) -> Result<Forward, Abort> {
        if self.tells(Lie::FalseForward) {
            f.item.masked[0] ^= 1;
            f.resign(sk, ids, purpose)?;
        }
        Ok(f)
    }

    /// Moves one mask share of a round (1 or 2), once, at the first place of the party's first window.
    pub(super) fn share(&self, round: u8, me: usize, windows: &[Window], p: &mut Product, moved: &mut bool) {
        if let Some(w) = windows.iter().find(|w| w.has(me))
            && self.tells(Lie::FalseShare(round))
            && !*moved
        {
            p.mask[w.lo] = sub(p.mask[w.lo], 1);
            *moved = true;
        }
    }

    /// The points of a round with one false point.
    pub(super) fn points(&self, round: u8, mut points: Vec<Vec<u32>>) -> Vec<Vec<u32>> {
        if self.tells(Lie::FalsePoint(round)) && !points.is_empty() {
            points[0][0] = add(points[0][0], 1);
        }
        points
    }

    /// The proof with one false value.
    pub(super) fn proof(&self, mut proof: Proof) -> Proof {
        if self.tells(Lie::FalseProof) && !proof.rounds.is_empty() {
            proof.rounds[0] = proof.rounds[0].add(&Fq16::ONE);
        }
        proof
    }

    /// Zeros in the place of MACs, under the lie that says so.
    pub(super) fn tags(&self, lie: Lie, tags: Tags) -> Tags {
        if self.tells(lie) { [[0; 32]; 4] } else { tags }
    }

    /// Values with one false value, under the lie that says so.
    pub(super) fn values(&self, lie: Lie, mut values: Vec<u32>) -> Vec<u32> {
        if self.tells(lie) && !values.is_empty() {
            values[0] = add(values[0], 1);
        }
        values
    }

    /// Key tags with one false value.
    pub(super) fn key_tags(&self, mut tags: Vec<Tag>) -> Vec<Tag> {
        if self.tells(Lie::FalseKeyTags) {
            tags[0][0] = add(tags[0][0], 1);
        }
        tags
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_serve_deals_to_the_hellos_of_its_first_dealing_alone() {
        let keys = |from| [0; 4].map(|_| vec![from as u8]);
        let hello = |from, draw| Hello { from, draw, keys: keys(from), sig: Vec::new() };
        for (lie, served) in [(Lie::NoServe, 1), (Lie::FalseProof, 3)] {
            let mut lies = Lies { told: vec![lie], ..Lies::default() };
            assert_eq!(lies.hellos(vec![hello(1, 0), hello(2, 0)]).len(), 2);
            assert_eq!(lies.hellos(vec![hello(1, 0), hello(2, 1), hello(3, 0)]).len(), served);
        }
    }
}
