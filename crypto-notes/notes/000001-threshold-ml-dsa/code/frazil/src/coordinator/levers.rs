//! The index first: bodies come with zero bytes in place of their points, and one round more brings the rests.
use super::Coordinator;
use super::Parts;
use super::Read;
use super::Run;
use super::Turn;
use super::cut;
use super::entry;
use super::list_entry;
use super::masked;
use super::response;
use crate::Abort;
use crate::levers::INDEX;
use crate::profile::Profile;
use crate::rule;
use crate::view;
use crate::view::Name;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::program::members;
use seed_engine::wire;

/// The keys of a position that passed, if one did.
type Found = Result<Option<Vec<Vec<u8>>>, Abort>;

/// Whether all bytes are zero.
fn zero(parts: &[Vec<u8>]) -> bool {
    let mut out = 0;
    for j in 0..parts.len() {
        for i in 0..parts[j].len() {
            out |= parts[j][i];
        }
    }
    out == 0
}

/// Each rest behind len zero bytes.
fn behind(rests: &[Vec<u8>], len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(rests.len());
    for j in 0..rests.len() {
        let mut whole = vec![0; len];
        whole.extend_from_slice(&rests[j]);
        out.push(whole);
    }
    out
}

impl Run {
    /// Whether the coin has opened on a list that sends the index first.
    pub(super) fn cuts(&self) -> bool {
        self.index && !self.shown.is_empty()
    }

    /// Bytes of an answer to a Step or to Respond.
    pub(super) fn cut_bytes(&self, p: &Profile) -> usize {
        let x = self.parts(p);
        if self.due.is_empty() {
            x.first + view::head_bytes(p, self.zeros) * x.bodies + wire::bytes(x.masks, 49)
        } else {
            wire::bytes(p.bundles(), 23)
        }
    }
}

impl Coordinator {
    /// Whether later lists send the index first, at one round more. Order unless the profile names the lever.
    pub fn index_first(&mut self, on: bool) -> Result<(), Abort> {
        if !self.group.profile.pulls(INDEX) {
            return Err(Abort::Order);
        }
        self.index = on;
        Ok(())
    }

    /// d_1 of the next list.
    pub(super) fn formed(&self, first: &Digest) -> Digest {
        view::formed(&self.group.profile, first, self.index & rule::holds(self.without, rule::FORM))
    }

    /// The List of the present form, for each signer.
    pub(super) fn send_list(
        &mut self,
        signers: Set,
        coin: &Name,
        positions: &[(Name, Name)],
    ) -> Vec<Vec<u8>> {
        let mut list = list_entry(&self.group.profile, signers, coin, positions);
        list[0] = if self.index { view::INDEX_LIST } else { view::LIST };
        self.send(signers, &list)
    }

    /// The next reply, the keys of a pass, or what the rests give.
    pub(super) fn read_cut(
        &mut self,
        run: &mut Run,
        signers: Set,
        mu: &Digest,
        answers: &[Vec<u8>],
    ) -> Result<Read, Abort> {
        if !run.due.is_empty() {
            return self.open_rests(run, signers, mu, answers);
        }
        let (p, x) = (self.group.profile, run.parts(&self.group.profile));
        (self.counts.bodies, self.counts.masked) =
            (self.counts.bodies + x.bodies as u64, self.counts.masked + x.masks as u64);
        run.start(&members(signers), answers, x.keys, self.without);
        if !run.keepers(answers, &x, self.without) {
            return Err(Abort::Malformed);
        }
        let end = x.first + view::head_bytes(&p, run.zeros) * x.bodies;
        match self.open_heads(run, signers, answers, &x)? {
            Some(keys) => Ok(Read::Due(keys)),
            None => Ok(Read::Reply(masked(answers, end, x.masks)?)),
        }
    }

    /// Opens first parts in order, up to a pass or a refusal.
    fn open_heads(&mut self, run: &mut Run, signers: Set, answers: &[Vec<u8>], x: &Parts) -> Found {
        let (each, mut found) = (view::head_bytes(&self.group.profile, run.zeros), Ok(None));
        for b in 0..x.bodies {
            if matches!(found, Ok(None)) {
                found = self.open_head(run, signers, cut(answers, x.first + each * b, each));
            }
        }
        found
    }

    /// Opens those of the next position. It passes if the accept keys open all zero bytes.
    fn open_head(&mut self, run: &mut Run, signers: Set, mut heads: Vec<Vec<u8>>) -> Found {
        let (all, i, terms) = (members(signers), run.opened, view::head_bytes(&self.group.profile, 0));
        let name = run.positions[i].0;
        (run.opened, self.counts.tested) = (i + 1, self.counts.tested + 1);
        let Some(kept) = self.kept(&name) else { return Err(Abort::Used) };
        run.unwrap(i, &mut heads);
        let Some((reject, keys)) = self.keys((&name, kept), &all, &cut(&heads, 0, terms)) else {
            return Err(Abort::Test);
        };
        let mut zeros = cut(&heads, terms, run.zeros);
        run.unlock(i, &all, &keys, &mut zeros);
        if !zero(&zeros) {
            run.reject(&reject, self.without);
            return Ok(None);
        }
        self.counts.passed += 1;
        Ok(Some(keys))
    }

    /// Respond for each signer, after what it is owed, at the position that opened last.
    pub(super) fn ask_rests(&mut self, mut run: Run, signers: Set, keys: Vec<Vec<u8>>) -> Turn {
        let (all, position, mut out) = (members(signers), [(run.opened - 1) as u8], Vec::new());
        for j in 0..all.len() {
            let mut next = self.pay(all[j]);
            next.extend_from_slice(&entry(view::RESPOND, &run.coin, &[&position, &keys[j]]));
            out.push(next);
        }
        run.due = keys;
        self.run = Some(run);
        Turn::Step(out)
    }

    /// Takes both streams off the rests, from where the first parts ended.
    fn open_rests(&self, run: &Run, signers: Set, mu: &Digest, rests: &[Vec<u8>]) -> Result<Read, Abort> {
        let (p, i, zeros) = (self.group.profile, run.opened - 1, run.zeros);
        let Some(kept) = self.kept(&run.positions[i].0) else { return Err(Abort::Used) };
        let (terms, len) = (view::head_bytes(&p, 0), wire::bytes(p.bundles(), 23));
        let mut whole = behind(rests, terms + zeros);
        if rule::holds(self.without, rule::REST_CHAIN) {
            run.unwrap(i, &mut whole);
        }
        let mut locked = cut(&whole, terms, zeros + len);
        run.unlock(i, &members(signers), &run.due, &mut locked);
        match response(&p, signers, &cut(&locked, zeros, len), &kept.e) {
            Some(z) => Ok(Read::Rest(self.finish(mu, &run.picks[i], &z))),
            None => Ok(Read::Rest(None)),
        }
    }

    /// Ends the list, which the signers have left at their showings, and gives the signature or the next list.
    pub(super) fn responded(&mut self, run: &Run, signature: Option<Vec<u8>>) -> Result<Turn, Abort> {
        self.end(run, run.opened);
        match signature {
            Some(signature) => {
                self.task = None;
                Ok(Turn::Signed(signature))
            }
            None => self.resume(),
        }
    }
}
