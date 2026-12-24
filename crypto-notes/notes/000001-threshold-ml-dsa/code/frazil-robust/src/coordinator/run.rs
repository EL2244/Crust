//! A list in work: choice of items, replies, tags and bodies.
use super::Blame;
use super::Coordinator;
use super::Got;
use super::Job;
use super::Turn;
use super::body;
use super::bytes;
use crate::Profile;
use crate::audit::elements;
use crate::items::Name;
use crate::letter;
use crate::story;
use crate::story::Bunch;
use crate::story::Open;
use crate::story::Position;
use crate::story::Step;
use crate::story::Story;
use crate::story::TAG;
use frazil::coordinator::list_entry;
use frazil::profile::PLACES;
use frazil::view;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::program::members;
use seed_engine::wire;

/// What a signer has sent, as far as it has opened.
pub struct Signer {
    /// Elements in the clear by use, and the terms of each opened body with the chain that covered it.
    pub sent: [Open; 5],
    pub terms: Vec<(Vec<K>, Digest)>,
    pub chain: Option<Digest>,
    /// At a pass the accept key, and the points Z, or none if they are malformed.
    pub accept: Vec<u8>,
    pub bundles: Vec<u32>,
}

impl Signer {
    fn new() -> Signer {
        let (terms, accept, bundles) = (Vec::new(), Vec::new(), Vec::new());
        Signer { sent: story::unsent(), terms, chain: None, accept, bundles }
    }

    /// Appends the elements of a bunch, after at earlier ones of its kind.
    fn open_bunch(&self, b: &Bunch, at: usize, out: &mut Open) {
        if b.kind == story::BODY {
            out.k.extend_from_slice(&self.terms[b.position].0);
        } else {
            out.add(&self.sent[b.kind as usize], b, at);
        }
    }

    /// Takes the terms for count keepers. False if one is malformed.
    fn take_keepers(&mut self, x: &[u8], count: usize) -> bool {
        let mut good = true;
        for g in 0..count {
            match Six::decode(&x[Six::BYTES * g..][..Six::BYTES]) {
                Ok(term) => self.sent[story::KEEPERS as usize].p.push(term),
                Err(_) => good = false,
            }
        }
        good
    }

    /// The same for count Masks.
    fn take_masks(&mut self, x: &[u8], count: usize) -> bool {
        let Ok(terms) = large::take(x, count) else { return false };
        for k in 0..terms.len() {
            self.sent[story::MASK as usize].p.push(Six::embed(terms[k]));
        }
        true
    }

    /// Takes the elements in the clear of an answer with these parts. False if it is malformed.
    fn take(&mut self, x: &[u8], parts: &Parts) -> bool {
        if x.len() != parts.len {
            return false;
        }
        if parts.first {
            self.sent[story::COIN as usize].k = elements(x);
            return true;
        }
        self.sent[story::KEYS as usize].k.extend_from_slice(&elements(&x[..parts.keys]));
        let keepers = self.take_keepers(&x[parts.keys..], parts.keepers);
        self.take_masks(&x[parts.end..], parts.masks) & keepers
    }

    /// The same, and false if the answer is missing.
    fn hear(&mut self, answer: &Option<Vec<u8>>, parts: &Parts) -> bool {
        match answer {
            Some(x) => self.take(x, parts),
            None => false,
        }
    }

    /// Takes the key of position i, moves the chain, and tells which tags fit.
    fn key(&mut self, (d, i, j): (&Digest, usize, usize), key: &K, tags: &[u8]) -> (bool, bool) {
        self.accept.clear();
        key.encode(&mut self.accept);
        let zero = story::tag(d, i, j, 0, &self.accept) == tags[..TAG];
        let one = story::tag(d, i, j, 1, &self.accept) == tags[TAG..2 * TAG];
        self.chain = Some(view::rejected(&self.terms[i].1, &self.accept));
        (zero, one)
    }

    /// Takes the lock off the points Z, and keeps them if they are well formed.
    fn unlock(&mut self, p: &Profile, (d, i, j): (&Digest, usize, usize), z: &mut [u8]) {
        view::lock(d, i, j, &self.accept, z);
        match wire::take_residues(z, p.bundles()) {
            Ok(values) => self.bundles = values,
            Err(_) => self.bundles = Vec::new(),
        }
    }
}

/// The parts of an answer: the bytes of keys, the counts of keepers and Masks, the place of the tag on the chain, the
/// place of the Masks and the length.
struct Parts {
    first: bool,
    keys: usize,
    keepers: usize,
    masks: usize,
    at: usize,
    end: usize,
    len: usize,
}

/// A list, in work or ended.
pub struct Run {
    pub story: Story,
    pub mu: Digest,
    pub coin: Name,
    pub positions: Vec<(Name, Name)>,
    /// d_a and the kit of each position.
    pub digests: Vec<(Digest, Name)>,
    pub picks: Vec<view::Picked>,
    /// By rank.
    pub signers: Vec<Signer>,
    /// The owners of chain tags that miss, and at a position that misses those whose tags show 0 and 1.
    pub missed: Set,
    pub shown: Option<[Set; 2]>,
    /// The senders of malformed accounts beside sketches, who are named when the list is dismissed.
    pub cut: Set,
    /// The sum e of the position that has passed.
    pub e: Vec<u32>,
}

impl Run {
    /// The positions whose bodies have all opened.
    pub fn opened(&self) -> usize {
        self.signers[0].terms.len()
    }

    /// At a pass, the signers whose points Z are malformed.
    pub fn torn(&self) -> Set {
        let (all, mut out) = (members(self.story.signers), 0);
        for i in 0..all.len() {
            out |= (self.signers[i].bundles.is_empty() as Set) << all[i];
        }
        out
    }

    /// The open elements of the signer with this rank.
    pub fn open(&self, bunches: &[Bunch], rank: usize) -> Open {
        let (mut out, mut at) = (Open::default(), [0; 5]);
        for i in 0..bunches.len() {
            let kind = bunches[i].kind as usize;
            self.signers[rank].open_bunch(&bunches[i], at[kind], &mut out);
            at[kind] += bunches[i].count;
        }
        out
    }

    /// The positions that the last step has masked, and those whose bodies it holds.
    fn last(&self) -> (usize, usize) {
        match self.story.steps.last() {
            Some(s) => (s.masked, s.released),
            None => (0, 0),
        }
    }

    /// The parts of the answers to the last message.
    fn parts(&self, p: &Profile) -> Parts {
        let ((masks, bodies), first) = (self.last(), self.story.steps.is_empty());
        let keys = 32 * p.t * (bodies > 0 && bodies == self.story.numbers.len()) as usize;
        let (keepers, each) = ((p.f + 1) * (bodies > 0) as usize, 2 * TAG + view::body_bytes(p));
        let at = keys + Six::BYTES * keepers;
        let end = at + TAG * (bodies > 0) as usize + each * bodies;
        let len = if first { 64 } else { end + wire::bytes(masks, 49) };
        Parts { first, keys, keepers, masks, at, end, len }
    }

    /// Takes the elements in the clear. It gives the place of the tag on the chain.
    fn read(&mut self, p: &Profile, got: &Got) -> Result<usize, Blame> {
        let (all, parts, mut blame) = (members(self.story.signers), self.parts(p), Blame::default());
        for i in 0..all.len() {
            if !self.signers[i].hear(&got[all[i]], &parts) {
                blame.fault(all[i], got[all[i]].is_some());
            }
        }
        if blame.any() == 0 { Ok(parts.at) } else { Err(blame) }
    }

    /// The key of the coin toward the signer with rank l.
    fn coin_key(&self, l: usize) -> Vec<u8> {
        let (mut key, mut out) = (K::ZERO, Vec::new());
        for j in 0..self.signers.len() {
            key = key.plus(&self.signers[j].sent[story::KEYS as usize].k[l]);
        }
        key.encode(&mut out);
        out
    }

    /// The newest key of the keeper with rank l among count.
    fn keeper_key(&self, l: usize, count: usize) -> Vec<u8> {
        let (mut key, mut out) = (Six::default(), Vec::new());
        for j in 0..self.signers.len() {
            let terms = &self.signers[j].sent[story::KEEPERS as usize].p;
            key = key.plus(&terms[terms.len() - count + l]);
        }
        key.encode(&mut out);
        out
    }

    /// The chain of signer j, which has the rank l, after the keys of this message.
    fn chain(&self, f: usize, (l, j): (usize, usize)) -> Digest {
        let chain = self.signers[l].chain.unwrap_or(view::chain(&self.story.first, j, &self.coin_key(l)));
        if l <= f { view::kept(&chain, &self.keeper_key(l, f + 1)) } else { chain }
    }

    /// Moves all chains, and tests their tags, which start at byte at.
    fn chains(&mut self, f: usize, got: &Got, at: usize) {
        let (all, d, from) = (members(self.story.signers), self.story.d(), self.opened());
        for l in 0..all.len() {
            let chain = self.chain(f, (l, all[l]));
            let tag = story::tag(&d, from, all[l], story::CHAIN, &chain);
            self.missed |= ((tag != bytes(got, all[l])[at..at + TAG]) as Set) << all[l];
            self.signers[l].chain = Some(chain);
        }
    }

    /// Takes the cover off the body of the signer with rank j, adds its terms to the keys and keeps them.
    fn unwrap(&mut self, (d, i, j): (&Digest, usize, usize), part: &mut [u8], keys: &mut [K]) {
        let chain = self.signers[j].chain.unwrap_or([0; 64]);
        view::wrap(d, i, &chain, &mut part[2 * TAG..]);
        let terms = elements(&part[2 * TAG..2 * TAG + 32 * keys.len()]);
        for l in 0..keys.len() {
            keys[l] = keys[l].plus(&terms[l]);
        }
        self.signers[j].terms.push((terms, chain));
    }

    /// The owners of tags that fit, for both kinds.
    fn tags(&mut self, (d, i): (&Digest, usize), all: &[usize], keys: &[K], parts: &[Vec<u8>]) -> [Set; 2] {
        let (mut zero, mut one) = (0, 0);
        for j in 0..all.len() {
            let fits = self.signers[j].key((d, i, all[j]), &keys[j], &parts[j]);
            zero |= (fits.0 as Set) << all[j];
            one |= (fits.1 as Set) << all[j];
        }
        [zero, one]
    }

    /// Opens position i, whose tags and bodies start at byte at.
    fn position(&mut self, p: &Profile, (d, i): (&Digest, usize), got: &Got, at: usize) -> End {
        let (all, each) = (members(self.story.signers), 2 * TAG + view::body_bytes(p));
        let (mut parts, mut keys) = (cut(got, &all, at, each), vec![K::ZERO; p.t]);
        for j in 0..all.len() {
            self.unwrap((d, i, j), &mut parts[j], &mut keys);
        }
        let shown = self.tags((d, i), &all, &keys, &parts);
        if shown[1] == self.story.signers {
            for j in 0..all.len() {
                self.signers[j].unlock(p, (d, i, all[j]), &mut parts[j][2 * TAG + 32 * p.t..]);
            }
            return End::Passed;
        }
        if shown[0] != self.story.signers {
            self.shown = Some(shown);
            return End::Missed;
        }
        End::Refused
    }

    /// Adds the part of the signer with rank j to the values at the lanes.
    fn add_point(&self, p: &Profile, (j, holder): (usize, usize), values: &mut [u32]) {
        for s in 0..p.lanes() {
            let weight = fq::lagrange_at(self.story.signers, holder, s + 1);
            add_lane(values, p.lanes(), s, weight, &self.signers[j].bundles);
        }
    }

    /// The values at all places, if all points are well formed.
    fn values(&self, p: &Profile) -> Option<Vec<u32>> {
        let (all, mut values, mut whole) = (members(self.story.signers), vec![0; PLACES[0]], true);
        for j in 0..all.len() {
            whole &= !self.signers[j].bundles.is_empty();
            if whole {
                self.add_point(p, (j, all[j]), &mut values);
            }
        }
        if whole { Some(values) } else { None }
    }

    /// Part c of the coin.
    fn coin(&self, c: usize) -> K {
        let mut sum = K::ZERO;
        for j in 0..self.signers.len() {
            sum = sum.plus(&self.signers[j].sent[story::COIN as usize].k[c]);
        }
        sum
    }

    /// The sums of the last count Masks.
    fn numbers(&self, count: usize) -> Vec<u64> {
        let (mut sums, from) = (vec![0; count], self.picks.len() - count);
        for j in 0..self.signers.len() {
            add_masks(&mut sums, &self.signers[j].sent[story::MASK as usize].p[from..]);
        }
        sums
    }

    /// The reply: the coin after List, and else these sums.
    fn reply(&self, sums: &[u64]) -> Vec<u8> {
        let mut out = Vec::new();
        if self.story.steps.is_empty() {
            self.coin(0).encode(&mut out);
            self.coin(1).encode(&mut out);
        }
        wire::put_wide(&mut out, sums, 49);
        out
    }

    /// Writes a step into the story.
    fn note(&mut self, step: Step, mut picks: Vec<view::Picked>, sums: &[u64], shown: Vec<u8>) {
        self.story.steps.push(step);
        for i in 0..picks.len() {
            self.story.hashes.push(picks[i].pick.ctilde);
        }
        self.picks.append(&mut picks);
        self.story.numbers.extend_from_slice(sums);
        self.story.shown = shown;
    }
}

/// The len bytes from byte at on of the answer of each holder.
fn cut(got: &Got, all: &[usize], at: usize, len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for j in 0..all.len() {
        out.push(bytes(got, all[j])[at..][..len].to_vec());
    }
    out
}

/// Adds weight times the values to lane s.
fn add_lane(z: &mut [u32], lanes: usize, s: usize, weight: u32, values: &[u32]) {
    for t in 0..(PLACES[0] - s).div_ceil(lanes) {
        z[lanes * t + s] = ring::add(z[lanes * t + s], ring::mul(weight, values[t]));
    }
}

fn add_masks(sums: &mut [u64], terms: &[Six]) {
    for i in 0..sums.len() {
        sums[i] = large::add(sums[i], terms[i].0[0]);
    }
}

/// Whether a list holds this set.
fn has_set(all: &[Set], set: Set) -> bool {
    let mut out = false;
    for i in 0..all.len() {
        out |= all[i] == set;
    }
    out
}

/// Whether a list holds this name.
fn has_name(all: &[Name], name: &Name) -> bool {
    let mut out = false;
    for i in 0..all.len() {
        out |= all[i] == *name;
    }
    out
}

/// The names that are not taken.
fn without(all: &[Name], taken: &[Name]) -> Vec<Name> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        if !has_name(taken, &all[i]) {
            out.push(all[i]);
        }
    }
    out
}

/// Puts names before those of a list.
fn put_first(free: &mut Vec<Name>, mut names: Vec<Name>) {
    names.extend_from_slice(free);
    *free = names;
}

/// The first count attempts with their kits.
fn pairs(attempts: &[Name], kits: &[Name], count: usize) -> Vec<(Name, Name)> {
    let mut out = Vec::new();
    for i in 0..count {
        out.push((attempts[i], kits[i]));
    }
    out
}

/// count signers that have sent nothing.
fn silent(count: usize) -> Vec<Signer> {
    let mut out = Vec::new();
    for _ in 0..count {
        out.push(Signer::new());
    }
    out
}

/// A story with d_a and the kit of each position.
type Told = (Story, Vec<(Digest, Name)>);

/// Whether the next body opens.
fn refused(end: &End) -> bool {
    matches!(end, End::Refused)
}

/// A list with the body of its first part.
type Begun = (Box<Run>, Vec<u8>);

/// How the bodies of a message end.
enum End {
    Refused,
    Missed,
    Passed,
}

impl Coordinator {
    /// A list on the preparers that are left of free attempt number i, unless they are too few or were tried.
    fn try_at(&mut self, mu: &Digest, i: usize, tried: &mut Vec<Set>) -> Option<Begun> {
        let among = self.left(&self.free[0][i]);
        if has_set(tried, among) || (among.count_ones() as usize) < self.group.profile.t {
            return None;
        }
        tried.push(among);
        let signers = self.pick(among);
        self.start(mu, signers)
    }

    /// Starts a list on the oldest items that T active preparers hold.
    pub(super) fn list(&mut self, mu: &Digest) -> Turn {
        let (mut tried, mut found) = (Vec::new(), None);
        for i in 0..self.free[0].len() {
            if found.is_none() {
                found = self.try_at(mu, i, &mut tried);
            }
        }
        let Some((run, entry)) = found else { return Turn::Empty };
        let signers = run.story.signers;
        self.send(Job::List(run), signers, letter::LIST, &[entry])
    }

    /// Writes a position into the story and appends its d_a. False unless its items are kept.
    fn enter(&self, (a, k): (Name, Name), story: &mut Story, digests: &mut Vec<(Digest, Name)>) -> bool {
        let Some(x) = self.stored(&a) else { return false };
        let Some(y) = self.stored(&k) else { return false };
        let Some(kept) = &x.attempts[a.index] else { return false };
        let attempt = (story.source(&x.source), a.index);
        let kit = (story.source(&y.source), k.index);
        story.positions.push(Position { attempt, kit, shown: kept.shown.clone(), told: y.kits[k.index] });
        digests.push((kept.d, k));
        true
    }

    /// The same for all positions, up to the first one that fails.
    fn enter_all(
        &self,
        positions: &[(Name, Name)],
        story: &mut Story,
        digests: &mut Vec<(Digest, Name)>,
    ) -> bool {
        let mut good = true;
        for i in 0..positions.len() {
            good = good && self.enter(positions[i], story, digests);
        }
        good
    }

    /// The story of a list on these items, with d_a and the kit of each position, if all are kept.
    fn story(&self, signers: Set, coin: &Name, positions: &[(Name, Name)]) -> Option<Told> {
        let (mut story, mut digests) = (Story::new(signers), Vec::new());
        story.coin = (story.source(&self.stored(coin)?.source), coin.index);
        if self.enter_all(positions, &mut story, &mut digests) { Some((story, digests)) } else { None }
    }

    /// A list for these signers, with the body of its first part, if enough items are free.
    pub(super) fn start(&mut self, mu: &Digest, signers: Set) -> Option<Begun> {
        let (attempts, kits, coins) =
            (self.usable(0, signers), self.usable(1, signers), self.usable(2, signers));
        let count = self.schedule.length.min(attempts.len()).min(kits.len());
        if count < self.schedule.least || coins.is_empty() {
            return None;
        }
        let (coin, positions) = (coins[0], pairs(&attempts, &kits, count));
        let (mut story, digests) = self.story(signers, &coin, &positions)?;
        self.free[0] = without(&self.free[0], &attempts[..count]);
        self.free[1] = without(&self.free[1], &kits[..count]);
        self.free[2] = without(&self.free[2], &coins[..1]);
        story.first = view::list(&self.group, signers, mu, &coin, &digests);
        let entry = list_entry(&self.group.profile, signers, &coin, &positions);
        let (mu, picks, signers, e) = (*mu, Vec::new(), silent(self.group.profile.t), Vec::new());
        let run =
            Run { story, mu, coin, positions, digests, picks, signers, missed: 0, shown: None, cut: 0, e };
        self.counts.lists += 1;
        Some((Box::new(run), entry[1..].to_vec()))
    }

    /// Frees the attempts from position keep on with their unmasked kits, and spends all other items of the list, from
    /// the last position down.
    pub(super) fn end(&mut self, run: &Run, keep: usize) {
        let (count, mut attempts, mut kits) = (run.positions.len(), Vec::new(), Vec::new());
        for i in keep..count {
            attempts.push(run.positions[i].0);
            if i >= run.picks.len() {
                kits.push(run.positions[i].1);
            }
        }
        put_first(&mut self.free[0], attempts);
        put_first(&mut self.free[1], kits);
        for k in 0..count {
            self.spend_at(run, count - 1 - k, keep);
        }
        self.spend(2, &run.coin);
    }

    /// Spends the items of position i that do not stay free.
    fn spend_at(&mut self, run: &Run, i: usize, keep: usize) {
        if i < keep {
            self.spend(0, &run.positions[i].0);
        }
        if i < keep || i < run.picks.len() {
            self.spend(1, &run.positions[i].1);
        }
    }

    /// Owes the signers the part that erases the list.
    pub(super) fn erase(&mut self, run: &Run) {
        self.owe(run.story.signers, letter::DISMISS, &body(&run.coin, &[], &[], &[]));
    }

    /// Lets the signers erase a list that has ended, takes the events and goes on.
    pub(super) fn dismiss(&mut self, run: &Run, blame: Blame) -> Turn {
        self.erase(run);
        self.settle(Blame { named: blame.named | run.cut, late: blame.late });
        self.next()
    }

    /// Moves the chains by the keys of this message, tests their tags and opens bodies in order.
    fn open(&mut self, run: &mut Run, got: &Got, at: usize) -> End {
        let (p, d, from, mut end) = (self.group.profile, run.story.d(), run.opened(), End::Refused);
        let each = 2 * TAG + view::body_bytes(&p);
        run.chains(p.f, got, at);
        if run.missed != 0 {
            return End::Missed;
        }
        for i in from..run.story.numbers.len() {
            if refused(&end) {
                self.counts.tested += 1;
                end = run.position(&p, (&d, i), got, at + TAG + each * (i - from));
            }
        }
        end
    }

    /// The signature from mu + c s_1 at all places, if the format holds and Verify accepts.
    pub(super) fn signature(&self, run: &Run, values: &[u32]) -> Option<Vec<u8>> {
        let (mut sum, mut high, mut out) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; MlDsa65.sig_len()]);
        let picked = &run.picks[run.opened() - 1];
        for i in 0..PLACES[0] {
            sum[i / 256][i % 256] = ring::add(ring::add(values[i], run.e[i]), picked.shift[i]);
        }
        for i in 0..PLACES[1] {
            high[i / 256][i % 256] = picked.pick.w1[i] as u32;
        }
        let good = self.verifier.assemble(&picked.pick.ctilde, &sum, &high, &mut out);
        if good && self.verifier.verify_mu(&run.mu, &out) { Some(out) } else { None }
    }

    /// The sum e of an attempt.
    fn sum_of(&self, name: &Name, run: &mut Run) {
        if let Some(kept) = self.attempt(name) {
            run.e = kept.e.clone();
        }
    }

    /// The signature from the points of all signers.
    fn signed_by(&self, run: &Run) -> Option<Vec<u8>> {
        self.signature(run, &run.values(&self.group.profile)?)
    }

    /// After a pass that gives no signature.
    fn refuse(&mut self, run: Box<Run>, keep: usize) -> Turn {
        let n = self.group.profile.n;
        self.counts.refused += 1;
        // A Spend would close the list before the showing has freed its items, so it waits.
        let before = core::mem::replace(&mut self.owed, vec![Vec::new(); n]);
        self.end(&run, keep);
        let after = core::mem::replace(&mut self.owed, before);
        let out = self.lanes(run);
        for j in 0..n {
            self.owed[j].extend_from_slice(&after[j]);
        }
        out
    }

    /// Owes each signer the showing of its accept key.
    fn show(&mut self, run: &Run, at: usize) {
        let all = members(run.story.signers);
        for j in 0..all.len() {
            self.owe(1 << all[j], letter::SHOW, &body(&run.coin, &[at as u8], &run.signers[j].accept, &[]));
        }
    }

    /// After a pass: the signature, or (Z1).
    fn passed(&mut self, mut run: Box<Run>) -> Turn {
        let at = run.opened() - 1;
        let name = run.positions[at].0;
        self.sum_of(&name, &mut run);
        self.counts.passed += 1;
        let Some(signature) = self.signed_by(&run) else { return self.refuse(run, at + 1) };
        self.show(&run, at);
        self.erase(&run);
        self.end(&run, at + 1);
        self.task = None;
        Turn::Signed(signature, self.rest())
    }

    /// Runs Pick at position i.
    fn pick_at(&self, run: &Run, shown: &[u8], i: usize) -> Option<view::Picked> {
        let kept = self.attempt(&run.positions[i].0)?;
        view::picked((&self.group, &self.table), (&run.mu, shown, &run.story.first), i, &kept.w)
    }

    /// The same at the next count positions, with what the digest reads of the challenges.
    fn picks(&self, run: &Run, shown: &[u8], count: usize) -> (Vec<view::Picked>, Vec<u8>) {
        let (mut picks, mut challenges) = (Vec::new(), Vec::with_capacity(52 * count));
        for i in run.picks.len()..run.picks.len() + count {
            if let Some(x) = self.pick_at(run, shown, i) {
                view::challenge(&x.pick, &mut challenges);
                picks.push(x);
            }
        }
        (picks, challenges)
    }

    /// Replies, and names the next positions. A list that has no more ends.
    fn go_on(&mut self, mut run: Box<Run>, masks: usize) -> Turn {
        let (all, named, sums) = (run.positions.len(), run.picks.len(), run.numbers(masks));
        let reply = run.reply(&sums);
        if run.opened() == all {
            self.end(&run, all);
            return self.dismiss(&run, Blame::default());
        }
        let shown = if run.story.steps.is_empty() { reply.clone() } else { run.story.shown.clone() };
        let count = if masks > 0 { self.schedule.ahead } else { self.schedule.width }.min(all - named);
        let (picks, challenges) = self.picks(&run, &shown, count);
        if picks.len() != count {
            return self.dispute(run);
        }
        let d = view::step(&run.story.d(), count, &challenges, &reply);
        run.note(Step { d, masked: count, released: masks }, picks, &sums, shown);
        let (to, next) = (run.story.signers, body(&run.coin, &[count as u8], &reply, &[]));
        self.send(Job::List(run), to, letter::NEXT, &[next])
    }

    /// Takes the answers to List or to a step.
    pub(super) fn step(&mut self, mut run: Box<Run>, got: &Got) -> Turn {
        let at = match run.read(&self.group.profile, got) {
            Ok(at) => at,
            Err(blame) => {
                self.end(&run, run.positions.len());
                return self.dismiss(&run, blame);
            }
        };
        let (masks, bodies) = run.last();
        self.counts.masked += masks as u64;
        self.counts.bodies += bodies as u64;
        let end = if bodies > 0 { self.open(&mut run, got, at) } else { End::Refused };
        match end {
            End::Passed => self.passed(run),
            End::Missed => self.dispute(run),
            End::Refused => self.go_on(run, masks),
        }
    }
}
