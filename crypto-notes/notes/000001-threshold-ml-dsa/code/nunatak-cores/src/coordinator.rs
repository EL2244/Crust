//! The coordinator for one set of signers and preparers. It holds no secret.
use crate::Abort;
use crate::batch::Watch;
use crate::items::Name;
use crate::items::Order;
use crate::items::Seen;
use crate::key::Group;
use crate::party::APPROVED;
use crate::party::CLOSE;
use crate::party::MOST_DROPPED;
use crate::party::MOST_ENTRIES;
use crate::party::NEXT;
use crate::party::REPLY;
use crate::party::START;
use crate::party::has_room;
use crate::pool::State;
use crate::profile::MOST_ATTEMPTS;
use crate::profile::NONCE;
use crate::profile::Roles;
use crate::view::Limits;
use crate::view::View;
use mldsa::PublicKey;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq::F;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::wire;

/// The most attempts that one message closes. This leaves room for four more entries.
const MOST_CLOSED: usize = MOST_ENTRIES - 4;

struct Known {
    name: Name,
    rid: Digest,
    part: usize,
    g: Vec<u8>,
    state: State,
}

struct Ready {
    batch: Digest,
    k: usize,
    names: Vec<Name>,
    difference: Vec<u32>,
}

/// An attempt in flight, with the reply to its last step once it is in. The common part is empty until then.
struct Live {
    of: Ready,
    view: View,
    sent: usize,
    common: Vec<u8>,
    private: Vec<Vec<u8>>,
    g: Vec<u8>,
}

struct Work {
    watch: Option<Watch>,
    order: Order,
    rid: Digest,
}

/// Counts of what signing has used.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Attempts whose top was asked for.
    pub started: u64,
    /// Attempts whose first block was asked for.
    pub tried: u64,
    /// Blocks that opened.
    pub blocks: u64,
    /// Nonces that opened.
    pub nonces: u64,
    /// Releases.
    pub released: u64,
    /// Void attempts.
    pub void: u64,
}

/// What follows a round of signing.
pub enum Turn {
    /// A message for each signer.
    Send(Vec<Vec<u8>>),
    /// A message for all approvers, whose answers go to approved.
    Ask(Vec<u8>),
    /// The signature.
    Signed(Vec<u8>),
    /// No attempt is ready. After a batch, resume goes on.
    Empty,
}

/// The coordinator's state.
pub struct Coordinator {
    group: Group,
    key: PublicKey,
    terms: Terms,
    setup: Digest,
    limits: Limits,
    roles: Roles,
    items: Vec<Known>,
    /// Items that helpers may still hold, and items that signers may still hold too.
    spent: Vec<Name>,
    dropped: Vec<Name>,
    /// How many of each the last call for salts listed.
    asked: (usize, usize),
    /// The batch that ended last, with the items that it names, until the next call for salts.
    ended: Option<(Digest, Vec<Name>)>,
    ready: Vec<Ready>,
    work: Option<Work>,
    mu: Option<[u8; 64]>,
    current: Option<Box<Live>>,
    ahead: Option<Box<Live>>,
    /// Whether the last message started the attempt ahead.
    ahead_due: bool,
    /// The attempts that the signers have still to close.
    closing: Vec<(Digest, usize)>,
    /// The approvers that requests name.
    approvers: Set,
    /// The batch that is approved for this message, and the MACs that are still to be sent, signer by signer.
    approved: Option<Digest>,
    macs: Vec<Vec<u8>>,
    /// Whether the next attempt starts one round ahead.
    pub look_ahead: bool,
    /// What signing has used so far.
    pub counts: Counts,
}

fn head(out: &mut Vec<u8>, kind: u8, batch: &Digest, k: usize) {
    out.push(kind);
    out.extend_from_slice(&batch[..8]);
    out.push(k as u8);
}

/// The first names of a list, in ten bytes each.
fn listed(names: &[Name], most: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..if names.len() < most { names.len() } else { most } {
        out.extend_from_slice(&names[i].batch[..8]);
        out.extend_from_slice(&(names[i].index as u16).to_le_bytes());
    }
    out
}

/// Whether there are count messages of len bytes each.
fn sized(messages: &[Vec<u8>], count: usize, len: usize) -> bool {
    let mut good = messages.len() == count;
    for i in 0..messages.len() {
        good &= messages[i].len() == len;
    }
    good
}

fn lists(batches: &[Digest], batch: &Digest) -> bool {
    let mut out = false;
    for b in 0..batches.len() {
        out |= batches[b] == *batch;
    }
    out
}

/// Locks the first free item of each part for one attempt, and lists its batch.
fn carry(items: &mut [Known], batches: &mut Vec<Digest>, parts: usize) -> Vec<Option<Name>> {
    let mut names = vec![None; parts];
    for i in 0..items.len() {
        let (name, part, free) = (items[i].name, items[i].part, items[i].state == State::Free);
        let listed = lists(batches, &name.batch);
        if free && names[part].is_none() && (listed || batches.len() < 255) {
            if !listed {
                batches.push(name.batch);
            }
            names[part] = Some(name);
            items[i].state = State::Locked;
        }
    }
    names
}

/// Whether an item comes from this batch.
fn made_in(items: &[Known], batch: &Digest) -> bool {
    let mut out = false;
    for i in 0..items.len() {
        out |= items[i].name.batch == *batch;
    }
    out
}

/// Whether a ready attempt comes from this batch.
fn ready_in(ready: &[Ready], batch: &Digest) -> bool {
    let mut out = false;
    for i in 0..ready.len() {
        out |= ready[i].batch == *batch;
    }
    out
}

/// Whether an attempt in flight comes from this batch.
fn flies_in(live: &Option<Box<Live>>, batch: &Digest) -> bool {
    match live {
        Some(live) => live.of.batch == *batch,
        None => false,
    }
}

/// The place of an item.
fn find(items: &[Known], name: &Name) -> Option<usize> {
    let mut out = None;
    for i in 0..items.len() {
        if items[i].name == *name {
            out = Some(i);
        }
    }
    out
}

/// Writes the name of the batch of a carried item at its place in the list, and appends g of a nonce.
fn recall(
    items: &[Known],
    name: &Option<Name>,
    part: usize,
    batches: &[Digest],
    rids: &mut [Digest],
    g: &mut Vec<Vec<u8>>,
) {
    if let Some(name) = name
        && let Some(at) = find(items, name)
    {
        for b in 0..batches.len() {
            if batches[b] == name.batch {
                rids[b] = items[at].rid;
            }
        }
        if part == 0 {
            g.push(items[at].g.clone());
        }
    }
}

/// The names of the listed batches, and g of the carried nonces.
fn held(items: &[Known], order: &Order) -> (Vec<Digest>, Vec<Vec<u8>>) {
    let (batches, mut g) = (order.batches(), Vec::new());
    let mut rids = batches.clone();
    for k in 0..order.attempts.len() {
        for part in 0..order.attempts[k].len() {
            recall(items, &order.attempts[k][part], part, &batches, &mut rids, &mut g);
        }
    }
    (rids, g)
}

/// The attempts of an order, which carry each free item that they can. One byte counts the listed batches.
fn carried(items: &mut [Known], attempts: usize, parts: usize) -> Vec<Vec<Option<Name>>> {
    let (mut out, mut batches) = (Vec::new(), Vec::new());
    for _ in 0..attempts {
        out.push(carry(items, &mut batches, parts));
    }
    out
}

/// Salts of 64 bytes each.
fn digests(salts: &[Vec<u8>]) -> Vec<Digest> {
    let mut out = vec![[0; 64]; salts.len()];
    for i in 0..salts.len() {
        out[i].copy_from_slice(&salts[i]);
    }
    out
}

/// Takes g of the new nonce with this index, if there is one.
fn rounding(seen: &mut [(usize, Vec<u8>)], index: usize) -> Vec<u8> {
    let mut g = Vec::new();
    for i in 0..seen.len() {
        if seen[i].0 == index {
            g = core::mem::take(&mut seen[i].1);
        }
    }
    g
}

/// Takes an item out, if it is known, and lists its name.
fn remove(items: &mut Vec<Known>, name: &Name, list: &mut Vec<Name>) {
    if let Some(at) = find(items, name) {
        list.push(items.swap_remove(at).name);
    }
}

fn remove_all(items: &mut Vec<Known>, names: &[Name], list: &mut Vec<Name>) {
    for i in 0..names.len() {
        remove(items, &names[i], list);
    }
}

/// Lists the names under which no item is known.
fn list_unknown(items: &[Known], names: &[Name], list: &mut Vec<Name>) {
    for i in 0..names.len() {
        if find(items, &names[i]).is_none() {
            list.push(names[i]);
        }
    }
}

/// Whether an attempt in flight waits for the answers to its last step.
fn waits(live: &Option<Box<Live>>) -> bool {
    match live {
        Some(live) => live.common.is_empty(),
        None => false,
    }
}

/// Takes the locked items out, and lists their names.
fn remove_locked(items: &mut Vec<Known>, list: &mut Vec<Name>) {
    let mut at = 0;
    while at < items.len() {
        if items[at].state == State::Locked {
            list.push(items.swap_remove(at).name);
        } else {
            at += 1;
        }
    }
}

/// Takes all items out, the last one first, and lists their names.
fn forget(items: &mut Vec<Known>, list: &mut Vec<Name>) {
    while let Some(item) = items.pop() {
        list.push(item.name);
    }
}

/// Holds a part of attempt k, and binds it. Of a void attempt the blocks are spent and the nonce is free.
fn hold(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    work: &Work,
    seen: &mut Seen,
    k: usize,
    part: usize,
) -> Name {
    let (parts, void, old) = (work.order.attempts[k].len(), seen.attempts[k].0, work.order.attempts[k][part]);
    let name = old.unwrap_or(Name { batch: seen.digest, index: k * parts + part });
    if old.is_none() {
        let g = rounding(&mut seen.g, name.index);
        items.push(Known { name, rid: work.rid, part, g, state: State::Free });
    }
    if void && part > 0 {
        remove(items, &name, spent);
    } else if let Some(at) = find(items, &name) {
        items[at].state = if void { State::Free } else { State::Bound(seen.digest, k) };
    }
    name
}

/// Holds all parts of attempt k, and gives their names.
fn hold_parts(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    work: &Work,
    seen: &mut Seen,
    k: usize,
) -> Vec<Name> {
    let mut names = Vec::new();
    for part in 0..work.order.attempts[k].len() {
        names.push(hold(items, spent, work, seen, k, part));
    }
    names
}

/// Holds all items of a batch that passed. It gives their names, and the attempts that are not void.
fn hold_all(
    items: &mut Vec<Known>,
    spent: &mut Vec<Name>,
    work: &Work,
    seen: &mut Seen,
) -> (Vec<Name>, Vec<Ready>) {
    let (mut all, mut new) = (Vec::new(), Vec::new());
    for k in 0..work.order.attempts.len() {
        let names = hold_parts(items, spent, work, seen, k);
        all.extend_from_slice(&names);
        if !seen.attempts[k].0 {
            let difference = core::mem::take(&mut seen.attempts[k].1);
            new.push(Ready { batch: seen.digest, k, names, difference });
        }
    }
    (all, new)
}

/// Moves all entries to the end of another list, the last one first.
fn pour<T>(from: &mut Vec<T>, to: &mut Vec<T>) {
    while let Some(entry) = from.pop() {
        to.push(entry);
    }
}

/// Takes out up to count entries, the last one first.
fn last<T>(list: &mut Vec<T>, count: usize) -> Vec<T> {
    let mut out = Vec::new();
    while out.len() < count
        && let Some(entry) = list.pop()
    {
        out.push(entry);
    }
    out
}

/// Takes out the entries from a place on, the last one first.
fn above<T>(list: &mut Vec<T>, at: usize) -> Vec<T> {
    let mut out = Vec::new();
    while list.len() > at
        && let Some(entry) = list.pop()
    {
        out.push(entry);
    }
    out
}

/// Takes all attempts out, and gives those of other batches, the last one first.
fn others(ready: &mut Vec<Ready>, batch: &Digest) -> Vec<Ready> {
    let mut kept = Vec::new();
    while let Some(next) = ready.pop() {
        if next.batch != *batch {
            kept.push(next);
        }
    }
    kept
}

/// Frees the items that are bound to an attempt.
fn free(items: &mut [Known], batch: &Digest, k: usize) {
    for i in 0..items.len() {
        if items[i].state == State::Bound(*batch, k) {
            items[i].state = State::Free;
        }
    }
}

/// The sum of the answers from byte at on, bit by bit.
fn xor(answers: &[Vec<u8>], at: usize, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    for j in 0..answers.len() {
        for i in 0..len {
            out[i] ^= answers[j][at + i];
        }
    }
    out
}

/// Adds count residues from their bytes.
fn add_residues(sums: &mut [u32], b: &[u8]) -> Result<(), Abort> {
    let part = wire::take_residues(b, sums.len())?;
    for l in 0..sums.len() {
        sums[l] = ring::add(sums[l], part[l]);
    }
    Ok(())
}

/// The sum of the residues in all answers from byte at on.
fn sum(answers: &[Vec<u8>], at: usize, count: usize) -> Result<Vec<u32>, Abort> {
    let (mut sums, mut good) = (vec![0; count], true);
    for j in 0..answers.len() {
        good &= add_residues(&mut sums, &answers[j][at..at + wire::bytes(count, 23)]).is_ok();
    }
    if good { Ok(sums) } else { Err(Abort::Malformed) }
}

/// Adds values of this many bits from their bytes, modulo the power of two.
fn add_values(sums: &mut [u32], b: &[u8], bits: usize) -> Result<(), Abort> {
    let part = wire::take_values(b, sums.len(), bits)?;
    for l in 0..sums.len() {
        sums[l] = (sums[l] + part[l]) & ((1 << bits) - 1);
    }
    Ok(())
}

/// The sum of all releases.
fn released(answers: &[Vec<u8>], bits: Option<usize>) -> Result<Vec<u32>, Abort> {
    let Some(bits) = bits else { return sum(answers, 0, NONCE) };
    let (mut sums, mut good) = (vec![0; NONCE], true);
    for j in 0..answers.len() {
        good &= add_values(&mut sums, &answers[j], bits).is_ok();
    }
    if good { Ok(sums) } else { Err(Abort::Malformed) }
}

/// Adds a term of the two tags from its bytes.
fn add_tags(sums: &mut [(F, K)], v: usize, part: &[u8]) -> Result<(), Abort> {
    sums[v] = (sums[v].0.plus(&wire::take_f(&part[..32])?), sums[v].1.plus(&K::decode(&part[32..])));
    Ok(())
}

/// The two private sums for each signer, from the terms in all answers from byte at on.
fn tags(answers: &[Vec<u8>], at: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let t = answers.len();
    let (mut sums, mut good, mut out) = (vec![(F::ZERO, K::ZERO); t], true, vec![Vec::new(); t]);
    for j in 0..t {
        for o in 0..t - 1 {
            let v = if o < j { o } else { o + 1 };
            good &= add_tags(&mut sums, v, &answers[j][at + 64 * o..]).is_ok();
        }
    }
    for v in 0..t {
        wire::put_f(&mut out[v], &sums[v].0);
        sums[v].1.encode(&mut out[v]);
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// Appends one entry to the message for each signer.
fn heads(out: &mut [Vec<u8>], kind: u8, batch: &Digest, k: usize) {
    for i in 0..out.len() {
        head(&mut out[i], kind, batch, k);
    }
}

/// Counts the item of the step that is asked for as spent, and keeps its g.
fn spend(items: &mut Vec<Known>, spent: &mut Vec<Name>, live: &mut Live, stages: usize) {
    if let Some(at) = find(items, &live.of.names[live.sent % (stages + 1)]) {
        let item = items.swap_remove(at);
        spent.push(item.name);
        live.g = item.g;
    }
}

/// The MACs in the answers of the approvers, signer by signer.
fn by_signer(answers: &[Vec<u8>], t: usize) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new(); t];
    for i in 0..t * answers.len() {
        out[i % t].extend_from_slice(&answers[i / t][32 * (i % t)..][..32]);
    }
    out
}

/// Appends the entries that bring the MACs.
fn approvals(out: &mut [Vec<u8>], macs: &[Vec<u8>], batch: &Digest, k: usize) {
    for i in 0..macs.len() {
        head(&mut out[i], APPROVED, batch, k);
        out[i].extend_from_slice(&macs[i]);
    }
}

/// Appends the entries that close attempts.
fn closes(out: &mut [Vec<u8>], closing: &[(Digest, usize)]) {
    for i in 0..closing.len() {
        heads(out, CLOSE, &closing[i].0, closing[i].1);
    }
}

/// Appends the reply to the last step, and the call for the next one.
fn replies(out: &mut [Vec<u8>], live: &Live) {
    for i in 0..out.len() {
        head(&mut out[i], REPLY, &live.of.batch, live.of.k);
        out[i].extend_from_slice(&live.common);
        if !live.private.is_empty() {
            out[i].extend_from_slice(&live.private[i]);
        }
        head(&mut out[i], NEXT, &live.of.batch, live.of.k);
    }
}

impl Coordinator {
    /// For a key, a set-up with its name, and the parties. Order if they do not fit.
    pub fn new(
        group: &Group,
        terms: &Terms,
        setup: &Digest,
        signers: Set,
        preparers: Set,
        approvers: Set,
    ) -> Result<Coordinator, Abort> {
        let p = &group.profile;
        if !p.valid() || !p.fits(terms) || terms.holders != group.holders || !p.admits(signers, approvers) {
            return Err(Abort::Order);
        }
        let roles = Roles::new(&group.profile, signers, preparers);
        let key = PublicKey::with_matrix(mldsa::Set::MlDsa65, &group.pk, &group.a, &group.tr);
        let (Some(roles), Some(key)) = (roles, key) else { return Err(Abort::Order) };
        Ok(Coordinator {
            group: group.clone(),
            key,
            terms: *terms,
            setup: *setup,
            limits: Limits::new(group),
            roles,
            items: Vec::new(),
            spent: Vec::new(),
            dropped: Vec::new(),
            asked: (0, 0),
            ended: None,
            ready: Vec::new(),
            work: None,
            mu: None,
            current: None,
            ahead: None,
            ahead_due: false,
            closing: Vec::new(),
            approvers,
            approved: None,
            macs: Vec::new(),
            look_ahead: true,
            counts: Counts::default(),
        })
    }

    /// The approvers, to whom Turn::Ask goes.
    pub fn approvers(&self) -> Set {
        self.approvers
    }

    /// The call for salts, for each preparer. Helpers get the list of spent items, and all get the items of a batch
    /// that failed, those that an attempt had spent when it was given up and those that request dropped to make room.
    /// The lists are forgotten once all salts are in.
    pub fn ask(&mut self) -> Vec<Vec<u8>> {
        let (dropped, preparers) = (listed(&self.dropped, MOST_DROPPED / 2), members(self.roles.preparers));
        let mut both = listed(&self.spent, MOST_DROPPED / 2);
        (self.asked, self.ended) = ((both.len() / 10, dropped.len() / 10), None);
        both.extend_from_slice(&dropped);
        let mut out = Vec::new();
        for i in 0..preparers.len() {
            out.push(if (self.roles.signers >> preparers[i]) & 1 == 1 {
                dropped.clone()
            } else {
                both.clone()
            });
        }
        out
    }

    /// The order of the next batch, which carries each free item that it can, and the request.
    fn order(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<(Order, Request), Abort> {
        if self.work.is_some() || attempts == 0 || attempts > MOST_ATTEMPTS {
            return Err(Abort::Order);
        }
        if !sized(salts, self.roles.order.len(), 64) {
            return Err(Abort::Malformed);
        }
        self.spent = self.spent[self.asked.0..].to_vec();
        self.dropped = self.dropped[self.asked.1..].to_vec();
        self.asked = (0, 0);
        if self.mu.is_none() {
            self.close_flights();
        }
        // A dropped item may still hold an attempt, and the last message may have missed a signer.
        let listed = self.spent.len() + 2 * self.dropped.len() + self.closing.len();
        let flights = 2 * (self.current.is_some() as usize) + self.ahead.is_some() as usize;
        let held = self.items.len() + self.ready.len() + listed + flights;
        if !has_room(held, attempts, self.group.profile.stages) {
            // With nothing to sign on, it drops items to make room.
            if self.ready.is_empty() && flights == 0 && self.dropped.is_empty() {
                let mut some = last(&mut self.items, attempts * (2 + self.group.profile.stages));
                forget(&mut some, &mut self.dropped);
            }
            return Err(Abort::Order);
        }
        let attempts = carried(&mut self.items, attempts, 1 + self.group.profile.stages);
        let order = Order { signers: self.roles.signers, approvers: self.approvers, attempts };
        let (kid, setup, preparers, salts) =
            (self.group.kid, self.setup, self.roles.preparers, digests(salts));
        let request = Request { kid, setup, preparers, outsiders: 0, body: order.encode(), salts };
        Ok((order, request))
    }

    /// The request for a batch of this many attempts, from the salts of all preparers. Order if the batch could take
    /// what a preparer may still hold from this coordinator past MOST_HELD. If no attempt is ready or in flight then, and
    /// no dropped name is still to be listed, it drops up to 2 + stages items for each attempt. After the next call for
    /// salts this count has room, unless attempts to close fill it. Then only a smaller count or discard goes on.
    pub fn request(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (order, request) = self.order(attempts, salts)?;
        let (rids, g) = held(&self.items, &order);
        match Watch::new(&self.group, &self.terms, &request, &order, &rids, &g) {
            Ok(watch) => {
                self.work = Some(Work { rid: watch.rid(), watch: Some(watch), order });
                Ok(request.encode())
            }
            Err(why) => {
                self.fail();
                Err(why)
            }
        }
    }

    /// Takes the messages of all preparers. It gives the replies, and whether they are those to Verdict. It then counts
    /// the batch as passed, until the caller reports with fail that a preparer did not pass. An error fails the batch.
    /// Used at a last digest that it knows, which recorded salts and messages give.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some(Work { watch: Some(watch), .. }) = &mut self.work else { return Err(Abort::Order) };
        let replies = match watch.round(messages) {
            Ok(replies) => replies,
            Err(why) => {
                self.fail();
                return Err(why);
            }
        };
        match watch.seen(&self.group) {
            Some(seen) => {
                if self.knows(&seen.digest) {
                    self.fail();
                    return Err(Abort::Used);
                }
                self.pass(seen);
                Ok((replies, true))
            }
            None => Ok((replies, false)),
        }
    }

    /// Whether an item or attempt bears the name of this batch.
    fn knows(&self, batch: &Digest) -> bool {
        let flies = flies_in(&self.current, batch) | flies_in(&self.ahead, batch);
        made_in(&self.items, batch) | ready_in(&self.ready, batch) | flies
    }

    fn pass(&mut self, mut seen: Seen) {
        let Some(work) = self.work.take() else { return };
        let (all, mut new) = hold_all(&mut self.items, &mut self.spent, &work, &mut seen);
        self.counts.void += (work.order.attempts.len() - new.len()) as u64;
        // Attempts start from the end of the list.
        let mut old = core::mem::take(&mut self.ready);
        pour(&mut new, &mut self.ready);
        self.ready.append(&mut old);
        self.ended = Some((seen.digest, all));
    }

    /// Drops all attempts and items of a batch that has ended, and lists those that it has spent too.
    fn take_back(&mut self, batch: &Digest, names: &[Name]) {
        let mut kept = others(&mut self.ready, batch);
        pour(&mut kept, &mut self.ready);
        let ahead = self.ahead.take();
        self.ahead = self.close_of(ahead, batch);
        let current = self.current.take();
        self.current = self.close_of(current, batch);
        list_unknown(&self.items, names, &mut self.dropped);
        remove_all(&mut self.items, names, &mut self.dropped);
    }

    /// Closes an attempt in flight if it belongs to this batch, and else gives it back.
    fn close_of(&mut self, live: Option<Box<Live>>, batch: &Digest) -> Option<Box<Live>> {
        let live = live?;
        if live.of.batch == *batch {
            self.close(&live);
            None
        } else {
            Some(live)
        }
    }

    /// Counts the batch in work as failed, which drops the items that it carried. After the replies to Verdict, and
    /// before the next call of ask, it takes the pass back, and drops all items and attempts of the batch. A signing
    /// whose attempt it drops goes on with resume.
    pub fn fail(&mut self) {
        self.work = None;
        self.unapprove();
        if let Some((batch, names)) = self.ended.take() {
            self.take_back(&batch, &names);
        }
        remove_locked(&mut self.items, &mut self.dropped);
    }

    /// Forgets all items and attempts, as after a refusal that it cannot place.
    pub fn discard(&mut self) {
        forget(&mut self.items, &mut self.spent);
        (self.work, self.current, self.ahead, self.mu, self.ended) = (None, None, None, None, None);
        self.ready.clear();
        self.closing.clear();
        self.unapprove();
    }

    /// The approvers are asked again before the next attempt starts.
    fn unapprove(&mut self) {
        self.approved = None;
        self.macs.clear();
    }

    fn close(&mut self, live: &Live) {
        free(&mut self.items, &live.of.batch, live.of.k);
        self.closing.push((live.of.batch, live.of.k));
    }

    /// Closes an attempt, and lists what it has spent toward the signers too, since one may have missed the message.
    fn give_up(&mut self, live: &Live) {
        list_unknown(&self.items, &live.of.names, &mut self.dropped);
        self.close(live);
    }

    fn close_flights(&mut self) {
        if let Some(live) = self.current.take() {
            self.give_up(&live);
        }
        if let Some(live) = self.ahead.take() {
            self.close(&live);
        }
    }

    /// Begins on a message, which the signers' callers approve. Malformed for a context above 255 bytes.
    pub fn begin(&mut self, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let Some(mu) = mldsa::hash::mu(&self.group.tr, ctx, message) else { return Err(Abort::Malformed) };
        self.close_flights();
        self.mu = Some(mu);
        self.unapprove();
        self.go_on()
    }

    /// The batch of the next attempt, if its approvers are still to be asked.
    fn unapproved(&self) -> Option<Digest> {
        if self.approvers == 0 || self.ready.is_empty() {
            return None;
        }
        let next = Some(self.ready[self.ready.len() - 1].batch);
        if self.approved == next { None } else { next }
    }

    /// Takes the answers of all approvers.
    pub fn approved(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let t = self.group.profile.t();
        if !sized(answers, self.approvers.count_ones() as usize, 32 * t) {
            return Err(Abort::Malformed);
        }
        (self.approved, self.macs) = (self.unapproved(), by_signer(answers, t));
        self.resume()
    }

    fn start(&mut self, mu: &[u8; 64], out: &mut [Vec<u8>]) -> Option<Box<Live>> {
        if self.unapproved().is_some() {
            return None;
        }
        let (of, macs) = (self.ready.pop()?, core::mem::take(&mut self.macs));
        approvals(out, &macs, &of.batch, of.k);
        heads(out, START, &of.batch, of.k);
        self.counts.started += 1;
        let view = View::new(&self.limits, &of.difference, mu);
        Some(Box::new(Live { of, view, sent: 0, common: Vec::new(), private: Vec::new(), g: Vec::new() }))
    }

    /// The next message of the signing in progress. If the answers to the last message have not come, it gives up the
    /// attempts in flight, as begin does.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        if waits(&self.current) {
            self.close_flights();
            self.unapprove();
        }
        self.go_on()
    }

    /// The same, when no answer is due.
    fn go_on(&mut self) -> Result<Turn, Abort> {
        let Some(mu) = self.mu else { return Err(Abort::Order) };
        if let Some(live) = self.current.take() {
            return Ok(Turn::Send(self.advance(&mu, live)));
        }
        match self.ahead.take() {
            Some(live) => Ok(Turn::Send(self.advance(&mu, live))),
            None => Ok(self.open(&mu)),
        }
    }

    /// With no attempt in flight, it starts the next one if it can.
    fn open(&mut self, mu: &[u8; 64]) -> Turn {
        if self.ready.is_empty() {
            return Turn::Empty;
        }
        if let Some(batch) = self.unapproved() {
            let mut asked = batch.to_vec();
            asked.extend_from_slice(&self.roles.signers.to_le_bytes());
            return Turn::Ask(asked);
        }
        let mut out = self.closed();
        self.current = self.start(mu, &mut out);
        Turn::Send(out)
    }

    /// A message for each signer, which begins with the entries that close attempts. They stay on the list, which
    /// round and discard shorten.
    fn closed(&mut self) -> Vec<Vec<u8>> {
        let mut out = vec![Vec::new(); self.group.profile.t()];
        let mut told = last(&mut self.closing, MOST_CLOSED);
        closes(&mut out, &told);
        pour(&mut told, &mut self.closing);
        self.ahead_due = false;
        out
    }

    /// Starts the attempt ahead, if there is none.
    fn look(&mut self, mu: &[u8; 64], out: &mut [Vec<u8>]) {
        if self.look_ahead && self.ahead.is_none() {
            self.ahead = self.start(mu, out);
            self.ahead_due = self.ahead.is_some();
        }
    }

    /// Sends the reply to the last step of an attempt, and asks for the next one.
    fn advance(&mut self, mu: &[u8; 64], mut live: Box<Live>) -> Vec<Vec<u8>> {
        let (stages, mut out) = (self.group.profile.stages, self.closed());
        replies(&mut out, &live);
        live.common = Vec::new();
        live.sent += 1;
        self.counts.tried += (live.sent == 1) as u64;
        if live.sent <= stages + 1 {
            spend(&mut self.items, &mut self.spent, &mut live, stages);
            self.look(mu, &mut out);
        }
        self.current = Some(live);
        out
    }

    /// The sums of the parts of all answers from byte at on, for a step before the release.
    fn add(&self, live: &mut Live, answers: &[Vec<u8>], at: usize) -> Result<bool, Abort> {
        let len = self.limits.reply_bytes(live.sent);
        if live.sent == 0 {
            live.common = xor(answers, at, len);
        } else {
            let sums = sum(answers, at, len * 8 / 23)?;
            live.common = Vec::new();
            wire::put_values(&mut live.common, &sums, 23);
        }
        if live.sent > self.group.profile.stages {
            live.private = tags(answers, at + len)?;
        }
        live.view.take(&self.limits, live.sent, &live.common)
    }

    /// The signature that the releases give, if Verify accepts it.
    fn finish(&self, live: &Live, mu: &[u8; 64], answers: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Abort> {
        let sums = released(answers, self.group.profile.release_bits())?;
        let Some(z) = live.view.response(&self.limits, &live.g, &sums) else { return Err(Abort::Test) };
        let (view, mut sig) = (&live.view, vec![0; mldsa::Set::MlDsa65.sig_len()]);
        let made = self.key.assemble_for(&view.c, &view.c_tilde, &z, &view.w1, &mut sig);
        Ok(if made && self.key.verify_mu(mu, &sig) { Some(sig) } else { None })
    }

    /// Takes the answers of all signers. An error closes the attempts that wait for them, and resume or begin may
    /// follow. The approvers are then asked again.
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let mut told = last(&mut self.closing, MOST_CLOSED);
        let kept = self.closing.len();
        let out = self.answered(answers);
        if out.is_err() {
            let mut new = above(&mut self.closing, kept);
            pour(&mut told, &mut self.closing);
            pour(&mut new, &mut self.closing);
        }
        out
    }

    /// The same, once the last entries to close are off the list. The last message held them, but for an attempt ahead
    /// that fail has dropped since, which the next call for salts closes by its items.
    fn answered(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let (Some(mu), Some(mut live)) = (self.mu, self.current.take()) else { return Err(Abort::Order) };
        match self.take(&mut live, &mu, answers) {
            Ok((true, _)) => {
                self.current = Some(live);
                self.go_on()
            }
            Ok((false, Some(sig))) => {
                self.mu = None;
                Ok(Turn::Signed(sig))
            }
            Ok((false, None)) => {
                if live.sent <= self.group.profile.stages + 1 {
                    self.close(&live);
                }
                self.go_on()
            }
            Err(why) => {
                self.refuse(&live);
                Err(why)
            }
        }
    }

    /// Closes the attempts that waited for the answers.
    fn refuse(&mut self, live: &Live) {
        self.give_up(live);
        if self.ahead_due
            && let Some(ahead) = self.ahead.take()
        {
            self.close(&ahead);
        }
        self.unapprove();
    }

    /// Whether the attempt goes on, and the signature if it has given one.
    fn take(
        &mut self,
        live: &mut Live,
        mu: &[u8; 64],
        answers: &[Vec<u8>],
    ) -> Result<(bool, Option<Vec<u8>>), Abort> {
        let (stages, first) = (self.group.profile.stages, self.limits.sent_bytes(live.sent));
        let len = first + self.ahead_due as usize * self.limits.sent_bytes(0);
        if !sized(answers, self.group.profile.t(), len) {
            return Err(Abort::Malformed);
        }
        if live.sent > stages + 1 {
            self.counts.released += 1;
            return Ok((false, self.finish(live, mu, answers)?));
        }
        self.counts.blocks += (0 < live.sent && live.sent <= stages) as u64;
        self.counts.nonces += (live.sent > stages) as u64;
        let passes = self.add(live, answers, 0)?;
        self.take_ahead(answers, first);
        Ok((passes, None))
    }

    /// Takes the answers to the top of the attempt ahead, if the last message asked for them.
    fn take_ahead(&mut self, answers: &[Vec<u8>], at: usize) {
        if self.ahead_due
            && let Some(mut ahead) = self.ahead.take()
        {
            if let Ok(true) = self.add(&mut ahead, answers, at) {
                self.ahead = Some(ahead);
            } else {
                self.close(&ahead);
            }
        }
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// Leaves rules out of the public tests.
    pub fn leave_out(&mut self, rules: u64) {
        self.limits.without = rules;
    }

    /// The request for a batch that a trusted party runs, with its order.
    pub fn request_ideal(&mut self, attempts: usize, salts: &[Vec<u8>]) -> Result<(Vec<u8>, Order), Abort> {
        let (order, request) = self.order(attempts, salts)?;
        let (rids, g) = held(&self.items, &order);
        let rid = request.name(&crate::items::held(&rids, &g));
        self.work = Some(Work { rid, watch: None, order: order.clone() });
        Ok((request.encode(), order))
    }

    /// Ends such a batch.
    pub fn pass_ideal(&mut self, seen: Seen) {
        self.pass(seen);
    }

    /// The attempts that are ready.
    pub fn ready(&self) -> usize {
        self.ready.len()
    }

    /// The name of the attempt in flight.
    pub fn current(&self) -> Option<(Digest, usize, &[Name])> {
        self.current.as_ref().map(|live| (live.of.batch, live.of.k, &live.of.names[..]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::profile::Form;
    use crate::profile::Profile;

    /// Free items of 256 batches would fill 64 attempts, and one of them is left out.
    #[test]
    fn a_request_lists_at_most_255_batches() {
        let p = Profile::row(Form::Exact, 1, 3, 3).unwrap();
        let group = Group::new(&p, &[0; 64], &[0; 64], &[0; 32], &[[0; 256]; 6]).unwrap();
        let terms = Terms { n: 3, f: 1, holders: [0; 64], long: seed_engine::keys::Long::Aes, slots: 1 };
        for batches in [255, 256] {
            let mut c = Coordinator::new(&group, &terms, &[0; 64], 0b110, 0b111, 0).unwrap();
            for i in 0..256 {
                let name = Name { batch: [(i % batches) as u8; 64], index: i };
                c.items.push(Known { name, rid: [0; 64], part: i % 4, g: Vec::new(), state: State::Free });
            }
            let (order, request) = c.order(64, &vec![vec![0; 64]; 3]).unwrap();
            let carried = order.attempts.iter().flatten().flatten().count();
            assert_eq!((order.batches().len(), carried), (255, 511 - batches));
            assert_eq!(Order::decode(&p, &request.body), Ok(order));
        }
    }

    #[test]
    fn lists_and_flights_take_room() {
        let p = Profile::row(Form::Exact, 1, 3, 3).unwrap();
        let group = Group::new(&p, &[0; 64], &[0; 64], &[0; 32], &[[0; 256]; 6]).unwrap();
        let terms = Terms { n: 3, f: 1, holders: [0; 64], long: seed_engine::keys::Long::Aes, slots: 1 };
        for (more, end) in [(0, None), (1, Some(Abort::Order))] {
            let mut c = Coordinator::new(&group, &terms, &[0; 64], 0b110, 0b111, 0).unwrap();
            let names = |count| vec![Name { batch: [1; 64], index: 0 }; count];
            let ready = |k| Ready { batch: [2; 64], k, names: names(4), difference: vec![0; 1536] };
            c.ready = vec![ready(0), ready(1), ready(2)];
            assert!(c.begin(b"", b"m").is_ok());
            c.look(&[0; 64], &mut [Vec::new(), Vec::new()]);
            // One attempt is ready, the current one counts twice, and the batch takes 5.
            c.closing = vec![([3; 64], 0); 7];
            (c.spent, c.dropped) = (names(8192 - 1 - 3 - 5 - 7 - 2 * 2045 + more), names(2045));
            assert_eq!(c.order(1, &vec![vec![0; 64]; 3]).err(), end);
        }
    }

    #[test]
    fn a_batch_is_known_at_each_place_of_a_list() {
        let name = |b| Name { batch: [b; 64], index: 0 };
        let items =
            [1, 2, 3].map(|b| Known { name: name(b), rid: [0; 64], part: 0, g: vec![], state: State::Free });
        let ready = [1, 2, 3].map(|b| Ready { batch: [b; 64], k: 0, names: vec![], difference: vec![] });
        for b in 0..5 {
            assert_eq!([made_in(&items, &[b; 64]), ready_in(&ready, &[b; 64])], [(1..4).contains(&b); 2]);
        }
    }

    /// A value out of range or a false length at each place of each answer, beside the twin with zeros.
    #[test]
    fn a_false_answer_at_any_place_is_refused() {
        let (good, full) = (vec![vec![0u8; 23 + 128]; 3], vec![vec![0u8; 3680]; 3]);
        let run = |a: &[Vec<u8>]| [sum(a, 0, 8).err(), tags(a, 23).err()];
        let release = |a: &[Vec<u8>], bits| released(a, bits).err();
        let short = vec![vec![0u8; 160 * 12]; 3];
        assert!(run(&good) == [None; 2] && sized(&good, 3, 151) && !sized(&good, 2, 151));
        assert_eq!([release(&full, None), release(&short, Some(12))], [None; 2]);
        for j in 0..3 {
            for (at, which) in [(0, 0), (20, 0), (23, 1), (87, 1)] {
                let (mut bad, mut want) = (good.clone(), [None; 2]);
                bad[j][at..at + 3].fill(255);
                want[which] = Some(Abort::Malformed);
                assert_eq!(run(&bad), want);
            }
            let (mut a, mut b, mut c) = (full.clone(), short.clone(), good.clone());
            a[j][..3].fill(255);
            b[j].push(0);
            c[j].pop();
            assert_eq!([release(&a, None), release(&b, Some(12))], [Some(Abort::Malformed); 2]);
            assert!(!sized(&c, 3, 151));
        }
    }

    /// An attempt of another length, or a rounding of another length, at each place of an order.
    #[test]
    fn a_false_attempt_at_any_place_is_refused() {
        let p = Profile::row(Form::Exact, 1, 3, 3).unwrap();
        let group = Group::new(&p, &[0; 64], &[0; 64], &[0; 32], &[[0; 256]; 6]).unwrap();
        let terms = Terms { n: 3, f: 1, holders: [0; 64], long: seed_engine::keys::Long::Aes, slots: 1 };
        let nonce = |index| vec![Some(Name { batch: [1; 64], index }), None, None, None];
        let order = Order { signers: 0b110, approvers: 0, attempts: vec![nonce(0), nonce(4), nonce(8)] };
        let (body, salts) = (order.encode(), vec![[0; 64]; 3]);
        let request = Request { kid: [0; 64], setup: [0; 64], preparers: 0b111, outsiders: 0, body, salts };
        let watch = |o: &Order, g: &[Vec<u8>]| Watch::new(&group, &terms, &request, o, &[[2; 64]], g).err();
        let g = vec![vec![0; NONCE]; 3];
        assert_eq!((watch(&order, &g), watch(&order, &g[..2])), (None, Some(Abort::Used)));
        for k in 0..3 {
            let (mut other, mut short) = (order.clone(), g.clone());
            other.attempts[k].push(None);
            other.attempts[(k + 1) % 3].pop();
            short[k].pop();
            assert_eq!((watch(&other, &g), watch(&order, &short)), (Some(Abort::Order), Some(Abort::Used)));
        }
    }
}
