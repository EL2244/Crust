//! The coordinator: it relays batches, adds Commit, lists free items and opens bodies in order. It holds no secret.
#[cfg(feature = "levers")]
mod levers;

use crate::Abort;
use crate::batch;
use crate::commit;
use crate::fixed::Names;
use crate::garble;
use crate::items::MOST;
use crate::items::Order;
use crate::key::Group;
use crate::party::MOST_ENTRIES;
use crate::profile::Form;
use crate::profile::MOST_POSITIONS;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::stock::begins;
use crate::view;
use crate::view::Name;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use mldsa::verify::PublicKey;
use moulin_core::pick::OffsetTable;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::hash::Digest;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::large::Six;
use seed_engine::name::Request;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::wire;

/// How lists are run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule {
    /// The positions of a Mask that stands alone, or of an Answer.
    pub width: usize,
    /// The positions of a Mask that rides on a Release.
    pub ahead: usize,
    /// The most positions of a list.
    pub length: usize,
    /// The fewest positions of a list.
    pub least: usize,
}

impl Schedule {
    fn fits(&self) -> bool {
        let steps = 0 < self.width && self.width <= MOST_POSITIONS && self.ahead <= MOST_POSITIONS;
        steps && 0 < self.least && self.least <= self.length && self.length <= MOST_POSITIONS
    }
}

/// What the coordinator does next.
pub enum Turn {
    /// A List for each signer, rising. Each needs an approval or an announcement.
    List(Vec<Vec<u8>>),
    /// A Step for each signer.
    #[cfg_attr(feature = "levers", doc = "With the index first, it also carries Respond.")]
    Step(Vec<Vec<u8>>),
    /// The signature.
    Signed(Vec<u8>),
    /// A batch must run first.
    Empty,
}

/// Counts since new.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Lists.
    pub lists: u64,
    /// Masked positions.
    pub masked: u64,
    /// Bodies of one signer.
    pub bodies: u64,
    /// Opened positions.
    pub tested: u64,
    /// Those that passed the test.
    pub passed: u64,
    /// Spent attempts, kits and coins.
    pub spent: [u64; 3],
}

/// What is kept of an attempt.
pub struct Kept {
    /// The sum e.
    pub e: Vec<u32>,
    /// The commitment.
    pub w: Vec<u16>,
    /// d_a.
    pub d: Digest,
    /// Tables, rows and bundles in two rounds.
    pub left: Option<garble::Left>,
}

struct Stored {
    digest: Digest,
    attempts: Vec<Option<Kept>>,
    /// Its items that are not spent.
    open: usize,
}

struct Run {
    coin: Name,
    positions: Vec<(Name, Name)>,
    first: Digest,
    d: Digest,
    shown: Vec<u8>,
    chains: Vec<Digest>,
    picks: Vec<view::Picked>,
    /// The positions that were named before the last step, those that it named, and those that have opened.
    named: usize,
    asked: usize,
    opened: usize,
    /// Whether the key is sealed, and whether chains start on the newest digest.
    #[cfg(feature = "sealed")]
    sealed: (bool, bool),
    /// Whether the index goes first.
    #[cfg(feature = "levers")]
    index: bool,
    /// The zero bytes of a body in such a list.
    #[cfg(feature = "levers")]
    zeros: usize,
    /// The accept keys that Respond has shown.
    #[cfg(feature = "levers")]
    due: Vec<Vec<u8>>,
}

/// The state of the coordinator.
pub struct Coordinator {
    group: Group,
    terms: Terms,
    table: OffsetTable,
    verifier: PublicKey,
    schedule: Schedule,
    /// The counts.
    pub counts: Counts,
    batches: Vec<Stored>,
    free: [Vec<Name>; 3],
    owed: Vec<Vec<u8>>,
    work: Option<(Relay, Order)>,
    turn: usize,
    task: Option<(Set, Digest)>,
    run: Option<Run>,
    /// What the name of a batch hashes beside its request.
    held: Vec<u8>,
    without: u64,
    /// Whether later lists send the index first.
    #[cfg(feature = "levers")]
    index: bool,
}

/// The accept keys of the signers, and the signature if the format holds.
struct Passed {
    keys: Vec<Vec<u8>>,
    signature: Option<Vec<u8>>,
}

/// What the answers of a round give.
enum Read {
    Reply(Vec<u8>),
    Passed(Passed),
    /// The accept keys of a position whose rest is due.
    #[cfg(feature = "levers")]
    Due(Vec<Vec<u8>>),
    /// The signature from the rests, if the format holds.
    #[cfg(feature = "levers")]
    Rest(Option<Vec<u8>>),
}

/// The parts of an answer: the numbers of bodies, masks, keys and keepers, and the bytes before the bodies.
#[derive(Clone, Copy)]
struct Parts {
    bodies: usize,
    masks: usize,
    keys: usize,
    keepers: usize,
    first: usize,
}

/// The coin, and then the items of each position.
fn items(p: &Profile, coin: &Name, positions: &[(Name, Name)]) -> Vec<Name> {
    let mut out = Vec::with_capacity(1 + 2 * positions.len());
    out.push(*coin);
    for i in 0..positions.len() {
        out.push(positions[i].0);
        if p.form == Form::Three {
            out.push(positions[i].1);
        }
    }
    out
}

/// The number of a batch in the list, which takes it if it is new.
fn number(batches: &mut Vec<Digest>, batch: &Digest) -> usize {
    let mut at = 0;
    while at < batches.len() && batches[at] != *batch {
        at += 1;
    }
    if at == batches.len() {
        batches.push(*batch);
    }
    at
}

/// The entry List.
pub fn list_entry(p: &Profile, signers: Set, coin: &Name, positions: &[(Name, Name)]) -> Vec<u8> {
    let (items, mut batches, mut tail, mut out) =
        (items(p, coin, positions), Vec::new(), Vec::new(), Vec::new());
    tail.push(positions.len() as u8);
    for i in 0..items.len() {
        let at = number(&mut batches, &items[i].batch);
        tail.extend_from_slice(&[at as u8, items[i].index as u8, (items[i].index >> 8) as u8]);
    }
    out.push(view::LIST);
    out.extend_from_slice(&signers.to_le_bytes());
    out.push(batches.len() as u8);
    for b in 0..batches.len() {
        out.extend_from_slice(&batches[b][..8]);
    }
    out.extend_from_slice(&tail);
    out
}

/// An entry of another kind: the short name of an item, and what follows it.
pub fn entry(kind: u8, name: &Name, rest: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(kind);
    name.put(8, &mut out);
    append(&mut out, rest, 0);
    out
}

/// Appends the parts from number from on.
fn append(out: &mut Vec<u8>, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        out.extend_from_slice(parts[from]);
        append(out, parts, from + 1);
    }
}

/// Bytes of an entry that shows, closes or spends.
fn entry_bytes(p: &Profile, kind: u8) -> usize {
    if kind == view::SHOW { 12 + view::key_bytes(p) } else { 11 + (kind == view::SPEND) as usize }
}

/// Bytes of the first entries of a run, up to the most that a message holds.
fn ahead(p: &Profile, run: &[u8]) -> usize {
    let (mut at, mut count) = (0, 0);
    while at < run.len() && count < MOST_ENTRIES {
        (at, count) = (at + entry_bytes(p, run[at]), count + 1);
    }
    if at < run.len() { at } else { run.len() }
}

/// The sum of the messages on len bytes from byte at on, over K.
pub fn xor(messages: &[Vec<u8>], at: usize, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    for j in 0..messages.len() {
        for i in 0..len {
            out[i] ^= messages[j][at + i];
        }
    }
    out
}

/// Adds weight times the values to lane s.
fn add_lane(z: &mut [u32], lanes: usize, s: usize, weight: u32, values: &[u32]) {
    for t in 0..(PLACES[0] - s).div_ceil(lanes) {
        z[lanes * t + s] = ring::add(z[lanes * t + s], ring::mul(weight, values[t]));
    }
}

/// Adds the part of signer j, if its point is in range.
fn add_point(p: &Profile, signers: Set, j: usize, point: &[u8], z: &mut [u32]) -> bool {
    let Ok(values) = wire::take_residues(point, p.bundles()) else { return false };
    for s in 0..p.lanes() {
        add_lane(z, p.lanes(), s, fq::lagrange_at(signers, j, s + 1), &values);
    }
    true
}

/// The values at the lanes plus e, from the unlocked points of all signers. None unless the sum is short.
pub fn response(p: &Profile, signers: Set, points: &[Vec<u8>], e: &[u32]) -> Option<Vec<u32>> {
    let (all, mut z, mut good, mut most) = (members(signers), e.to_vec(), true, 0);
    for j in 0..all.len() {
        if good {
            good = add_point(p, signers, all[j], &points[j], &mut z);
        }
    }
    for i in 0..z.len() {
        most = most.max(ring::centre(z[i]).unsigned_abs());
    }
    if good && most < 1 << 21 { Some(z) } else { None }
}

/// Whether there are count messages of len bytes each.
fn sized(messages: &[Vec<u8>], count: usize, len: usize) -> bool {
    let mut good = messages.len() == count;
    for j in 0..messages.len() {
        good &= messages[j].len() == len;
    }
    good
}

/// The len bytes from byte at on of each message.
fn cut(messages: &[Vec<u8>], at: usize, len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(messages.len());
    for j in 0..messages.len() {
        out.push(messages[j][at..at + len].to_vec());
    }
    out
}

/// Bytes of tables, bundles and rows that holder j sends for an attempt.
fn table_bytes(p: &Profile, order: &Order, attempt: usize, j: usize) -> usize {
    if p.form == Form::Three { 0 } else { garble::sent_bytes(p, order.turn, attempt, j) }
}

/// Bytes of both parts of Commit of holder j.
fn commit_bytes(p: &Profile, order: &Order, j: usize) -> [usize; 2] {
    let mut out = [0; 2];
    for a in 0..order.attempts {
        out[0] += commit::sent_bytes(p, a, j);
        out[1] += table_bytes(p, order, a, j);
    }
    out
}

/// Where both parts of each message start, if all lengths fit.
fn starts(p: &Profile, order: &Order, messages: &[Vec<u8>]) -> Option<Vec<[usize; 2]>> {
    if messages.len() != p.n {
        return None;
    }
    let (mut out, mut good) = (Vec::with_capacity(p.n), true);
    for j in 0..p.n {
        let bytes = commit_bytes(p, order, j);
        good &= messages[j].len() == bytes[0] + bytes[1];
        out.push([0, bytes[0]]);
    }
    if good { Some(out) } else { None }
}

/// The next parts of all messages, for this attempt.
fn next_parts(
    p: &Profile,
    (order, attempt): (&Order, usize),
    messages: &[Vec<u8>],
    at: &mut [[usize; 2]],
) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let (mut sums, mut tables) = (Vec::with_capacity(p.n), Vec::with_capacity(p.n));
    for j in 0..p.n {
        let [x, y] = at[j];
        let (first, second) = (commit::sent_bytes(p, attempt, j), table_bytes(p, order, attempt, j));
        sums.push(messages[j][x..x + first].to_vec());
        tables.push(messages[j][y..y + second].to_vec());
        at[j] = [x + first, y + second];
    }
    (sums, tables)
}

/// Adds the parts of an attempt, and appends its commitment.
fn keep(
    group: &Group,
    (name, turn): (&Name, usize),
    (sums, tables): (&[Vec<u8>], &[Vec<u8>]),
    out: &mut Vec<u8>,
) -> Result<Kept, Abort> {
    let (e, w) = commit::add(group, name.index, sums)?;
    let left = left(&group.profile, turn, name.index, tables)?;
    let (mut wide, from) = (Vec::with_capacity(w.len()), out.len());
    for i in 0..w.len() {
        wide.push(w[i] as u32);
    }
    wire::put_values(out, &wide, 14);
    Ok(Kept { e, w, d: view::attempt(name, &out[from..]), left })
}

/// Tables, rows and bundles in two rounds.
fn left(p: &Profile, turn: usize, attempt: usize, tables: &[Vec<u8>]) -> Result<Option<garble::Left>, Abort> {
    if p.form == Form::Three { Ok(None) } else { Ok(Some(garble::keep(p, turn, attempt, tables)?)) }
}

/// All attempts of a batch, up to the first refusal.
fn keep_all(
    group: &Group,
    (digest, order): (&Digest, &Order),
    messages: &[Vec<u8>],
    out: &mut Vec<u8>,
) -> Result<Vec<Option<Kept>>, Abort> {
    let Some(mut at) = starts(&group.profile, order, messages) else { return Err(Abort::Malformed) };
    let (mut attempts, mut refused) = (Vec::new(), None);
    for a in 0..order.attempts {
        if refused.is_none() {
            let (sums, tables) = next_parts(&group.profile, (order, a), messages, &mut at);
            match keep(group, (&Name { batch: *digest, index: a }, order.turn), (&sums, &tables), out) {
                Ok(kept) => attempts.push(Some(kept)),
                Err(why) => refused = Some(why),
            }
        }
    }
    match refused {
        Some(why) => Err(why),
        None => Ok(attempts),
    }
}

/// Appends the names of count items of a batch.
fn name_all(free: &mut Vec<Name>, digest: &Digest, count: usize) {
    for index in 0..count {
        free.push(Name { batch: *digest, index });
    }
}

/// Puts names before those of a list.
fn put_first(free: &mut Vec<Name>, mut names: Vec<Name>) {
    names.extend_from_slice(free);
    *free = names;
}

/// The sum of the terms for the key of a keeper, which start at byte at.
fn keeper_key(answers: &[Vec<u8>], at: usize) -> Result<Six, Abort> {
    let (mut sum, mut good) = (Six::default(), true);
    for j in 0..answers.len() {
        match Six::decode(&answers[j][at..at + Six::BYTES]) {
            Ok(term) => sum = sum.plus(&term),
            Err(_) => good = false,
        }
    }
    if good { Ok(sum) } else { Err(Abort::Malformed) }
}

fn add_terms(sums: &mut [u64], terms: &[u64]) {
    for i in 0..sums.len() {
        sums[i] = large::add(sums[i], terms[i]);
    }
}

/// The sums of the masked numbers, which start at byte at and end the answers.
fn masked(answers: &[Vec<u8>], at: usize, count: usize) -> Result<Vec<u8>, Abort> {
    let (mut sums, mut reply, mut good) = (vec![0; count], Vec::new(), true);
    for j in 0..answers.len() {
        match large::take(&answers[j][at..], count) {
            Ok(terms) => add_terms(&mut sums, &terms),
            Err(_) => good = false,
        }
    }
    wire::put_wide(&mut reply, &sums, 49);
    if good { Ok(reply) } else { Err(Abort::Malformed) }
}

/// The keys of the signers among those of all holders.
fn of_signers(keys: &[Digest], all: &[usize]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(all.len());
    for j in 0..all.len() {
        out.push(keys[all[j]].to_vec());
    }
    out
}

/// The keys of three rounds, one for each signer.
fn sums_of(bodies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(bodies.len());
    for j in 0..bodies.len() {
        out.push(xor(bodies, 32 * j, 32));
    }
    out
}

/// Whether no body has passed and none was refused.
fn waits(found: &Result<Option<Passed>, Abort>) -> bool {
    matches!(found, Ok(None))
}

impl Run {
    /// The parts of the answers to the last step.
    fn parts(&self, p: &Profile) -> Parts {
        let three = p.form == Form::Three;
        let (bodies, masks) = if three { (self.named - self.opened, self.asked) } else { (self.asked, 0) };
        let keys = p.t * (self.opened == 0 && bodies > 0) as usize;
        let keepers = (p.late() + 1) * (three && bodies > 0) as usize;
        Parts { bodies, masks, keys, keepers, first: 32 * keys + Six::BYTES * keepers }
    }

    /// Bytes of an answer.
    fn bytes(&self, p: &Profile) -> usize {
        #[cfg(feature = "levers")]
        if self.cuts() {
            return self.cut_bytes(p);
        }
        let x = self.parts(p);
        if self.shown.is_empty() {
            64
        } else {
            x.first + view::body_bytes(p) * x.bodies + wire::bytes(x.masks, 49)
        }
    }

    /// Starts the chains of count signers.
    fn start(&mut self, all: &[usize], answers: &[Vec<u8>], count: usize, without: u64) {
        for l in 0..count {
            let key = xor(answers, 32 * l, 32 * rule::holds(without, rule::COIN_KEY) as usize);
            #[cfg(not(feature = "sealed"))]
            self.chains.push(view::chain(&self.first, all[l], &key));
            #[cfg(feature = "sealed")]
            self.chains.push(view::chain(if self.sealed.1 { &self.d } else { &self.first }, all[l], &key));
        }
    }

    /// Moves the chain of keeper g.
    fn keeper(&mut self, answers: &[Vec<u8>], g: usize, at: usize, without: u64) -> bool {
        let Ok(sum) = keeper_key(answers, at) else { return false };
        let mut key = Vec::new();
        if rule::holds(without, rule::KEEPER_KEY) {
            sum.encode(&mut key);
        }
        self.chains[g] = view::kept(&self.chains[g], &key);
        true
    }

    /// Moves the chains of all keepers.
    fn keepers(&mut self, answers: &[Vec<u8>], x: &Parts, without: u64) -> bool {
        let mut good = true;
        for g in 0..x.keepers {
            good &= self.keeper(answers, g, 32 * x.keys + Six::BYTES * g, without);
        }
        good
    }

    /// Takes the covers off the bodies of position i.
    fn unwrap(&self, i: usize, bodies: &mut [Vec<u8>]) {
        for j in 0..bodies.len() {
            view::wrap(&self.d, i, &self.chains[j], &mut bodies[j]);
        }
    }

    /// Takes the locks under these keys off the points of position i.
    fn unlock(&self, i: usize, all: &[usize], keys: &[Vec<u8>], points: &mut [Vec<u8>]) {
        for j in 0..points.len() {
            #[cfg(not(feature = "sealed"))]
            view::lock(&self.d, i, all[j], &keys[j], &mut points[j]);
            #[cfg(feature = "sealed")]
            crate::sealed::lock(
                (self.sealed.0, &self.positions[i].1),
                &self.d,
                (i, all[j]),
                &keys[j],
                &mut points[j],
            );
        }
    }

    /// Moves the chains by the reject keys.
    fn reject(&mut self, keys: &[Vec<u8>], without: u64) {
        for j in 0..keys.len() {
            let len = keys[j].len() * rule::holds(without, rule::REJECT_KEY) as usize;
            self.chains[j] = view::rejected(&self.chains[j], &keys[j][..len]);
        }
    }
}

impl Coordinator {
    /// Order unless the profile is valid, the terms fit it and the schedule fits the longest list, and for fixed signers.
    pub fn new(group: &Group, terms: &Terms, schedule: Schedule) -> Result<Coordinator, Abort> {
        if group.profile.fixed() { Err(Abort::Order) } else { Coordinator::of(group, terms, schedule) }
    }

    fn of(group: &Group, terms: &Terms, schedule: Schedule) -> Result<Coordinator, Abort> {
        let Some(verifier) = PublicKey::expand(MlDsa65, &group.pk) else { return Err(Abort::Malformed) };
        if group.profile.firm {
            return Err(Abort::Order);
        }
        if !group.profile.valid() || !group.profile.fits(terms) || !schedule.fits() {
            return Err(Abort::Order);
        }
        Ok(Coordinator {
            group: group.clone(),
            terms: *terms,
            table: view::offsets(group),
            verifier,
            schedule,
            counts: Counts::default(),
            batches: Vec::new(),
            free: [Vec::new(), Vec::new(), Vec::new()],
            owed: vec![Vec::new(); terms.n],
            work: None,
            turn: 0,
            task: None,
            run: None,
            held: Vec::new(),
            without: 0,
            #[cfg(feature = "levers")]
            index: false,
        })
    }

    /// The same for the fixed signers of a move of the key. Order unless the profile serves them. Helpers take part in
    /// batches, and get neither the commitments nor lists.
    pub fn for_signers(
        group: &Group,
        terms: &Terms,
        schedule: Schedule,
        names: &Names,
    ) -> Result<Coordinator, Abort> {
        if !group.profile.valid() || !group.profile.serves(names.signers) {
            return Err(Abort::Order);
        }
        let mut group = group.clone();
        group.profile.signers = names.signers;
        let mut out = Coordinator::of(&group, terms, schedule)?;
        out.held = names.encode();
        Ok(out)
    }

    /// For a sealed key whose batches name their signers, a coordinator with a stock for this set. Its commitments go
    /// to these signers alone. Order on another key, or unless they are T holders.
    #[cfg(feature = "sealed")]
    pub fn for_named(
        group: &Group,
        terms: &Terms,
        schedule: Schedule,
        signers: Set,
    ) -> Result<Coordinator, Abort> {
        let (mut out, none) = (Coordinator::new(group, terms, schedule)?, crate::sealed::Guards::Signers(0));
        out.group.profile = group.profile.with_guards(crate::sealed::Guards::Signers(signers));
        let good = group.profile.guards == none && signers != 0 && out.group.profile.valid();
        if good { Ok(out) } else { Err(Abort::Order) }
    }

    /// The schedule.
    pub fn schedule(&self) -> Schedule {
        self.schedule
    }

    /// Takes another schedule for later steps. Order unless it fits the longest list.
    pub fn reschedule(&mut self, schedule: Schedule) -> Result<(), Abort> {
        if !schedule.fits() {
            return Err(Abort::Order);
        }
        self.schedule = schedule;
        Ok(())
    }

    fn three(&self) -> bool {
        self.group.profile.form == Form::Three
    }

    /// The free attempts, kits and coins.
    pub fn free(&self) -> [usize; 3] {
        [self.free[0].len(), self.free[1].len(), self.free[2].len()]
    }

    /// A batch with these attempts, and with the kits and coins that they are expected to use beside those in stock.
    /// A list uses 1.6 attempts or more in the mean, so 5/8 of a list is counted for each. Kits come in multiples of the slots.
    pub fn order(&self, attempts: usize, short: bool) -> Order {
        let (s, free, slots) = (self.schedule, self.free(), self.terms.slots);
        let used = (attempts + free[0] + 1).saturating_sub(s.least);
        let kits = (used * 5 * (s.width + s.ahead)).div_ceil(8) + s.least;
        let kits = if self.three() { kits.saturating_sub(free[1]).div_ceil(slots) * slots } else { 0 };
        let coins = (used * 5).div_ceil(8).max(1).saturating_sub(free[2]);
        Order {
            attempts,
            kits: kits.min(MOST[1] / slots * slots),
            coins: coins.min(MOST[2]),
            short,
            turn: self.turn,
        }
    }

    /// Hands out what holder j is owed, up to the most entries of a message. The rest stays owed.
    fn pay(&mut self, j: usize) -> Vec<u8> {
        let at = ahead(&self.group.profile, &self.owed[j]);
        let rest = self.owed[j].split_off(at);
        core::mem::replace(&mut self.owed[j], rest)
    }

    /// The call for salts, for each holder, with what it is owed up to the most entries of a message. Party::sign takes
    /// such a message too, so a caller can pay a long debt before it starts a list. Each message is given once and must
    /// reach its holder ahead of later ones. All are empty when nothing is owed.
    pub fn ask(&mut self) -> Vec<Vec<u8>> {
        let mut out = Vec::with_capacity(self.owed.len());
        for j in 0..self.owed.len() {
            out.push(self.pay(j));
        }
        out
    }

    /// The request, from the salts of all holders.
    pub fn request(&mut self, order: &Order, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (p, mut all) = (self.group.profile, vec![[0; 64]; salts.len()]);
        if !sized(salts, p.n, 64) {
            return Err(Abort::Malformed);
        }
        for j in 0..p.n {
            all[j].copy_from_slice(&salts[j]);
        }
        let (kid, setup, body) = (self.group.kid, self.group.setup, order.encode());
        #[cfg(feature = "sealed")]
        let body = crate::sealed::body(&p, body)?;
        let request = Request { kid, setup, preparers: p.all(), outsiders: 0, body, salts: all };
        #[cfg(not(feature = "lab"))]
        let plan = batch::plan(&p, &self.terms, order)?;
        #[cfg(feature = "lab")]
        let plan = batch::Layout::new(&p, &self.terms, order, self.without & rule::SECOND_MU)?.1;
        self.work = Some((Relay::new(plan, &request.name(&self.held)), *order));
        Ok(request.encode())
    }

    /// Takes the messages of all holders, and gives the replies, with whether they answer Verdict.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some((relay, _)) = &mut self.work else { return Err(Abort::Order) };
        let out = relay.round(messages)?;
        Ok((out, relay.ended()))
    }

    /// Takes Commit of all holders, holds the items as free, and gives the commitments for all that may sign.
    /// If it refuses an ended batch, all holders are told to drop it, unless it repeats a short name that is held (Used).
    pub fn committed(&mut self, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let Some((relay, order)) = self.work.take() else { return Err(Abort::Order) };
        if !relay.ended() {
            return Err(Abort::Order);
        }
        let digest = relay.digest();
        if self.repeats(&digest) {
            return Err(Abort::Used);
        }
        let out = self.add(&digest, &order, messages);
        if out.is_err() {
            self.owe_drop(&Name { batch: digest, index: 0 });
        }
        out
    }

    fn add(&mut self, digest: &Digest, order: &Order, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (p, mut out) = (self.group.profile, digest[..8].to_vec());
        let attempts = keep_all(&self.group, (digest, order), messages, &mut out)?;
        name_all(&mut self.free[0], digest, order.attempts);
        name_all(&mut self.free[1], digest, order.kits);
        name_all(&mut self.free[2], digest, order.coins);
        self.batches.push(Stored {
            digest: *digest,
            attempts,
            open: order.attempts + order.kits + order.coins,
        });
        let step = if p.spreads() { 2 * p.f + 1 } else { 0 };
        self.turn = (order.turn + if self.three() { step } else { order.attempts * (p.late() + 1) }) % p.n;
        Ok(out)
    }

    /// Gives up the batch in work. Holders that may have passed are told to drop it, unless it repeats a short name.
    pub fn fail(&mut self) {
        if let Some((relay, _)) = self.work.take()
            && relay.ended()
        {
            let digest = relay.digest();
            if !self.repeats(&digest) {
                self.owe_drop(&Name { batch: digest, index: 0 });
            }
        }
    }

    /// Owes all holders the entry that spends the whole batch of an item.
    fn owe_drop(&mut self, name: &Name) {
        let owed = entry(view::SPEND, name, &[&[3]]);
        for j in 0..self.owed.len() {
            self.owed[j].extend_from_slice(&owed);
        }
    }

    /// Forgets all items, as the holders do at discard.
    pub fn discard(&mut self) {
        (self.work, self.run, self.task) = (None, None, None);
        (self.batches, self.free) = (Vec::new(), [Vec::new(), Vec::new(), Vec::new()]);
        self.owed = vec![Vec::new(); self.terms.n];
    }

    /// The place of a batch, or the number of batches.
    fn find(&self, digest: &Digest) -> usize {
        let mut b = 0;
        while b < self.batches.len() && self.batches[b].digest != *digest {
            b += 1;
        }
        b
    }

    /// Whether the last digest of a held batch has the same first eight bytes.
    fn repeats(&self, digest: &Digest) -> bool {
        let mut out = false;
        for b in 0..self.batches.len() {
            out |= begins(&self.batches[b].digest, &digest[..8]);
        }
        out
    }

    /// What is kept of a held attempt.
    pub fn kept(&self, name: &Name) -> Option<&Kept> {
        let b = self.find(&name.batch);
        if b < self.batches.len() && name.index < self.batches[b].attempts.len() {
            self.batches[b].attempts[name.index].as_ref()
        } else {
            None
        }
    }

    /// Counts an item as spent. All holders are told to drop a batch that is used up.
    fn spend(&mut self, kind: usize, name: &Name) {
        let b = self.find(&name.batch);
        if b < self.batches.len() {
            self.counts.spent[kind] += 1;
            self.batches[b].open -= 1;
            if kind == 0 && name.index < self.batches[b].attempts.len() {
                self.batches[b].attempts[name.index] = None;
            }
            if self.batches[b].open == 0 {
                self.batches.remove(b);
                self.owe_drop(name);
            }
        }
    }

    /// The entry for each signer, after what it is owed.
    fn send(&mut self, signers: Set, entry: &[u8]) -> Vec<Vec<u8>> {
        let (all, mut out) = (members(signers), Vec::new());
        for i in 0..all.len() {
            let mut next = self.pay(all[i]);
            next.extend_from_slice(entry);
            out.push(next);
        }
        out
    }

    /// Starts on a message. A list in work ends as in abandon, also one that waits for its approval.
    pub fn begin(&mut self, signers: Set, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let p = self.group.profile;
        let Some(mu) = mldsa::hash::mu(&self.group.tr, ctx, message) else { return Err(Abort::Malformed) };
        let other = p.fixed() && signers != p.signers;
        if signers & !p.all() != 0 || signers.count_ones() as usize != p.t || other {
            return Err(Abort::Order);
        }
        #[cfg(feature = "sealed")]
        if p.named() != 0 && p.named() != signers && rule::holds(self.without, rule::NAMED) {
            return Err(Abort::Order);
        }
        self.abandon();
        self.task = Some((signers, mu));
        self.resume()
    }

    /// Takes the next free attempt with its kit. False if the attempt is not held.
    fn position(&mut self, positions: &mut Vec<(Name, Name)>, digests: &mut Vec<(Digest, Name)>) -> bool {
        let attempt = self.free[0].remove(0);
        let kit = if self.three() { self.free[1].remove(0) } else { attempt };
        let Some(kept) = self.kept(&attempt) else { return false };
        digests.push((kept.d, kit));
        positions.push((attempt, kit));
        true
    }

    /// Starts a new list on the message in work, as after a batch.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        let (Some((signers, mu)), true) = (self.task, self.run.is_none()) else { return Err(Abort::Order) };
        let free = self.free();
        let count = self.schedule.length.min(free[0]).min(if self.three() { free[1] } else { free[0] });
        if count < self.schedule.least || free[2] == 0 {
            return Ok(Turn::Empty);
        }
        let (coin, mut positions, mut digests) = (self.free[2].remove(0), Vec::new(), Vec::new());
        let mut held = true;
        for _ in 0..count {
            if held {
                held = self.position(&mut positions, &mut digests);
            }
        }
        if !held {
            return Err(Abort::Used);
        }
        let first = view::list(&self.group, signers, &mu, &coin, &digests);
        #[cfg(feature = "levers")]
        let first = self.formed(&first);
        #[cfg(not(feature = "levers"))]
        let out = self.send(signers, &list_entry(&self.group.profile, signers, &coin, &positions));
        #[cfg(feature = "levers")]
        let out = self.send_list(signers, &coin, &positions);
        let (shown, chains, picks) = (Vec::new(), Vec::new(), Vec::new());
        let (named, asked, opened) = (0, 0, 0);
        self.run = Some(Run {
            coin,
            positions,
            first,
            d: first,
            shown,
            chains,
            picks,
            named,
            asked,
            opened,
            #[cfg(feature = "sealed")]
            sealed: (
                self.group.profile.sealed(),
                self.group.profile.sealed() && rule::holds(self.without, rule::TAGS),
            ),
            #[cfg(feature = "levers")]
            index: self.index,
            #[cfg(feature = "levers")]
            zeros: view::ZEROS * rule::holds(self.without, rule::ZEROS) as usize,
            #[cfg(feature = "levers")]
            due: Vec::new(),
        });
        self.counts.lists += 1;
        Ok(Turn::List(out))
    }

    /// Ends the list in work, as at a timeout. All its items are spent, but after Respond it ends as a pass.
    #[cfg_attr(feature = "levers", doc = "After Respond it owes a Show, and later attempts are free.")]
    pub fn abandon(&mut self) {
        if let Some(run) = self.run.take() {
            self.close(&run);
        }
    }

    /// The signers of the message in work.
    fn signers(&self) -> Vec<usize> {
        match self.task {
            Some((signers, _)) => members(signers),
            None => Vec::new(),
        }
    }

    /// Ends a list with no pass, or after Respond with a Show of the same keys.
    #[cfg_attr(feature = "levers", doc = "After Respond it shows the keys that have left.")]
    fn close(&mut self, run: &Run) {
        #[cfg(feature = "levers")]
        if !run.due.is_empty() {
            return self.show(run, &run.due);
        }
        let (all, owed) = (self.signers(), entry(view::CLOSE, &run.coin, &[]));
        for i in 0..all.len() {
            self.owed[all[i]].extend_from_slice(&owed);
        }
        self.end(run, run.positions.len());
    }

    /// Ends a list with a pass at the position that opened last, under these accept keys.
    fn show(&mut self, run: &Run, keys: &[Vec<u8>]) {
        let all = self.signers();
        for i in 0..all.len() {
            let owed = entry(view::SHOW, &run.coin, &[&[(run.opened - 1) as u8], &keys[i]]);
            self.owed[all[i]].extend_from_slice(&owed);
        }
        self.end(run, run.opened);
    }

    /// Frees the attempts from position keep on with their unmasked kits, and spends all else, from the last position
    /// down.
    fn end(&mut self, run: &Run, keep: usize) {
        let (three, count, masked) = (self.three(), run.positions.len(), run.named + run.asked);
        let (mut attempts, mut kits) = (Vec::new(), Vec::new());
        for i in keep..count {
            attempts.push(run.positions[i].0);
            if three && i >= masked {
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
        if self.three() && (i < keep || i < run.named + run.asked) {
            self.spend(1, &run.positions[i].1);
        }
    }

    /// Takes the answers of the signers. At a refusal the list ends as in abandon.
    #[cfg_attr(feature = "levers", doc = "After Respond a Show is owed in place of a Close.")]
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let (Some((signers, mu)), Some(mut run)) = (self.task, self.run.take()) else {
            return Err(Abort::Order);
        };
        match self.read(&mut run, signers, &mu, answers) {
            Ok(Read::Reply(reply)) => self.step(run, signers, &mu, &reply),
            Ok(Read::Passed(passed)) => self.passed(&run, passed),
            #[cfg(feature = "levers")]
            Ok(Read::Due(keys)) => Ok(self.ask_rests(run, signers, keys)),
            #[cfg(feature = "levers")]
            Ok(Read::Rest(signature)) => self.responded(&run, signature),
            Err(why) => {
                self.close(&run);
                Err(why)
            }
        }
    }

    /// Ends the list after a pass, and gives the signature or the next list.
    fn passed(&mut self, run: &Run, passed: Passed) -> Result<Turn, Abort> {
        self.show(run, &passed.keys);
        match passed.signature {
            Some(signature) => {
                self.task = None;
                Ok(Turn::Signed(signature))
            }
            None => self.resume(),
        }
    }

    /// Runs Pick at position i.
    fn pick(&self, run: &Run, mu: &Digest, i: usize) -> Option<view::Picked> {
        let kept = self.kept(&run.positions[i].0)?;
        view::picked((&self.group, &self.table), (mu, &run.shown, &run.first), i, &kept.w)
    }

    /// Names the next positions, or ends a list that has no more.
    fn step(&mut self, mut run: Run, signers: Set, mu: &Digest, reply: &[u8]) -> Result<Turn, Abort> {
        run.named += run.asked;
        let most = if run.opened < run.named { self.schedule.ahead } else { self.schedule.width };
        run.asked = most.min(run.positions.len() - run.named);
        let mut challenges = Vec::with_capacity(52 * run.asked);
        for i in run.named..run.named + run.asked {
            if let Some(x) = self.pick(&run, mu, i) {
                view::challenge(&x.pick, &mut challenges);
                run.picks.push(x);
            }
        }
        if run.opened == run.positions.len() || run.picks.len() != run.named + run.asked {
            self.close(&run);
            return self.resume();
        }
        run.d = view::step(&run.d, run.asked, &challenges, reply);
        let out = self.send(signers, &entry(view::STEP, &run.coin, &[&[run.asked as u8], reply]));
        self.run = Some(run);
        Ok(Turn::Step(out))
    }

    /// The next reply, or a pass.
    fn read(&mut self, run: &mut Run, signers: Set, mu: &Digest, answers: &[Vec<u8>]) -> Result<Read, Abort> {
        let p = self.group.profile;
        if !sized(answers, p.t, run.bytes(&p)) {
            return Err(Abort::Malformed);
        }
        #[cfg(feature = "levers")]
        if run.cuts() {
            return self.read_cut(run, signers, mu, answers);
        }
        if run.shown.is_empty() {
            run.shown = xor(answers, 0, 64);
            return Ok(Read::Reply(run.shown.clone()));
        }
        let x = run.parts(&p);
        (self.counts.bodies, self.counts.masked) =
            (self.counts.bodies + x.bodies as u64, self.counts.masked + x.masks as u64);
        run.start(&members(signers), answers, x.keys, self.without);
        if !run.keepers(answers, &x, self.without) {
            return Err(Abort::Malformed);
        }
        match self.open_all(run, signers, mu, answers, &x)? {
            Some(passed) => Ok(Read::Passed(passed)),
            None => Ok(Read::Reply(masked(answers, x.first + view::body_bytes(&p) * x.bodies, x.masks)?)),
        }
    }

    /// Opens bodies in order, up to a pass or a refusal.
    fn open_all(
        &mut self,
        run: &mut Run,
        signers: Set,
        mu: &Digest,
        answers: &[Vec<u8>],
        x: &Parts,
    ) -> Result<Option<Passed>, Abort> {
        let (each, mut found) = (view::body_bytes(&self.group.profile), Ok(None));
        for b in 0..x.bodies {
            if waits(&found) {
                found = self.open(run, signers, mu, cut(answers, x.first + each * b, each));
            }
        }
        found
    }

    /// The reject keys and the accept keys that the terms of the bodies give.
    #[allow(clippy::type_complexity)]
    fn keys(
        &self,
        (name, kept): (&Name, &Kept),
        all: &[usize],
        terms: &[Vec<u8>],
    ) -> Option<(Vec<Vec<u8>>, Vec<Vec<u8>>)> {
        match &kept.left {
            Some(left) => {
                let both = garble::open(&self.group, (&name.batch, name.index), left, terms, self.without)?;
                Some((of_signers(&both[0], all), of_signers(&both[1], all)))
            }
            None => {
                let keys = sums_of(terms);
                Some((keys.clone(), keys))
            }
        }
    }

    /// Opens the bodies of the next position.
    fn open(
        &mut self,
        run: &mut Run,
        signers: Set,
        mu: &Digest,
        mut bodies: Vec<Vec<u8>>,
    ) -> Result<Option<Passed>, Abort> {
        let (p, all, i) = (self.group.profile, members(signers), run.opened);
        let (name, len) = (run.positions[i].0, wire::bytes(p.bundles(), 23));
        (run.opened, self.counts.tested) = (i + 1, self.counts.tested + 1);
        let Some(kept) = self.kept(&name) else { return Err(Abort::Used) };
        run.unwrap(i, &mut bodies);
        let terms = view::body_bytes(&p) - len;
        let Some((reject, keys)) = self.keys((&name, kept), &all, &cut(&bodies, 0, terms)) else {
            return Err(Abort::Test);
        };
        let mut points = cut(&bodies, terms, len);
        run.unlock(i, &all, &keys, &mut points);
        let Some(z) = response(&p, signers, &points, &kept.e) else {
            run.reject(&reject, self.without);
            return Ok(None);
        };
        let signature = self.finish(mu, &run.picks[i], &z);
        self.counts.passed += 1;
        Ok(Some(Passed { keys, signature }))
    }

    /// The signature from the response less its public part, if the format holds and Verify accepts.
    fn finish(&self, mu: &Digest, picked: &view::Picked, z: &[u32]) -> Option<Vec<u8>> {
        let (mut sum, mut high, mut out) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; MlDsa65.sig_len()]);
        for i in 0..PLACES[0] {
            sum[i / 256][i % 256] = ring::add(z[i], picked.shift[i]);
        }
        for i in 0..PLACES[1] {
            high[i / 256][i % 256] = picked.pick.w1[i] as u32;
        }
        let good = self.verifier.assemble(&picked.pick.ctilde, &sum, &high, &mut out);
        if good && self.verifier.verify_mu(mu, &out) { Some(out) } else { None }
    }
}

#[cfg(feature = "lab")]
impl Coordinator {
    /// The relay of the batch in work.
    pub fn relay(&mut self) -> Option<&mut Relay> {
        self.work.as_mut().map(|x| &mut x.0)
    }

    /// Runs lists with parties that leave these rules out. The plan of a batch reads SECOND_MU alone.
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }

    /// Serves this profile from now on, with no test. Batches refuse an invalid one unless SECOND_MU is left out.
    pub fn serve(&mut self, p: &Profile) {
        self.group.profile = *p;
    }

    /// Takes Commit on an ideal batch with this last digest.
    pub fn hold(&mut self, digest: &Digest, order: &Order, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.add(digest, order, messages)
    }

    /// What a digest reads of the challenge of a held attempt at a position, or nothing.
    pub fn challenge(&self, view: (&Digest, &[u8], &Digest), position: usize, name: &Name) -> Vec<u8> {
        let (mut out, keys) = (Vec::new(), (&self.group, &self.table));
        if let Some(x) = self.kept(name).and_then(|k| view::picked(keys, view, position, &k.w)) {
            view::challenge(&x.pick, &mut out);
        }
        out
    }

    /// Takes a free attempt (kind 0), kit (1) or coin (2) out of the stock, for a list by hand.
    pub fn draw(&mut self, kind: usize) -> Name {
        self.free[kind].remove(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A part ends after its last whole entry, of each kind.
    #[test]
    fn a_part_ends_with_a_whole_entry() {
        for form in [Form::Three, Form::Two] {
            let (p, name) = (Profile::row(form, 3, 4, 1).unwrap(), Name { batch: [4; 64], index: 2 });
            let spend = entry(view::SPEND, &name, &[&[3]]);
            let show = entry(view::SHOW, &name, &[&[0], &vec![4; view::key_bytes(&p)]]);
            for last in [show, entry(view::CLOSE, &name, &[]), spend.clone()] {
                let part = [spend.repeat(MOST_ENTRIES - 1), last].concat();
                assert_eq!(ahead(&p, &[&part[..], &spend].concat()), part.len());
            }
        }
    }
}
