//! The coordinator: it relays batches, adds Commit, lists free items and opens wraps and locks. It holds no secret.
mod sums;

use crate::Abort;
use crate::batch;
use crate::commit;
use crate::items::Order;
use crate::items::Seat;
use crate::key::Group;
use crate::party::MOST_ENTRIES;
use crate::profile::MOST_POSITIONS;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::stock::begins;
use crate::view;
use crate::view::Name;
use crate::view::POINT;
use large_engine::hash::Digest;
use large_engine::keys::Request;
use large_engine::points::Element;
use large_engine::relay::Relay;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use mldsa::verify::PublicKey;
use moulin_core::pick::OffsetTable;
use seed_engine::wire;
#[cfg(feature = "lab")]
pub use sums::{entry, number, polynomial, response, xor};
#[cfg(not(feature = "lab"))]
use sums::{entry, number, response, xor};

/// What the coordinator does next.
pub enum Turn {
    /// A List for each signer, rising. Each needs an approval.
    List(Vec<Vec<u8>>),
    /// Number, Release or Next for each signer.
    Step(Vec<Vec<u8>>),
    /// The signature.
    Signed(Vec<u8>),
    /// A batch must run first, of kits if it says true.
    Empty(bool),
}

/// Counts since new.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Lists.
    pub lists: u64,
    /// Bodies of one signer.
    pub bodies: u64,
    /// Spent attempts and kits.
    pub spent: [u64; 2],
    /// Tested attempts.
    pub tested: u64,
    /// Those that passed the test.
    pub passed: u64,
}

/// What is kept of an attempt.
pub struct Kept {
    /// The sum e.
    pub e: Vec<u32>,
    /// The commitment.
    pub w: Vec<u16>,
    /// d_a.
    pub d: Digest,
    /// The slots of its batch.
    pub slots: usize,
}

struct Run {
    coin: Name,
    /// The attempt of each position, with what is kept of it, and its kit.
    positions: Vec<(Name, Kept, Name)>,
    d: Digest,
    picks: Vec<view::Picked>,
    chains: Vec<Digest>,
    /// The bodies that have opened, and those that the last step asked for.
    opened: usize,
    asked: usize,
}

/// The state of the coordinator.
pub struct Coordinator {
    group: Group,
    table: OffsetTable,
    verifier: PublicKey,
    /// The counts.
    pub counts: Counts,
    /// The most positions of a list, and the bodies of a step.
    schedule: (usize, usize),
    attempts: Vec<(Name, Kept)>,
    coins: Vec<Name>,
    kits: Vec<Name>,
    owed: Vec<Vec<u8>>,
    /// The last digests of all batches that it has taken.
    taken: Vec<Digest>,
    /// The preparers of the next batches, those of the batches in stock, and the loads.
    next: Profile,
    seats: Vec<(Digest, Seat)>,
    loads: Vec<(Digest, Profile)>,
    work: Option<(Relay, Order, Seat)>,
    task: Option<(Vec<usize>, Digest)>,
    run: Option<Run>,
    without: u64,
}

/// The preparers among the live ones of n holders.
fn among(p: &Profile, n: usize, live: &[usize]) -> usize {
    let mut out = 0;
    for j in 0..n {
        out += (live.contains(&j) && p.rank(j).is_some()) as usize;
    }
    out
}

/// Whether these are T holders in rising order.
fn rising(p: &Profile, signers: &[usize]) -> bool {
    match p.signers(&p.put_set(signers)) {
        Some(members) => members == signers,
        None => false,
    }
}

/// Whether the refusal is Used.
fn used(result: &Result<Vec<u8>, Abort>) -> bool {
    matches!(result, Err(Abort::Used))
}

/// Whether one of these digests has the first eight bytes of this one.
fn meets(taken: &[Digest], digest: &Digest) -> bool {
    let mut out = false;
    for i in 0..taken.len() {
        out |= begins(&taken[i], &digest[..8]);
    }
    out
}

/// Drops the names of items of a batch.
fn drop_names(names: &mut Vec<Name>, batch: &Digest) {
    let mut i = 0;
    while i < names.len() {
        if names[i].batch == *batch {
            names.remove(i);
        } else {
            i += 1;
        }
    }
}

/// Whether each message holds both parts of count attempts.
fn whole(p: &Profile, count: usize, messages: &[Vec<u8>]) -> bool {
    let mut good = true;
    for j in 0..p.terms.n {
        let mut len = 0;
        for a in 0..count {
            len += commit::sent_bytes(p, a, j);
        }
        good &= messages[j].len() == len;
    }
    good
}

/// The start of List.
fn opening(p: &Profile, coin: &Name) -> Vec<u8> {
    if p.chain { entry(view::LIST, coin, &[]) } else { vec![view::LIST] }
}

/// Takes the wrap off the points of a signer, starts its chain, and keeps the points of a keeper.
fn read_points(
    run: &mut Run,
    (signer, keeper): (usize, bool),
    key: &[u8],
    wrapped: &[u8],
    x: &mut [Vec<Element>],
) {
    let mut tail = wrapped.to_vec();
    view::wrap(&run.d, signer, key, &mut tail);
    for i in 0..x.len() * keeper as usize {
        x[i].push(view::take_point(&tail[POINT * i..]));
    }
    run.chains.push(view::chain(&run.d, signer, key));
}

/// The polynomial of each position.
fn polynomials(p: &Profile, signers: &[usize], x: &[Vec<Element>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..x.len() {
        out.extend_from_slice(&sums::polynomial(p, signers, &x[i]));
    }
    out
}

/// The entry that ends a list at the signer with rank i.
fn ending(run: &Run, keys: &Option<Vec<u8>>, i: usize) -> Vec<u8> {
    match keys {
        Some(keys) => entry(view::SHOW, &run.coin, &[&[run.opened as u8 - 1], &keys[32 * i..32 * (i + 1)]]),
        None => entry(view::CLOSE, &run.coin, &[]),
    }
}

/// Adds the MACs of signer j to the sums for the other keepers.
fn add_macs(macs: &mut [[u8; 32]], j: usize, b: &[u8]) {
    for i in 0..b.len() {
        macs[i / 32 + (i / 32 >= j) as usize][i % 32] ^= b[i];
    }
}

/// The numbers of n positions, from the points of the keepers.
fn numbers(p: &Profile, signers: &[usize], tails: &[Vec<u8>], n: usize) -> Vec<u8> {
    let (mut out, mut x) = (Vec::with_capacity(8 * n), vec![[0; 8]; p.terms.f + 1]);
    for i in 0..n {
        for j in 0..x.len() {
            x[j] = view::take_point(&tails[j][POINT * i..]);
        }
        out.extend_from_slice(&number(p, signers, &x).to_le_bytes());
    }
    out
}

/// Release for one signer, with the count of bodies in a chain.
fn released(p: &Profile, run: &Run, first: &[u8], second: &[u8]) -> Vec<u8> {
    entry(view::RELEASE, &run.coin, &[&[run.asked as u8][..p.chain as usize], first, second])
}

/// The keys for the locks and the signature.
type Passed = (Option<Vec<u8>>, Option<Vec<u8>>);

/// Puts an attempt before all others.
fn put_first(attempts: &mut Vec<(Name, Kept)>, name: Name, kept: Kept) {
    let mut all = Vec::with_capacity(attempts.len() + 1);
    all.push((name, kept));
    all.append(attempts);
    *attempts = all;
}

impl Coordinator {
    /// For one key.
    pub fn new(group: &Group) -> Result<Coordinator, Abort> {
        if group.profile.few {
            return Err(Abort::Order);
        }
        let Some(verifier) = PublicKey::expand(MlDsa65, &group.pk) else { return Err(Abort::Malformed) };
        Ok(Coordinator {
            group: group.clone(),
            table: view::offsets(group),
            verifier,
            counts: Counts::default(),
            schedule: if group.profile.chain { (3, 3) } else { (1, 1) },
            attempts: Vec::new(),
            coins: Vec::new(),
            kits: Vec::new(),
            owed: vec![Vec::new(); group.profile.terms.n],
            taken: Vec::new(),
            next: group.profile,
            seats: Vec::new(),
            loads: Vec::new(),
            work: None,
            task: None,
            run: None,
            without: 0,
        })
    }

    /// Takes the most positions of a list and the bodies of a step. Order unless the profile admits them.
    pub fn reschedule(&mut self, length: usize, width: usize) -> Result<(), Abort> {
        if length == 0 || width == 0 || length > if self.group.profile.chain { MOST_POSITIONS } else { 1 } {
            return Err(Abort::Order);
        }
        self.schedule = (length, width);
        Ok(())
    }

    /// The free attempts and kits.
    pub fn free(&self) -> [usize; 2] {
        [self.attempts.len(), self.kits.len()]
    }

    /// Names the preparers of the next batches, rising, and their slots. Order unless the profile admits them.
    pub fn seat(&mut self, members: &[usize], slots: usize) -> Result<(), Abort> {
        match self.group.profile.among(members, slots) {
            Some(next) if self.group.profile.absent => self.next = next,
            _ => return Err(Abort::Order),
        }
        Ok(())
    }

    /// The load that serves the next batch of attempts, or None if one must be made first.
    pub fn load(&self) -> Option<Digest> {
        let (mut out, members) = (None, self.next.members());
        for i in 0..self.loads.len() {
            let from = &self.loads[i].1;
            if out.is_none() && from.terms.slots == self.next.terms.slots && from.holds(&members) {
                out = Some(self.loads[i].0);
            }
        }
        if out.is_some() || self.group.profile.absent { out } else { Some([0; 64]) }
    }

    /// Whether the batch in work makes attempts on this load.
    fn works_on(&self, load: &Digest) -> bool {
        match &self.work {
            Some((_, order, seat)) => order.attempts() && seat.load == *load,
            None => false,
        }
    }

    /// For a load that it holds: closes the list in work, gives up a batch in work on this load, and owes the entries
    /// that erase the load and the batches of attempts that read it.
    pub fn unload(&mut self, load: &Digest) {
        let mut at = 0;
        while at < self.loads.len() && self.loads[at].0 != *load {
            at += 1;
        }
        if at == self.loads.len() {
            return;
        }
        self.abandon();
        if self.works_on(load) {
            self.fail();
        }
        let (from, seats) = (self.loads.remove(at).1, self.seats.clone());
        self.owe(load, &from);
        for k in 0..seats.len() {
            if seats[k].1.load == *load {
                self.forget(&seats[k].0);
            }
        }
    }

    /// Closes the list in work, and drops each batch and load of which fewer than T preparers are among these holders.
    pub fn prune(&mut self, live: &[usize]) {
        self.abandon();
        let (seats, loads) = (self.seats.clone(), self.loads.clone());
        for k in 0..seats.len() + loads.len() {
            let p = if k < seats.len() { seats[k].1.profile } else { loads[k - seats.len()].1 };
            let left = among(&p, self.group.profile.terms.n, live);
            if left < p.t && k < seats.len() {
                self.forget(&seats[k].0);
            } else if left < p.t {
                self.unload(&loads[k - seats.len()].0);
            }
        }
    }

    /// Forgets all items of a batch, and owes its Drop.
    fn forget(&mut self, batch: &Digest) {
        let mut i = 0;
        while i < self.attempts.len() {
            if self.attempts[i].0.batch == *batch {
                self.attempts.remove(i);
            } else {
                i += 1;
            }
        }
        drop_names(&mut self.coins, batch);
        drop_names(&mut self.kits, batch);
        self.owe_drop(batch);
    }

    /// Hands out what a holder is owed, up to the most entries of a message.
    fn pay(&mut self, j: usize) -> Vec<u8> {
        let (mut at, mut count) = (0, 0);
        while at < self.owed[j].len() && count < MOST_ENTRIES {
            (at, count) = (at + if self.owed[j][at] == view::SHOW { 44 } else { 11 }, count + 1);
        }
        let rest = self.owed[j].split_off(at);
        core::mem::replace(&mut self.owed[j], rest)
    }

    /// The call for salts, for each preparer, with what it is owed.
    pub fn ask(&mut self) -> Vec<Vec<u8>> {
        let mut out = Vec::with_capacity(self.next.terms.n);
        for i in 0..self.next.terms.n {
            out.push(self.pay(self.next.terms.number(i)));
        }
        out
    }

    /// The seat of a batch. Order for attempts with no load.
    fn seat_of(&self, order: &Order) -> Result<Seat, Abort> {
        match self.load() {
            _ if !order.attempts() => Ok(Seat { profile: self.next, load: [0; 64] }),
            Some(load) => Ok(Seat { profile: self.next, load }),
            None => Err(Abort::Order),
        }
    }

    /// The request, from the salts of all preparers.
    pub fn request(&mut self, order: &Order, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (seat, mut all) = (self.seat_of(order)?, vec![[0; 64]; salts.len()]);
        if salts.len() != seat.profile.terms.n {
            return Err(Abort::Malformed);
        }
        let mut good = true;
        for j in 0..salts.len() {
            good &= salts[j].len() == 64;
            if good {
                all[j].copy_from_slice(&salts[j]);
            }
        }
        if !good {
            return Err(Abort::Malformed);
        }
        let body = seat.body(&self.group.profile, order);
        let request = Request { kid: self.group.kid, setup: self.group.setup, body, salts: all };
        self.work = Some((Relay::new(batch::plan(&seat.profile, order)?, &request)?, *order, seat));
        Ok(request.encode())
    }

    /// Takes the messages of all preparers, and gives the replies, with whether they are the last.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some((relay, _, _)) = &mut self.work else { return Err(Abort::Order) };
        let out = relay.round(messages)?;
        Ok((out, relay.ended()))
    }

    /// Takes Commit of all preparers, gives them the commitments of attempts, and holds the items as free.
    /// If it refuses an ended batch, they are told to drop it, unless it has taken one under this short name before.
    pub fn committed(&mut self, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        match self.work.take() {
            Some((relay, order, seat)) if relay.ended() => {
                let out = self.add(&relay.digest(), (&order, &seat), messages);
                if out.is_err() && !used(&out) {
                    self.owe(&relay.digest(), &seat.profile);
                }
                out
            }
            _ => Err(Abort::Order),
        }
    }

    /// Adds the parts of an attempt, which start at these places of the messages, and appends its commitment.
    fn sum(
        &self,
        (p, name): (&Profile, Name),
        messages: &[Vec<u8>],
        at: &mut [usize],
        made: &mut Vec<(Name, Kept)>,
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let (mut parts, from) = (Vec::new(), out.len());
        for j in 0..p.terms.n {
            let len = commit::sent_bytes(p, name.index, j);
            parts.push(messages[j][at[j]..at[j] + len].to_vec());
            at[j] += len;
        }
        let (e, w) = commit::add((&self.group, p), name.index, &parts)?;
        let mut wide = Vec::with_capacity(w.len());
        for i in 0..w.len() {
            wide.push(w[i] as u32);
        }
        wire::put_values(out, &wide, 14);
        made.push((name, Kept { e, w, d: view::attempt(&name, &out[from..]), slots: p.terms.slots }));
        Ok(())
    }

    fn add(
        &mut self,
        digest: &Digest,
        (order, seat): (&Order, &Seat),
        messages: &[Vec<u8>],
    ) -> Result<Vec<u8>, Abort> {
        let (p, count) = (seat.profile, order.count * !order.kits as usize);
        let (mut at, mut out, mut made) = (vec![0; p.terms.n], digest[..8].to_vec(), Vec::new());
        if meets(&self.taken, digest) {
            return Err(Abort::Used);
        }
        if messages.len() != p.terms.n || !whole(&p, count, messages) {
            return Err(Abort::Malformed);
        }
        let mut result = Ok(());
        for a in 0..count {
            if result.is_ok() {
                let name = Name { batch: *digest, index: a };
                result = self.sum((&p, name), messages, &mut at, &mut made, &mut out);
            }
        }
        result?;
        for a in 0..count {
            self.coins.push(made[a].0);
        }
        self.attempts.append(&mut made);
        self.taken.push(*digest);
        if order.loads() {
            self.loads.push((*digest, p));
        } else {
            self.seats.push((*digest, *seat));
        }
        for index in 0..order.count - count {
            self.kits.push(Name { batch: *digest, index });
        }
        Ok(out)
    }

    /// Gives up the batch in work. Holders that may have passed are told to drop it, as in committed.
    pub fn fail(&mut self) {
        if let Some((relay, _, seat)) = self.work.take()
            && relay.ended()
            && !meets(&self.taken, &relay.digest())
        {
            self.owe(&relay.digest(), &seat.profile);
        }
    }

    /// Owes the preparers of a batch in stock the entry that spends it.
    fn owe_drop(&mut self, digest: &Digest) {
        let mut k = 0;
        while k < self.seats.len() && self.seats[k].0 != *digest {
            k += 1;
        }
        if k < self.seats.len() {
            let seat = self.seats.remove(k).1;
            self.owe(digest, &seat.profile);
        }
    }

    /// Owes these preparers the entry that spends a whole batch or load.
    fn owe(&mut self, digest: &Digest, p: &Profile) {
        let drop = entry(view::DROP, &Name { batch: *digest, index: 0 }, &[]);
        for i in 0..p.terms.n {
            self.owed[p.terms.number(i)].extend_from_slice(&drop);
        }
    }

    /// Forgets all items, as the holders do at discard.
    pub fn discard(&mut self) {
        (self.work, self.run, self.task) = (None, None, None);
        (self.attempts, self.coins, self.kits) = (Vec::new(), Vec::new(), Vec::new());
        (self.seats, self.loads) = (Vec::new(), Vec::new());
        self.owed = vec![Vec::new(); self.group.profile.terms.n];
    }

    /// Starts on a message with T distinct holders, rising. A list in work is closed, and it goes on as resume.
    pub fn begin(&mut self, signers: &[usize], ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let p = self.group.profile;
        let Some(mu) = mldsa::hash::mu(&self.group.tr, ctx, message) else { return Err(Abort::Malformed) };
        if !rising(&p, signers) {
            return Err(Abort::Order);
        }
        self.abandon();
        self.task = Some((signers.to_vec(), mu));
        self.resume()
    }

    /// Whether all signers hold the items of this batch.
    fn serves(&self, batch: &Digest, signers: &[usize]) -> bool {
        let mut out = false;
        for i in 0..self.seats.len() {
            out |= self.seats[i].0 == *batch && self.seats[i].1.profile.holds(signers);
        }
        out
    }

    /// The places of the first attempts that serve, each as it stands when the earlier ones have left.
    fn first_attempts(&self, signers: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..self.attempts.len() {
            if out.len() < self.schedule.0 && self.serves(&self.attempts[i].0.batch, signers) {
                out.push(i - out.len());
            }
        }
        out
    }

    /// The same for kits or coins.
    fn first_names(&self, names: &[Name], most: usize, signers: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..names.len() {
            if out.len() < most && self.serves(&names[i].batch, signers) {
                out.push(i - out.len());
            }
        }
        out
    }

    /// Starts a new list on the message in work, as after a batch. Order if no item serves and the next preparers lack a
    /// signer.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        let (Some((signers, mu)), None) = (self.task.clone(), &self.run) else { return Err(Abort::Order) };
        let (signers, mu) = (&signers, &mu);
        let p = self.group.profile;
        let at = [
            self.first_attempts(signers),
            self.first_names(&self.kits, self.schedule.0, signers),
            self.first_names(&self.coins, 1, signers),
        ];
        let n = at[0].len().min(at[1].len());
        if n == 0 || at[2].is_empty() {
            if !self.next.holds(signers) {
                return Err(Abort::Order);
            }
            return Ok(Turn::Empty(!at[0].is_empty() && !at[2].is_empty()));
        }
        let (coin, set, mut positions, mut named) =
            (self.coins.remove(at[2][0]), p.put_set(signers), Vec::new(), Vec::new());
        let (mut list, mut out) = (opening(&p, &coin), Vec::new());
        for i in 0..n {
            let ((name, kept), kit) = (self.attempts.remove(at[0][i]), self.kits.remove(at[1][i]));
            list.extend_from_slice(&name.bytes(8));
            list.extend_from_slice(&kit.bytes(8));
            named.push((kept.d, kit));
            positions.push((name, kept, kit));
        }
        list.extend_from_slice(&set);
        for i in 0..signers.len() {
            out.push(self.pay(signers[i]));
            out[i].extend_from_slice(&list);
        }
        let d = view::list(&self.group, &set, mu, &coin, &named);
        self.run =
            Some(Run { coin, positions, d, picks: Vec::new(), chains: Vec::new(), opened: 0, asked: 0 });
        self.counts.lists += 1;
        Ok(Turn::List(out))
    }

    /// Closes the list in work, as after a refusal or a timeout.
    pub fn abandon(&mut self) {
        if let Some(run) = self.run.take() {
            self.end(run, None);
        }
    }

    /// Whether a batch has a free attempt or kit.
    fn has(&self, batch: &Digest) -> bool {
        let mut out = false;
        for k in 0..self.attempts.len() {
            out |= self.attempts[k].0.batch == *batch;
        }
        for k in 0..self.kits.len() {
            out |= self.kits[k].batch == *batch;
        }
        out
    }

    /// Ends a list, with the keys for the locks of the position that passed or with none. Preparers are told to drop
    /// a batch that is used up.
    fn end(&mut self, mut run: Run, keys: Option<Vec<u8>>) {
        let (signers, n) =
            (if let Some(task) = &self.task { task.0.clone() } else { Vec::new() }, run.positions.len());
        for i in 0..if self.group.profile.chain || run.opened == 0 { signers.len() } else { 0 } {
            self.owed[signers[i]].extend_from_slice(&ending(&run, &keys, i));
        }
        let (keep, mut batches) = (if keys.is_some() { run.opened } else { n }, Vec::new());
        (self.counts.spent[0], self.counts.spent[1]) =
            (self.counts.spent[0] + keep as u64, self.counts.spent[1] + n as u64);
        while let Some((name, kept, kit)) = run.positions.pop() {
            batches.extend_from_slice(&[name.batch, kit.batch]);
            if run.positions.len() >= keep {
                put_first(&mut self.attempts, name, kept);
            }
        }
        for b in 0..batches.len() {
            if !batches[..b].contains(&batches[b]) && !self.has(&batches[b]) {
                drop_names(&mut self.coins, &batches[b]);
                self.owe_drop(&batches[b]);
            }
        }
    }

    /// Takes the answers of the signers. At a refusal the list is closed.
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let (Some((signers, mu)), Some(mut run)) = (self.task.clone(), self.run.take()) else {
            return Err(Abort::Order);
        };
        let next = if run.asked > 0 {
            match self.open(&mut run, &signers, &mu, answers) {
                Ok(Some((keys, signature))) => {
                    self.end(run, keys);
                    let Some(signature) = signature else { return self.resume() };
                    self.task = None;
                    return Ok(Turn::Signed(signature));
                }
                Ok(None) => Ok(self.next(&mut run)),
                Err(why) => Err(why),
            }
        } else if run.picks.is_empty() {
            self.number(&mut run, &mu, answers)
        } else {
            match self.release(&mut run, &signers, answers) {
                Ok(out) => Ok(Some(out)),
                Err(why) => Err(why),
            }
        };
        self.go_on(run, next)
    }

    /// Sends the next step, or closes the list.
    fn go_on(&mut self, run: Run, next: Result<Option<Vec<Vec<u8>>>, Abort>) -> Result<Turn, Abort> {
        self.run = Some(run);
        if let Ok(Some(out)) = next {
            return Ok(Turn::Step(out));
        }
        self.abandon();
        next?;
        self.resume()
    }

    /// Whether T answers have this length, or some bytes less at the keepers.
    fn sized(&self, answers: &[Vec<u8>], len: usize, less: usize) -> Result<(), Abort> {
        let (p, mut good) = (&self.group.profile, answers.len() == self.group.profile.t);
        for j in 0..answers.len() {
            good &= answers[j].len() == len - if j <= p.terms.f { less } else { 0 };
        }
        if good { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// Keeps the challenge at position i. False if Pick fails.
    fn pick(&self, run: &mut Run, mu: &Digest, coin: &[u8], i: usize) -> bool {
        let keys = (&self.group, &self.table);
        let Some(x) = view::picked(keys, (mu, coin, &run.d), i, &run.positions[i].1.w) else { return false };
        run.picks.push(x);
        true
    }

    /// The coin for all signers, or None if Pick fails.
    fn number(&self, run: &mut Run, mu: &Digest, answers: &[Vec<u8>]) -> Result<Option<Vec<Vec<u8>>>, Abort> {
        self.sized(answers, 32, 0)?;
        let coin = xor(answers, 0, 32);
        let mut good = true;
        for i in 0..run.positions.len() {
            good = good && self.pick(run, mu, &coin, i);
        }
        if !good {
            return Ok(None);
        }
        run.d = view::number(&run.d, &coin, &run.picks);
        Ok(Some(vec![entry(view::NUMBER, &run.coin, &[&coin]); answers.len()]))
    }

    /// Takes the wrap off the points and MACs of a signer, and starts its chain.
    fn bare(&self, run: &mut Run, signer: usize, key: &[u8], wrapped: &[u8]) -> Vec<u8> {
        let (mut tail, each) = (wrapped.to_vec(), POINT * run.positions.len());
        let end = if rule::holds(self.without, rule::WRAPPED_MACS) { tail.len() } else { each };
        if rule::holds(self.without, rule::WRAP) {
            view::wrap(&run.d, signer, key, &mut tail[..end]);
        }
        run.chains.push(view::chain(&run.d, signer, key));
        tail
    }

    /// Appends the points of the other keepers and the sum of MACs for keeper j.
    fn give(&self, j: usize, (tails, each): (&[Vec<u8>], usize), macs: &[u8; 32], out: &mut Vec<u8>) {
        let given = view::given(&self.group.profile, j);
        for i in 0..self.group.profile.terms.f {
            out.extend_from_slice(&tails[given[i]][..each]);
        }
        out.extend_from_slice(macs);
        if !rule::holds(self.without, rule::OWN_POINT) {
            out.extend_from_slice(&tails[j][..each]);
        }
    }

    /// The numbers for all signers, and points and MACs for the keepers.
    fn release(&self, run: &mut Run, signers: &[usize], answers: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (p, n) = (&self.group.profile, run.positions.len());
        let (t, f, each) = (p.t, p.terms.f, POINT * n);
        if p.absent {
            return self.release_on(run, signers, answers);
        }
        self.sized(answers, 32 * (t + f + 1) + each, 32)?;
        let (keys, mut tails, mut macs) = (xor(answers, 0, 32 * t), Vec::new(), vec![[0u8; 32]; f + 1]);
        for j in 0..t {
            let tail = self.bare(run, signers[j], &keys[32 * j..32 * (j + 1)], &answers[j][32 * t..]);
            add_macs(&mut macs, j, &tail[each..]);
            tails.push(tail);
        }
        let (told, mut out) = (numbers(p, signers, &tails, n), Vec::with_capacity(t));
        run.asked = self.schedule.1.min(n);
        for j in 0..t {
            out.push(released(p, run, &told, &[]));
            if j <= f {
                self.give(j, (&tails, each), &macs[j], &mut out[j]);
            }
        }
        run.d = view::release(&run.d, run.asked, &told);
        Ok(out)
    }

    /// With absent holders: for each signer its key, and the polynomials through the points of the first f + 1.
    fn release_on(
        &self,
        run: &mut Run,
        signers: &[usize],
        answers: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Abort> {
        let (p, n) = (&self.group.profile, run.positions.len());
        let (t, f) = (p.t, p.terms.f);
        self.sized(answers, 32 * t + POINT * n, 0)?;
        let mut x = vec![Vec::new(); n];
        let (keys, mut out) = (xor(answers, 0, 32 * t), Vec::with_capacity(t));
        for j in 0..t {
            read_points(
                run,
                (signers[j], j <= f),
                &keys[32 * j..32 * (j + 1)],
                &answers[j][32 * t..],
                &mut x,
            );
        }
        let values = polynomials(p, signers, &x);
        run.asked = self.schedule.1.min(n);
        for j in 0..t {
            out.push(released(p, run, &keys[32 * j..32 * (j + 1)], &values));
        }
        run.d = view::release(&run.d, run.asked, &values);
        Ok(out)
    }

    /// The request for further bodies, or None at the end of the list.
    fn next(&self, run: &mut Run) -> Option<Vec<Vec<u8>>> {
        run.asked = self.schedule.1.min(run.positions.len() - run.opened);
        run.d = view::release(&run.d, run.asked, &[]);
        let out = entry(view::NEXT, &run.coin, &[&[run.asked as u8]]);
        if run.asked > 0 { Some(vec![out; self.group.profile.t]) } else { None }
    }

    /// Opens bodies in order. A pass gives the signature if valid, and keys only in a chain whose points fit.
    fn open(
        &mut self,
        run: &mut Run,
        signers: &[usize],
        mu: &Digest,
        answers: &[Vec<u8>],
    ) -> Result<Option<Passed>, Abort> {
        let p = self.group.profile;
        let (mut ends, mut out) = (vec![0], None);
        for b in 0..run.asked {
            ends.push(ends[b] + view::body_bytes(&p.on(run.positions[run.opened + b].1.slots)));
        }
        self.sized(answers, ends[run.asked], 0)?;
        self.counts.bodies += run.asked as u64;
        for b in 0..run.asked {
            if out.is_none() {
                out = self.body(run, (signers, mu), answers, (ends[b], ends[b + 1]));
            }
        }
        Ok(out)
    }

    /// Opens the next body, which lies between these places of the answers.
    fn body(
        &mut self,
        run: &mut Run,
        (signers, mu): (&[usize], &Digest),
        answers: &[Vec<u8>],
        (from, to): (usize, usize),
    ) -> Option<Passed> {
        let (i, mut parts, mut points) = (run.opened, Vec::with_capacity(answers.len()), Vec::new());
        let p = self.group.profile.on(run.positions[i].1.slots);
        let cut = 32 * p.t * (1 + p.chain as usize);
        for j in 0..p.t {
            parts.push(answers[j][from..to].to_vec());
            if p.chain {
                view::hide(&run.d, i, signers[j], &run.chains[j], &mut parts[j]);
            }
        }
        let keys = xor(&parts, 0, cut);
        for j in 0..if p.chain { p.t } else { p.terms.degree() + 1 } {
            points.push(parts[j][cut..].to_vec());
            view::lock(&run.d, i, signers[j], &keys[32 * j..32 * (j + 1)], &mut points[j]);
        }
        (run.opened, self.counts.tested) = (i + 1, self.counts.tested + 1);
        if let Some(z) = response(&p, signers, &points, &run.positions[i].1.e) {
            self.counts.passed += 1;
            let keys = if p.chain && sums::fit(&p, signers, &points) { Some(keys) } else { None };
            return Some((keys, self.finish(mu, &run.picks[i], &z)));
        }
        for j in 0..if p.chain { p.t } else { 0 } {
            let key = &keys[32 * (p.t + j)..][..32 * rule::holds(self.without, rule::NEXT_KEY) as usize];
            run.chains[j] = view::next(&run.chains[j], key);
        }
        None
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
    /// Of these rules it reads only NEXT_KEY and, unless absent is set, WRAP, WRAPPED_MACS and OWN_POINT.
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }

    /// Takes Commit on an ideal batch with this last digest.
    pub fn hold(&mut self, digest: &Digest, order: &Order, messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        self.add(digest, (order, &self.seat_of(order)?), messages)
    }

    /// Takes a free attempt and a free kit out of the stock, for a list by hand.
    pub fn draw(&mut self) -> (Name, Kept, Name) {
        let (name, kept) = self.attempts.remove(0);
        self.coins.retain(|x| *x != name);
        (name, kept, self.kits.remove(0))
    }
}
