//! An honest coordinator. It holds no secret.
use crate::Abort;
use crate::forms;
use crate::forms::Both;
use crate::forms::Enrolled;
use crate::hand;
use crate::hand::Handed;
use crate::key::Record;
use crate::order::Order;
use crate::profile::Holders;
use crate::profile::LONGEST;
use crate::profile::Profile;
use crate::rule;
use crate::signer::MOST_ENTRIES;
use crate::signer::told_bytes;
use crate::streams;
use crate::view;
use crate::view::Name;
use frazil::items::MOST;
use frazil::profile::PLACES;
use frazil::view::Picked;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use mldsa::verify::PublicKey;
use moulin_core::pick::OffsetTable;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::relay::Relay;
use seed_engine::wire;

/// How lists run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule {
    /// The positions that one step masks and opens, or 0 for a pipeline.
    pub width: usize,
    /// Whether Respond goes with each Answer.
    pub early: bool,
    /// The most positions of a list, and the least.
    pub length: usize,
    /// See length.
    pub least: usize,
}

/// What the coordinator wants next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Turn {
    /// This message goes to all signers, with their approval.
    List(Vec<u8>),
    /// This message goes to all signers.
    Step(Vec<u8>),
    /// The signature.
    Signed(Vec<u8>),
    /// The pool of these signers is too small for a list.
    Empty,
}

/// Counts for tests and benchmarks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Lists, Masks, Answers and passes.
    pub lists: u64,
    /// See lists.
    pub masked: u64,
    /// See lists.
    pub tested: u64,
    /// See lists.
    pub passed: u64,
    /// Attempts, kits and coins that were spent.
    pub spent: [u64; 3],
}

struct Batch {
    rid: Digest,
    order: Order,
    handed: Handed,
    /// The items that are not spent.
    left: usize,
}

/// What serves one set of signers.
struct Pool {
    signers: Holders,
    key: Enrolled,
    free: [Vec<Name>; 3],
    /// Entries that ride on a later List, the oldest first.
    owed: Vec<u8>,
}

struct Run {
    pool: usize,
    coin: Name,
    positions: Vec<[Name; 2]>,
    first: Digest,
    seeds: Vec<u8>,
    picks: Vec<Picked>,
    /// The told values by position, and the positions whose Open and Answer were asked.
    numbers: Vec<u64>,
    checks: Vec<Both>,
    asked: [usize; 2],
    /// The tokens of a pass, and the sum of the last responses.
    pass: Option<Both>,
    response: Vec<u32>,
    /// The entries that rode on List, which are owed again if it gets no answers.
    owed: Vec<u8>,
    /// The entries of the last message.
    last: Vec<(u8, usize)>,
}

/// The coordinator's state.
pub struct Coordinator {
    record: Record,
    terms: Terms,
    table: OffsetTable,
    verifier: PublicKey,
    schedule: Schedule,
    pools: Vec<Pool>,
    batches: Vec<Batch>,
    work: Option<(Order, Digest, Relay)>,
    turn: usize,
    message: Option<(usize, Digest)>,
    run: Option<Run>,
    /// The counts so far.
    pub counts: Counts,
    without: u64,
}

fn entry(kind: u8, coin: &Name, position: usize, told: &[u8], out: &mut Vec<u8>) {
    out.push(kind);
    out.extend_from_slice(&coin.short());
    out.push(position as u8);
    out.extend_from_slice(told);
}

/// Malformed unless each salt has 64 bytes.
fn digests(salts: &[Vec<u8>]) -> Result<Vec<Digest>, Abort> {
    let mut out = vec![[0; 64]; salts.len()];
    for i in 0..salts.len() {
        if salts[i].len() != 64 {
            return Err(Abort::Malformed);
        }
        out[i].copy_from_slice(&salts[i]);
    }
    Ok(out)
}

/// Puts the items of this kind from position from on ahead of the free ones, and appends the others to spent.
fn part(positions: &[[Name; 2]], kind: usize, from: usize, free: &mut Vec<Name>, spent: &mut Vec<Name>) {
    let mut ahead = Vec::with_capacity(positions.len() + free.len());
    for i in 0..positions.len() {
        if i >= from {
            ahead.push(positions[i][kind]);
        } else {
            spent.push(positions[i][kind]);
        }
    }
    ahead.extend_from_slice(free);
    *free = ahead;
}

/// b and the tokens for b among the sums under Answer.
fn showing(b: usize, tokens: &Both) -> Vec<u8> {
    let mut out = vec![b as u8];
    for i in 0..tokens.k.len() / 2 {
        tokens.k[2 * i + b].encode(&mut out);
    }
    out
}

/// Adds the part of an answer to Respond.
fn add_response(b: &[u8], z: &mut [u32]) -> Result<(), Abort> {
    let part = wire::take_residues(b, PLACES[0])?;
    for k in 0..z.len() {
        z[k] = ring::add(z[k], part[k]);
    }
    Ok(())
}

/// The same for another entry.
fn add_values(b: &[u8], sum: &mut Both) -> Result<(), Abort> {
    let part = hand::take(b, [sum.p.len(), sum.k.len()])?;
    sum.add(&part, &(1, K::ONE));
    Ok(())
}

/// Adds len bytes of an answer from place at on, which end the answer if last is set, unless an earlier one was refused.
fn add_part(
    before: Result<(), Abort>,
    answer: &[u8],
    (kind, at, len, last): (u8, usize, usize, bool),
    sum: &mut Both,
    z: &mut [u32],
) -> Result<(), Abort> {
    before?;
    if answer.len() < at + len || (last && answer.len() != at + len) {
        return Err(Abort::Malformed);
    }
    if kind == view::RESPOND {
        add_response(&answer[at..at + len], z)
    } else {
        add_values(&answer[at..at + len], sum)
    }
}

impl Run {
    /// Asks for Respond, Answer and Open as the schedule says, and gives the number of Masks that are due.
    fn ask(&mut self, s: &Schedule) -> usize {
        let ([opened, answered], masked, piped) = (self.asked, self.picks.len(), (s.width == 0) as usize);
        let (mut masks, mut opens) = (0, 0);
        if self.pass.is_some() {
            self.last.push((view::RESPOND, answered - 1));
        } else if answered < opened {
            self.last.push((view::ANSWER, answered));
            if s.early {
                self.last.push((view::RESPOND, answered));
            }
            self.asked[1] += 1;
            (masks, opens) = (piped, piped * (masked - opened));
        } else if opened < masked {
            (masks, opens) = (piped, masked - opened);
        } else {
            masks = s.width.max(1);
        }
        self.open(opens);
        masks
    }

    /// Asks for Open at the next positions.
    fn open(&mut self, count: usize) {
        for _ in 0..count {
            self.last.push((view::OPEN, self.asked[0]));
            self.asked[0] += 1;
        }
    }

    /// What an entry tells.
    fn told(&self, kind: u8, i: usize) -> Vec<u8> {
        let mut out = Vec::new();
        if kind == view::OPEN {
            wire::put_wide(&mut out, &self.numbers[i..i + 1], 49);
        } else if kind == view::ANSWER {
            hand::put(&self.checks[i], &mut out);
        }
        out
    }

    /// Appends the entries that were asked for.
    fn tell(&self, out: &mut Vec<u8>) {
        for e in 0..self.last.len() {
            let (kind, i) = self.last[e];
            entry(kind, &self.coin, i, &self.told(kind, i), out);
        }
    }
}

/// The message of Take for each signer.
fn takes(handed: &Handed) -> Vec<Vec<u8>> {
    let mut all = Vec::new();
    for y in 0..handed.attempts.len() {
        all.extend_from_slice(&commitment(&handed.attempts[y].w));
        all.extend_from_slice(&handed.attempts[y].shown);
    }
    for i in 0..handed.coins.len() {
        all.extend_from_slice(&handed.coins[i]);
    }
    let mut out = vec![all; handed.macs.len()];
    for j in 0..out.len() {
        out[j].extend_from_slice(&handed.macs[j]);
    }
    out
}

/// Appends the items of one kind of a batch.
fn fill(free: &mut Vec<Name>, rid: &Digest, kind: usize, count: usize) {
    for index in 0..count {
        free.push(Name { rid: *rid, kind: kind as u8, index });
    }
}

/// Takes the next free attempts and kits, and appends their short names.
fn pull(free: &mut [Vec<Name>; 3], count: usize, out: &mut Vec<u8>) -> Vec<[Name; 2]> {
    let mut positions = Vec::new();
    for _ in 0..count {
        let names = [free[0].remove(0), free[1].remove(0)];
        out.extend_from_slice(&names[0].short());
        out.extend_from_slice(&names[1].short());
        positions.push(names);
    }
    positions
}

/// Takes the newest entries out, up to this many.
fn newest(p: &Profile, owed: &mut Vec<u8>, most: usize) -> Vec<u8> {
    let (mut starts, mut at) = (Vec::new(), 0);
    while at < owed.len() {
        starts.push(at);
        at += 12 + told_bytes(p, owed[at]);
    }
    owed.split_off(if starts.len() > most { starts[starts.len() - most] } else { 0 })
}

impl Coordinator {
    /// Order unless the terms and the schedule fit, and Malformed if the key does not expand.
    pub fn new(record: &Record, terms: &Terms, schedule: Schedule) -> Result<Coordinator, Abort> {
        let Some(verifier) = PublicKey::expand(MlDsa65, record.group.pk()) else {
            return Err(Abort::Malformed);
        };
        if !record.profile.fits(terms) {
            return Err(Abort::Order);
        }
        let mut out = Coordinator {
            record: record.clone(),
            terms: *terms,
            table: frazil::view::offsets(&record.group),
            verifier,
            schedule,
            pools: Vec::new(),
            batches: Vec::new(),
            work: None,
            turn: 0,
            message: None,
            run: None,
            counts: Counts::default(),
            without: 0,
        };
        out.reschedule(schedule)?;
        Ok(out)
    }

    /// The schedule.
    pub fn schedule(&self) -> Schedule {
        self.schedule
    }

    /// Another schedule. Order unless 1 <= least <= length <= 16 and the width is at most 16.
    pub fn reschedule(&mut self, s: Schedule) -> Result<(), Abort> {
        if s.least == 0 || s.least > s.length || s.length > LONGEST || s.width > LONGEST {
            return Err(Abort::Order);
        }
        self.schedule = s;
        Ok(())
    }

    fn pool(&self, signers: Holders) -> Result<usize, Abort> {
        let mut out = Err(Abort::Order);
        for i in 0..self.pools.len() {
            if self.pools[i].signers == signers {
                out = Ok(i);
            }
        }
        out
    }

    /// Takes the rows of all helpers for the enrolment of these signers.
    pub fn enrolled(&mut self, signers: Holders, messages: &[Vec<u8>]) -> Result<(), Abort> {
        if !self.record.profile.admits(signers) || self.pool(signers).is_ok() {
            return Err(Abort::Order);
        }
        let key = hand::enrolled(&self.record.profile, signers, messages)?;
        self.pools.push(Pool { signers, key, free: [Vec::new(), Vec::new(), Vec::new()], owed: Vec::new() });
        Ok(())
    }

    /// A batch with these attempts, and the kits and coins that they need in the mean under the schedule.
    pub fn order(&self, signers: Holders, attempts: usize, short: bool) -> Result<Order, Abort> {
        let (pool, s, slots) = (&self.pools[self.pool(signers)?], self.schedule, self.record.profile.slots());
        if attempts > MOST[0] {
            return Err(Abort::Order);
        }
        let used = (pool.free[0].len() + attempts + 1).saturating_sub(s.least);
        // Kits for 32 attempts, from runs: a list that passes leaves masked kits behind. Lists take 5 coins for 8.
        let kits = (used * if s.width == 0 { 72 } else { 18 + 15 * s.width }).div_ceil(32) + s.least;
        let kits =
            (kits.saturating_sub(pool.free[1].len()).div_ceil(slots) * slots).min(MOST[1] / slots * slots);
        let coins = (used * 5).div_ceil(8).saturating_sub(pool.free[2].len()).min(MOST[2]);
        Ok(Order { counts: [attempts, kits, coins], short, turn: self.turn, signers })
    }

    /// The request of a batch, from the salts of all helpers and then of the signers.
    pub fn request(&mut self, order: &Order, salts: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (p, group) = (&self.record.profile, &self.record.group);
        if salts.len() != p.m + p.t || !order.fits(p) || self.pool(order.signers).is_err() {
            return Err(Abort::Order);
        }
        let mut all = digests(salts)?;
        let body = order.encode(all.split_off(p.m).as_flattened());
        let preparers = p.inner.all();
        let request =
            Request { kid: self.record.kid, setup: group.setup, preparers, outsiders: 0, body, salts: all };
        let (plan, rid) = (frazil::batch::plan(&p.inner, &self.terms, &order.inner())?, request.name(&[]));
        self.work = Some((*order, rid, Relay::new(plan, &rid)));
        Ok(request.encode())
    }

    /// The replies to a round of the batch, and whether they answer Verdict.
    pub fn batch(&mut self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, bool), Abort> {
        let Some((_, _, relay)) = &mut self.work else { return Err(Abort::Order) };
        let out = relay.round(messages)?;
        Ok((out, relay.ended()))
    }

    /// Takes the hand-offs of all helpers, and gives the message of Take for each signer. The batch in work ends here in
    /// any case. Used if a held batch has its short name.
    pub fn handed(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some((order, rid, relay)) = self.work.take() else { return Err(Abort::Order) };
        if relay.ended() { self.add(&rid, &order, messages) } else { Err(Abort::Order) }
    }

    fn add(&mut self, rid: &Digest, order: &Order, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (pool, handed) = (self.pool(order.signers)?, hand::add(&self.record.profile, order, messages)?);
        let mut held = false;
        for b in 0..self.batches.len() {
            held |= self.batches[b].rid[..8] == rid[..8];
        }
        if held {
            return Err(Abort::Used);
        }
        let out = takes(&handed);
        for kind in 0..3 {
            fill(&mut self.pools[pool].free[kind], rid, kind, order.counts[kind]);
        }
        let left = order.counts[0] + order.counts[1] + order.counts[2];
        self.batches.push(Batch { rid: *rid, order: *order, handed, left });
        self.turn = (self.turn + order.counts[0]) % self.record.profile.m;
        Ok(out)
    }

    /// Gives up the batch in work.
    pub fn fail(&mut self) {
        self.work = None;
    }

    /// Drops all items, as after a restart of a signer. Enrolments stay.
    pub fn discard(&mut self) {
        for i in 0..self.pools.len() {
            (self.pools[i].free, self.pools[i].owed) = ([Vec::new(), Vec::new(), Vec::new()], Vec::new());
        }
        (self.batches, self.run, self.message) = (Vec::new(), None, None);
    }

    /// Drops the items of these signers, and gives the messages that end their lists and spend their batches. Order
    /// while a list is open.
    pub fn retire(&mut self, signers: Holders) -> Result<Vec<Vec<u8>>, Abort> {
        let at = self.pool(signers)?;
        if self.run.is_some() {
            return Err(Abort::Order);
        }
        for b in 0..self.batches.len() {
            if self.batches[b].order.signers == signers {
                self.batches[b].left = 0;
            }
        }
        self.pools[at].free = [Vec::new(), Vec::new(), Vec::new()];
        self.sweep(at);
        let mut out = Vec::new();
        while !self.pools[at].owed.is_empty() {
            out.push(newest(&self.record.profile, &mut self.pools[at].owed, MOST_ENTRIES));
        }
        Ok(out)
    }

    /// Drops the batches that are used up, and owes the signers of this pool a Spend for each.
    fn sweep(&mut self, at: usize) {
        let mut b = 0;
        while b < self.batches.len() {
            if self.batches[b].left == 0 {
                let name = Name { rid: self.batches.remove(b).rid, kind: 0, index: 0 };
                entry(view::SPEND, &name, 3, &[], &mut self.pools[at].owed);
            } else {
                b += 1;
            }
        }
    }

    fn of(&self, name: &Name) -> &Batch {
        let mut at = 0;
        while self.batches[at].rid != name.rid {
            at += 1;
        }
        &self.batches[at]
    }

    /// Begins to sign. Order while a list is open, or with no enrolment of these signers.
    pub fn begin(&mut self, signers: Holders, ctx: &[u8], message: &[u8]) -> Result<Turn, Abort> {
        let Some(mu) = mldsa::hash::mu(self.record.group.tr(), ctx, message) else {
            return Err(Abort::Order);
        };
        if self.run.is_some() {
            return Err(Abort::Order);
        }
        self.message = Some((self.pool(signers)?, mu));
        self.resume()
    }

    /// Starts a list on the message of begin.
    pub fn resume(&mut self) -> Result<Turn, Abort> {
        let (Some((at, mu)), None) = (self.message, &self.run) else { return Err(Abort::Order) };
        let pool = &mut self.pools[at];
        let count = self.schedule.length.min(pool.free[0].len()).min(pool.free[1].len());
        if count < self.schedule.least || pool.free[2].is_empty() {
            return Ok(Turn::Empty);
        }
        let owed = newest(&self.record.profile, &mut pool.owed, MOST_ENTRIES - 1);
        let (coin, mut out) = (pool.free[2].remove(0), owed.clone());
        out.extend_from_slice(&[view::LIST, count as u8]);
        out.extend_from_slice(&coin.short());
        let (positions, signers) = (pull(&mut pool.free, count, &mut out), pool.signers);
        let first = self.first(signers, &mu, &coin, &positions);
        self.run = Some(Run {
            pool: at,
            coin,
            positions,
            first,
            seeds: Vec::new(),
            picks: Vec::new(),
            numbers: Vec::new(),
            checks: Vec::new(),
            asked: [0; 2],
            pass: None,
            response: Vec::new(),
            owed,
            last: vec![(view::LIST, 0)],
        });
        self.counts.lists += 1;
        Ok(Turn::List(out))
    }

    /// d_1 of a list.
    fn first(&self, signers: Holders, mu: &Digest, coin: &Name, positions: &[[Name; 2]]) -> Digest {
        let mut digests = Vec::new();
        for i in 0..positions.len() {
            let w = commitment(&self.of(&positions[i][0]).handed.attempts[positions[i][0].index].w);
            digests.push((view::attempt(&positions[i][0], &w), positions[i][1]));
        }
        view::list(&self.record, (signers, mu), (coin, &self.of(coin).handed.coins[coin.index]), &digests)
    }

    /// Gives up the open list, and owes the signers a Close.
    pub fn abandon(&mut self) {
        if let Some(run) = self.run.take() {
            self.end(&run, None);
        }
    }

    /// Ends a list, with the accept tokens of a pass at the last answered position.
    fn end(&mut self, run: &Run, pass: Option<&Both>) {
        let (pool, mut spent) = (&mut self.pools[run.pool], vec![run.coin]);
        let mut from = [run.positions.len(); 2];
        if run.seeds.is_empty() {
            pool.owed.extend_from_slice(&run.owed);
        }
        if let Some(tokens) = pass {
            entry(view::SHOW, &run.coin, run.asked[1] - 1, &showing(1, tokens), &mut pool.owed);
            from = [run.asked[1], run.picks.len()];
        } else {
            entry(view::CLOSE, &run.coin, 0, &[], &mut pool.owed);
        }
        part(&run.positions, 0, from[0], &mut pool.free[0], &mut spent);
        part(&run.positions, 1, from[1], &mut pool.free[1], &mut spent);
        for i in 0..spent.len() {
            self.spend(&spent[i]);
        }
        self.sweep(run.pool);
    }

    /// Counts an item as spent.
    fn spend(&mut self, name: &Name) {
        self.counts.spent[name.kind as usize] += 1;
        for b in 0..self.batches.len() {
            self.batches[b].left -= (self.batches[b].rid == name.rid) as usize;
        }
    }

    /// Takes the answers of all signers. At a refusal it gives up the list.
    pub fn round(&mut self, answers: &[Vec<u8>]) -> Result<Turn, Abort> {
        let Some(mut run) = self.run.take() else { return Err(Abort::Order) };
        match self.read(&mut run, answers) {
            Ok(out) => self.next(run, out),
            Err(why) => {
                self.end(&run, None);
                Err(why)
            }
        }
    }

    /// Adds the answers up. It gives the entries that pass a reply on.
    fn read(&mut self, run: &mut Run, answers: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (mut at, mut out) = (Ok(0), Vec::new());
        if answers.len() != self.record.profile.t {
            return Err(Abort::Order);
        }
        for e in 0..run.last.len() {
            at = self.sum(at, run, e, answers, &mut out);
        }
        at?;
        Ok(out)
    }

    /// Its own value of the form of an entry.
    fn own(&self, run: &Run, kind: u8, i: usize) -> Both {
        let (p, key, [attempt, kit]) = (&self.record.profile, &self.pools[run.pool].key, run.positions[i]);
        let (kept, kit) =
            (&self.of(&attempt).handed.attempts[attempt.index], &self.of(&kit).handed.kits[kit.index]);
        match kind {
            view::LIST => Both::zeros([0, p.keepers()]),
            view::MASK => {
                Both { p: vec![forms::mask(&run.picks[i].pick, &kept.u[0], key, &kit[0])], k: Vec::new() }
            }
            view::OPEN => forms::open(p, &run.picks[i].pick, run.numbers[i], &kept.u[1], key, kit),
            view::ANSWER => forms::answer(p, &run.checks[i], kit),
            _ => Both::default(),
        }
    }

    /// Adds up the answers to entry number e from place before on, and gives the next place.
    fn sum(
        &mut self,
        before: Result<usize, Abort>,
        run: &mut Run,
        e: usize,
        answers: &[Vec<u8>],
        out: &mut Vec<u8>,
    ) -> Result<usize, Abort> {
        let (at, (kind, i), last) = (before?, run.last[e], e + 1 == run.last.len());
        let (mut sum, mut z, mut result) = (self.own(run, kind, i), vec![0; PLACES[0]], Ok(()));
        let lens = [sum.p.len(), sum.k.len()];
        let len = if kind == view::RESPOND { wire::bytes(PLACES[0], 23) } else { hand::bytes(lens) };
        for j in 0..answers.len() {
            result = add_part(result, &answers[j], (kind, at, len, last), &mut sum, &mut z);
        }
        result?;
        self.note(run, (kind, i), (sum, z), out)?;
        Ok(at + len)
    }

    /// Keeps the sums of an entry, and appends the entry that passes them on.
    fn note(
        &mut self,
        run: &mut Run,
        (kind, i): (u8, usize),
        (sum, z): (Both, Vec<u32>),
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        match kind {
            view::LIST => {
                hand::put(&sum, &mut run.seeds);
                entry(view::SEEDS, &run.coin, 0, &run.seeds, out);
            }
            view::MASK => run.numbers.push(sum.p[0]),
            view::OPEN => run.checks.push(sum),
            view::ANSWER => return self.judge(run, i, sum, out),
            _ => run.response = z,
        }
        Ok(())
    }

    /// Keeps the tokens of a pass, or shows those of a refusal.
    fn judge(&mut self, run: &mut Run, i: usize, mut sum: Both, out: &mut Vec<u8>) -> Result<(), Abort> {
        let b = self.verdict(&run.positions[i][0], &mut sum)?;
        self.counts.tested += 1;
        if b == 1 {
            run.pass = Some(sum);
        } else {
            entry(view::SHOW, &run.coin, i, &showing(0, &sum), out);
        }
        Ok(())
    }

    /// Removes the wraps, and reads the verdict from the commitments. Test if no token fits.
    fn verdict(&self, name: &Name, sum: &mut Both) -> Result<usize, Abort> {
        let (batch, kid, mut fits) = (self.of(name), &self.record.kid, [true; 2]);
        let (keepers, kept) = (
            self.record.profile.keepers_of(batch.order.turn, name.index),
            &batch.handed.attempts[name.index],
        );
        if rule::holds(self.without, rule::WRAPS) {
            sum.add(&kept.wraps, &(1, K::ONE));
            for k in 0..keepers.len() {
                streams::mix_k(
                    &mut streams::wrap(kid, name, keepers[k], &sum.p[6 * k..6 * k + 6]),
                    &mut sum.k,
                );
            }
        }
        for k in 0..sum.k.len() {
            let shown = streams::show(kid, name, keepers[k / 2], k % 2, &sum.k[k]);
            fits[k % 2] &= shown == kept.shown[32 * k..32 * (k + 1)];
        }
        if fits[0] || fits[1] { Ok(fits[1] as usize) } else { Err(Abort::Test) }
    }

    /// The next message, after these entries.
    fn next(&mut self, mut run: Run, out: Vec<u8>) -> Result<Turn, Abort> {
        let Some((_, mu)) = self.message else { return Err(Abort::Order) };
        let responded = run.last.contains(&(view::RESPOND, run.asked[1].wrapping_sub(1)));
        run.last.clear();
        if responded && let Some(tokens) = &run.pass {
            return self.passed(&run, tokens, &mu);
        }
        self.further(run, &mu, out)
    }

    /// Ends a list that has passed, with its signature or a new list.
    fn passed(&mut self, run: &Run, tokens: &Both, mu: &Digest) -> Result<Turn, Abort> {
        let signature = self.finish(run, tokens, mu);
        self.counts.passed += 1;
        self.end(run, Some(tokens));
        let Some(x) = signature else { return self.resume() };
        self.message = None;
        Ok(Turn::Signed(x))
    }

    /// Asks for the next steps, or ends a list that has none.
    fn further(&mut self, mut run: Run, mu: &Digest, mut out: Vec<u8>) -> Result<Turn, Abort> {
        let open = run.asked[1] < run.positions.len() || run.pass.is_some();
        let masks = run.ask(&self.schedule);
        let picked = self.pick(&mut run, mu, masks);
        if !open || !picked {
            self.end(&run, None);
            return self.resume();
        }
        run.tell(&mut out);
        self.run = Some(run);
        Ok(Turn::Step(out))
    }

    /// Asks for Mask at the next positions. False if Pick fails at one of them.
    fn pick(&mut self, run: &mut Run, mu: &Digest, masks: usize) -> bool {
        let (masked, coin) = (run.picks.len(), view::coin(&self.record, &run.coin, &run.seeds));
        let mut good = true;
        for i in masked..run.positions.len().min(masked + masks) {
            let (name, keys) = (run.positions[i][0], (&self.record.group, &self.table));
            let w = &self.of(&name).handed.attempts[name.index].w;
            let o = frazil::view::picked(keys, (mu, &coin, &run.first), i, w);
            #[cfg(feature = "lab")]
            let o = o.filter(|_| rule::holds(self.without, rule::PICK) || i != 1);
            if let Some(x) = o {
                run.picks.push(x);
                run.last.push((view::MASK, i));
                self.counts.masked += 1;
            } else {
                good = false;
            }
        }
        good
    }

    /// The signature, if the format holds and Verify accepts.
    fn finish(&self, run: &Run, tokens: &Both, mu: &Digest) -> Option<Vec<u8>> {
        let (name, picked) = (run.positions[run.asked[1] - 1][0], &run.picks[run.asked[1] - 1]);
        let (batch, mut z) = (self.of(&name), run.response.clone());
        let keepers = self.record.profile.keepers_of(batch.order.turn, name.index);
        forms::respond(&picked.pick, &self.pools[run.pool].key.s1, &mut z);
        for k in 0..keepers.len() {
            let both = (&tokens.p[6 * k..6 * k + 6], &tokens.k[2 * k + 1]);
            let mut s = streams::cover(&self.record.kid, &name, keepers[k], both, self.without);
            streams::mix_q(&mut s, &mut z, true);
        }
        let (mut sum, mut high, mut out) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; MlDsa65.sig_len()]);
        for i in 0..PLACES[0] {
            let y = ring::add(batch.handed.attempts[name.index].y[i], picked.shift[i]);
            sum[i / 256][i % 256] = ring::add(z[i], y);
        }
        for i in 0..PLACES[1] {
            high[i / 256][i % 256] = picked.pick.w1[i] as u32;
        }
        let good = self.verifier.assemble(&picked.pick.ctilde, &sum, &high, &mut out);
        if good && self.verifier.verify_mu(mu, &out) { Some(out) } else { None }
    }

    /// Leaves some rules out.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }

    /// Takes hand-offs under a name that the test gives.
    #[cfg(feature = "lab")]
    pub fn hold(&mut self, rid: &Digest, order: &Order, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.add(rid, order, messages)
    }
}

/// The bytes of a commitment.
fn commitment(w: &[u16]) -> Vec<u8> {
    let (mut values, mut out) = (vec![0; w.len()], Vec::with_capacity(view::COMMITMENT));
    for i in 0..w.len() {
        values[i] = w[i] as u32;
    }
    wire::put_values(&mut out, &values, 14);
    out
}
