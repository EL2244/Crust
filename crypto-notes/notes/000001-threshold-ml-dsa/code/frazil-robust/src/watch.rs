//! The coordinator's part ahead of the message.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::audit;
use crate::audit::Opening as Opened;
use crate::audit::Sums;
use crate::audit::Weights;
use crate::batch;
use crate::batch::Layout;
use crate::batch::Opening;
use crate::case;
use crate::case::Rows;
use crate::commit;
use crate::commit::At;
use crate::dead::Aid;
use crate::items::Name;
use crate::items::Order;
use crate::items::Source;
use crate::items::Told;
use crate::items::upto;
use crate::letter;
use crate::letter::Reader;
use crate::rule;
use frazil::view;
use seed_engine::Set;
use seed_engine::firm::Data;
use seed_engine::firm::Fault;
use seed_engine::firm::account::Sheet;
use seed_engine::firm::claims::Roster;
use seed_engine::firm::dispute;
use seed_engine::firm::dispute::Basic;
use seed_engine::firm::dispute::Search;
use seed_engine::firm::fit;
use seed_engine::firm::tally::Birth;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::program::Ring;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::wire;
use zeroize::Zeroizing;

/// What is kept of an attempt.
pub struct Kept {
    /// The sum e.
    pub e: Vec<u32>,
    /// The commitment and d_a.
    pub w: Vec<u16>,
    /// See w.
    pub d: Digest,
    /// The reply e_u.
    pub shown: Vec<u32>,
}

/// The items of a batch whose audit has ended with no name.
pub struct Stored {
    /// The last digest of the batch.
    pub digest: Digest,
    /// Its source.
    pub source: Source,
    /// The attempts, with none at audited ones.
    pub attempts: Vec<Option<Kept>>,
    /// The terms of the kits.
    pub kits: Vec<Told>,
}

/// A call for accounts.
pub struct Inquiry {
    /// The provers, and the body of the call to them.
    pub provers: Set,
    /// See provers.
    pub ask: Vec<u8>,
    /// The case, and what holders get beside it, which the case names by a digest.
    pub case: Vec<u8>,
    /// See case.
    pub beside: Vec<u8>,
    /// The public rows of each prover, rising.
    pub shadows: Vec<Sheet>,
    /// The run for u, which gives them one at a time.
    pub run: Option<(Box<Relay>, Rows)>,
}

impl Inquiry {
    /// With no case yet.
    pub fn new(provers: Set, ask: Vec<u8>) -> Inquiry {
        Inquiry { provers, ask, case: Vec::new(), beside: Vec::new(), shadows: Vec::new(), run: None }
    }

    /// Takes the case with the public rows of the next prover. False if they were refused.
    #[must_use]
    pub fn add(&mut self, made: Result<(Vec<u8>, Sheet), Abort>) -> bool {
        let Ok((case, shadow)) = made else { return false };
        self.case = case;
        self.shadows.push(shadow);
        true
    }

    /// Whether each prover has a shadow, since these are matched by position. A run forms rows by prover instead.
    pub fn whole(&self) -> bool {
        self.run.is_some() || self.shadows.len() == self.provers.count_ones() as usize
    }

    /// The public rows of prover j, the last one that was not taken.
    pub fn last(&mut self, j: usize) -> Result<Sheet, Abort> {
        match &mut self.run {
            Some((relay, rows)) => rows.sheet(j, None, &**relay),
            None => self.shadows.pop().ok_or(Abort::Order),
        }
    }
}

/// What follows in a batch.
pub enum Next {
    /// A part of this kind to these holders, with one body for each or one for all.
    Send(u8, Set, Vec<Vec<u8>>),
    /// The same, after these parts to the preparers.
    After(Vec<(u8, Vec<Vec<u8>>)>, u8, Set, Vec<Vec<u8>>),
    /// The items, and the body of the part that gives the commitments to all preparers.
    Done(Box<Stored>, Vec<u8>),
    /// Accounts follow, and end the batch. The parts go to the provers first.
    Accounts(Vec<(u8, Vec<Vec<u8>>)>, Box<Inquiry>),
    /// The batch ends with named and late holders.
    End(Set, Set),
}

/// How far the batch has come.
pub enum Stage {
    /// The batch runs. The flag says that the preimages come next.
    Batch(Box<Relay>, Layout, bool),
    /// The search in a dead batch, with the holders that were asked.
    Dead(Box<Search>, Aid, Set),
    /// The run for u is under way.
    Run(Box<Relay>, Opening),
    /// Commit and (A1) come next.
    Passed,
    /// The sums come next, on these bytes.
    Sums([u8; 32]),
    /// The points of single keys come next.
    Keys,
    /// Nothing comes.
    Over,
}

/// One batch, from the request to the end of its audit.
pub struct Watch {
    pub source: Source,
    pub terms: Terms,
    pub stage: Stage,
    coins: Zeroizing<[u8; 32]>,
    /// The last digests of the batch and of the run.
    pub digest: Digest,
    pub last: Digest,
    roots: Vec<Digest>,
    /// The descriptions of the nonces, e_u and the terms of the kits.
    pub described: Vec<Vec<u8>>,
    pub shown: Vec<Vec<u32>>,
    pub kits: Vec<Told>,
    /// The audited attempts, what the members have opened, and the sums e and commitments of the others. Until the set is
    /// drawn, the first attempts stand in its place and keep its size.
    pub audited: Vec<usize>,
    opened: Vec<Vec<Opened>>,
    sums: Vec<Option<(Vec<u32>, Vec<u16>)>>,
    pub without: u64,
}

/// A uniform set of size attempts among count, rising. It branches on the bytes that it draws.
fn choose(coins: &[u8; 32], rid: &Digest, count: usize, size: usize) -> Vec<usize> {
    let (mut s, mut out) = (hash::prf(coins, "frazil-robust/audited", &[rid]), Vec::new());
    while out.len() < size {
        let x = ct::open(s.byte()) as usize & (count.next_power_of_two() - 1);
        if x < count && !audit::has(&out, x) {
            out.push(x);
        }
    }
    out.sort_unstable();
    out
}

fn ended(fault: Fault) -> Next {
    match fault {
        Fault::Named(set) => Next::End(set, 0),
        Fault::Late(set) => Next::End(0, set),
        Fault::Order => Next::End(0, 0),
    }
}

/// The answer of holder j, if it came.
fn came(got: &[Option<Vec<u8>>], j: usize) -> Option<Vec<u8>> {
    match got.get(j) {
        Some(Some(x)) => Some(x.clone()),
        _ => None,
    }
}

/// The answers of these holders, with an empty one for each that is late, and the late holders.
fn gather(got: &[Option<Vec<u8>>], all: &[usize]) -> (Vec<Vec<u8>>, Set) {
    let (mut messages, mut late) = (Vec::new(), 0);
    for i in 0..all.len() {
        match came(got, all[i]) {
            Some(x) => messages.push(x),
            None => {
                messages.push(Vec::new());
                late |= 1 << all[i];
            }
        }
    }
    (messages, late)
}

/// What follows if these holders are late.
fn beside(next: Next, late: Set) -> Next {
    match next {
        Next::End(named, more) => Next::End(named & !late, more | late),
        next => {
            if late != 0 {
                Next::End(0, late)
            } else {
                next
            }
        }
    }
}

/// The replies of a round, or the end of the batch. bad are senders that were named before.
fn replied(taken: Result<Vec<Vec<u8>>, Fault>, bad: Set) -> Result<Vec<Vec<u8>>, Next> {
    match taken {
        Err(Fault::Named(set)) => Err(Next::End(set | bad, 0)),
        Err(fault) => Err(if bad != 0 { Next::End(bad, 0) } else { ended(fault) }),
        Ok(replies) => {
            if bad != 0 {
                Err(Next::End(bad, 0))
            } else {
                Ok(replies)
            }
        }
    }
}

/// Takes root bytes off a preimage.
fn cut_root(message: &mut Vec<u8>, root: usize) -> Digest {
    let mut out = [0; 64];
    out[..root].copy_from_slice(&message.split_off(32));
    out
}

/// A round of the run for u. The reply to the first one ends with the audited set.
fn run_round(relay: &mut Relay, messages: &[Vec<u8>], set: &[u8]) -> Result<Vec<Vec<u8>>, Fault> {
    if relay.views().len() < 2 { relay.round_with(messages, set) } else { relay.round_firm(messages) }
}

/// What the members of one attempt have sent at their pass.
struct Members {
    terms: Vec<[Vec<u32>; 2]>,
    opened: Vec<Opened>,
}

impl Members {
    /// Reads (A1) of member j, and appends its leaf. False if it is malformed.
    fn opening(&mut self, (group, at, j): (&Group, &At, usize), b: &[u8], leaves: &mut Vec<Digest>) -> bool {
        let Ok(x) = Opened::take(&group.profile, at, j, b) else { return false };
        let again = at.form(group, j, (&x.centres[0], &x.centres[1], &x.mask), &x.keys);
        leaves.push(at.leaf(j, &x.salt, &again));
        self.opened.push(x);
        true
    }

    /// The same for its salt and its Commit.
    fn commit(&mut self, (group, at, j): (&Group, &At, usize), b: &[u8], leaves: &mut Vec<Digest>) -> bool {
        let (salt, message) = b.split_at(32);
        leaves.push(at.leaf(j, salt, message));
        let Ok(x) = at.read(&group.profile, j, message) else { return false };
        self.terms.push(x);
        true
    }

    /// One of these, on len bytes of a message from byte from on.
    fn read(
        &mut self,
        (group, at, j): (&Group, &At, usize),
        (message, from, len): (&[u8], usize, usize),
        audited: bool,
        leaves: &mut Vec<Digest>,
    ) -> bool {
        if message.len() < from + len {
            false
        } else if audited {
            self.opening((group, at, j), &message[from..from + len], leaves)
        } else {
            self.commit((group, at, j), &message[from..from + len], leaves)
        }
    }
}

/// How far the messages of a pass are read: by rank the next byte and the leaves, and the senders with a fault.
struct Reading {
    from: Vec<usize>,
    leaves: Vec<Vec<Digest>>,
    bad: Set,
}

impl Reading {
    /// Reads the part of preparer j, which has this rank.
    fn part(
        &mut self,
        (group, at, audited): (&Group, &At, bool),
        (rank, j): (usize, usize),
        message: &[u8],
        members: &mut Members,
    ) {
        let p = &group.profile;
        let len = if audited { Opened::bytes(p, at, j) } else { 32 + at.bytes(p, j) };
        if at.sends(1, j) && (self.bad >> j) & 1 == 0 {
            let bytes = (message, self.from[rank], len);
            let good = members.read((group, at, j), bytes, audited, &mut self.leaves[rank]);
            self.bad |= (!good as Set) << j;
        }
        self.from[rank] += len * at.sends(1, j) as usize;
    }

    /// The same for all preparers.
    fn attempt(
        &mut self,
        (group, at, audited): (&Group, &At, bool),
        all: &[usize],
        messages: &[Vec<u8>],
    ) -> Members {
        let mut out = Members { terms: Vec::new(), opened: Vec::new() };
        for j in 0..all.len() {
            self.part((group, at, audited), (j, all[j]), &messages[j], &mut out);
        }
        out
    }
}

/// The sums on audited attempt number i among count, if the message has this form.
fn sums_in(p: &Profile, message: &[u8], i: usize, count: usize) -> Option<Sums> {
    let each = Sums::bytes(p);
    if message.len() != each * count {
        return None;
    }
    Sums::take(p, &message[each * i..each * (i + 1)]).ok()
}

/// The sums on all of them that have this form.
fn all_sums(p: &Profile, message: &[u8], count: usize) -> Vec<Sums> {
    let (each, mut out) = (Sums::bytes(p), Vec::new());
    for i in 0..count {
        if let Ok(x) = Sums::take(p, &message[each * i..each * (i + 1)]) {
            out.push(x);
        }
    }
    out
}

/// The points of count single keys in all messages of this length, and their senders.
fn points(messages: &[Vec<u8>], all: &[usize], count: usize) -> (Vec<Data>, Set) {
    let (mut out, mut from) = (Vec::new(), 0);
    for j in 0..all.len() {
        if messages[j].len() == 32 * count {
            from |= 1 << all[j];
            out.push(Data::K(audit::elements(&messages[j])));
        }
    }
    (out, from)
}

/// Appends a commitment.
fn put_commitment(w: &[u16], out: &mut Vec<u8>) {
    let mut wide = Vec::with_capacity(w.len());
    for i in 0..w.len() {
        wide.push(w[i] as u32);
    }
    wire::put_values(out, &wide, 14);
}

/// Byte strings in a row.
fn in_a_row(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..parts.len() {
        out.extend_from_slice(&parts[i]);
    }
    out
}

impl Watch {
    fn of(terms: &Terms, source: Source, stage: Stage, audited: usize, coins: &[u8; 32]) -> Watch {
        Watch {
            source,
            terms: *terms,
            stage,
            coins: Zeroizing::new(*coins),
            digest: [0; 64],
            last: [0; 64],
            roots: Vec::new(),
            described: Vec::new(),
            shown: Vec::new(),
            kits: Vec::new(),
            audited: upto(audited),
            opened: Vec::new(),
            sums: Vec::new(),
            without: 0,
        }
    }

    /// The request, from the salts of the preparers. coins is a fresh key for the late bytes, the audited set
    /// and the bytes of (A2). Order unless the counts are in bounds, and it audits some attempts and leaves one, or has
    /// none and no audit.
    pub fn new(
        (group, terms): (&Group, &Terms),
        (preparers, salts): (Set, &[[u8; 64]]),
        (order, audited): (&Order, usize),
        coins: &[u8; 32],
    ) -> Result<(Watch, Vec<u8>), Abort> {
        let sizes = if order.attempts == 0 { audited == 0 } else { 0 < audited && audited < order.attempts };
        if !order.fits() || !sizes || audited > audit::MOST || salts.len() != preparers.count_ones() as usize
        {
            return Err(Abort::Order);
        }
        let mut order = *order;
        order.late = ct::open(hash::short(coins, "frazil-robust/late", &[&[0]]));
        let (kid, setup, body, salts) = (group.kid, group.setup, order.encode(), salts.to_vec());
        let request = Request { kid, setup, preparers, outsiders: 0, body, salts };
        let source = Source::new(group, Birth::of(&request, &[]))?;
        let (layout, plan) = Layout::new(&group.profile, terms, &source)?;
        let stage = Stage::Batch(Box::new(Relay::new(plan, &source.rid)), layout, false);
        Ok((Watch::of(terms, source, stage, audited, coins), request.encode()))
    }

    /// Takes the answers of those that were asked, by holder, where None is a missing one. active are the holders that
    /// are not named. Outside a search a missing answer is read as an empty one, so that the others are still tested.
    pub fn round(
        &mut self,
        (group, roster): (&Group, &Roster),
        active: Set,
        got: &[Option<Vec<u8>>],
    ) -> Next {
        let (messages, late) = gather(got, &members(self.source.preparers()));
        match core::mem::replace(&mut self.stage, Stage::Over) {
            Stage::Dead(search, aid, asked) => self.in_search(roster, (search, aid, asked), active, got),
            Stage::Keys => self.single(group, &messages, late),
            stage => beside(self.go(group, stage, messages), late),
        }
    }

    /// A round of the batch, of its run or of its audit.
    fn go(&mut self, group: &Group, stage: Stage, messages: Vec<Vec<u8>>) -> Next {
        match stage {
            Stage::Batch(relay, layout, locked) => self.in_batch(group, (relay, layout, locked), messages),
            Stage::Run(relay, opening) => self.in_run((relay, opening), &messages),
            Stage::Passed => self.committed(group, &messages),
            Stage::Sums(bytes) => self.summed(group, &bytes, &messages),
            _ => Next::End(0, 0),
        }
    }

    /// A round of the search.
    fn in_search(
        &mut self,
        roster: &Roster,
        (mut search, aid, asked): (Box<Search>, Aid, Set),
        active: Set,
        got: &[Option<Vec<u8>>],
    ) -> Next {
        let (from, mut answers) = (members(asked), Vec::new());
        for i in 0..from.len() {
            answers.push(got[from[i]].clone());
        }
        let next = search.take(roster, &aid, asked, &answers);
        self.search((search, aid), next, active, Vec::new())
    }

    fn send(&self, kind: u8, bodies: Vec<Vec<u8>>) -> Next {
        Next::Send(kind, self.source.preparers(), bodies)
    }

    /// Takes the roots off the preimages, and gives the senders of other lengths, whose preimages become zeros.
    fn rooted(&mut self, messages: &mut [Vec<u8>]) -> Set {
        let (all, mut bad) = (members(self.source.preparers()), 0);
        let root = 64 * (self.source.order.attempts > 0) as usize;
        for j in 0..all.len() {
            if messages[j].len() != 32 + root {
                messages[j] = vec![0; 32 + root];
                bad |= 1 << all[j];
            }
            self.roots.push(cut_root(&mut messages[j], root));
        }
        bad
    }

    fn in_batch(
        &mut self,
        group: &Group,
        (mut relay, layout, locked): (Box<Relay>, Layout, bool),
        mut messages: Vec<Vec<u8>>,
    ) -> Next {
        let bad = if locked { self.rooted(&mut messages) } else { 0 };
        let replies = match replied(relay.round_firm(&messages), bad) {
            Ok(replies) => replies,
            Err(end) => return end,
        };
        if relay.passed() == Some(false) {
            return self.dead(group, (relay, layout), replies);
        }
        if !locked {
            let next = relay.passed() == Some(true) && relay.views().len() > 1;
            self.stage = Stage::Batch(relay, layout, next);
            return self.send(letter::STEP, replies);
        }
        self.keep(&relay, &layout);
        self.open(group);
        self.send(letter::STEP, replies)
    }

    /// Keeps the last digest, the descriptions and the terms of the kits.
    fn keep(&mut self, relay: &Relay, layout: &Layout) {
        self.digest = relay.digest();
        for a in 0..self.source.order.attempts {
            self.described.push(layout.describe(&self.source, relay, a));
        }
        for y in 0..self.source.order.kits {
            self.kits.push(layout.told(&self.source, relay, y));
        }
    }

    /// Starts the run for u, if the batch has attempts.
    fn open(&mut self, group: &Group) {
        self.stage = Stage::Passed;
        if self.source.order.attempts > 0
            && let Ok((opening, plan)) = Opening::new(&self.terms, &self.source)
        {
            let name = batch::name(group, &self.source, &self.digest);
            self.stage = Stage::Run(Box::new(Relay::open(plan, &name)), opening);
        }
    }

    /// Keeps e_u and the last digest of the run.
    fn keep_run(&mut self, relay: &Relay, opening: &Opening) {
        for a in 0..self.source.order.attempts {
            self.shown.push(opening.shown(&self.source, relay, a));
        }
        (self.last, self.stage) = (relay.views()[relay.views().len() - 1], Stage::Passed);
    }

    /// Draws the audited set.
    pub fn draw(&mut self) {
        self.audited = choose(&self.coins, &self.source.rid, self.source.order.attempts, self.audited.len());
    }

    /// The audited set is drawn once the first messages of the run are in, since the reply to them holds it.
    fn in_run(&mut self, (mut relay, opening): (Box<Relay>, Opening), messages: &[Vec<u8>]) -> Next {
        if relay.views().len() < 2 {
            self.draw();
        }
        let set = audit::put_set(self.source.order.attempts, &self.audited);
        let replies = match run_round(&mut relay, messages, &set) {
            Ok(replies) => replies,
            Err(fault) => return ended(fault),
        };
        if relay.passed() == Some(false) {
            return self.failed(relay, replies);
        }
        if relay.passed() == Some(true) {
            self.keep_run(&relay, &opening);
        } else {
            self.stage = Stage::Run(relay, opening);
        }
        self.send(letter::STEP, replies)
    }

    /// Reads what was sent for attempt a, and keeps its sums or its openings.
    fn read(
        &mut self,
        group: &Group,
        a: usize,
        (all, messages): (&[usize], &[Vec<u8>]),
        so_far: &mut Reading,
    ) {
        let (at, audited) = (At::new(&group.profile, &self.source, a), audit::has(&self.audited, a));
        let members = so_far.attempt((group, &at, audited), all, messages);
        if audited || so_far.bad != 0 {
            self.sums.push(None);
        } else {
            self.sums.push(Some(commit::add(group, &members.terms)));
        }
        if audited {
            self.opened.push(members.opened);
        }
    }

    /// The senders whose messages go on, or whose leaves miss their roots.
    fn unrooted(&self, all: &[usize], messages: &[Vec<u8>], read: &Reading) -> Set {
        let (none, mut bad) = (self.source.order.attempts == 0, 0);
        for j in 0..all.len() {
            let rooted = none || commit::root(&self.source.rid, all[j], &read.leaves[j]) == self.roots[j];
            let good =
                messages[j].len() == read.from[j] && (rooted || !rule::holds(self.without, rule::ROOT));
            bad |= (!good as Set) << all[j];
        }
        bad
    }

    /// Reads Commit and (A1), and tests each root on the claims of its member.
    fn committed(&mut self, group: &Group, messages: &[Vec<u8>]) -> Next {
        let all = members(self.source.preparers());
        let mut so_far = Reading { from: vec![0; all.len()], leaves: vec![Vec::new(); all.len()], bad: 0 };
        for a in 0..self.source.order.attempts {
            self.read(group, a, (&all, messages), &mut so_far);
        }
        let bad = so_far.bad | self.unrooted(&all, messages, &so_far);
        if bad != 0 {
            return Next::End(bad, 0);
        }
        if self.audited.is_empty() {
            return self.done();
        }
        let late = ct::open(hash::short(&self.coins, "frazil-robust/late", &[&[1]]));
        self.stage = Stage::Sums(late);
        self.send(letter::SUMS, vec![late.to_vec()])
    }

    /// Takes the sums of preparer j on audited attempt number i. False if they are malformed or miss its opening.
    fn meets(
        &self,
        (p, at, w): (&Profile, &At, &Weights),
        (i, rank, j): (usize, usize, usize),
        message: &[u8],
        sums: &mut Vec<Sums>,
    ) -> bool {
        let Some(x) = sums_in(p, message, i, self.audited.len()) else { return false };
        let good = !at.sends(1, j) || audit::meets(p, (at, w), j, &self.opened[i][rank], &x);
        sums.push(x);
        good
    }

    /// The same for all preparers. It gives their sums and those that fail.
    fn meet(
        &self,
        (p, at, w): (&Profile, &At, &Weights),
        i: usize,
        messages: &[Vec<u8>],
    ) -> (Vec<Sums>, Set) {
        let (all, mut sums, mut rank, mut bad) = (members(self.source.preparers()), Vec::new(), 0, 0);
        for j in 0..all.len() {
            let good = self.meets((p, at, w), (i, rank, all[j]), &messages[j], &mut sums);
            bad |= (!good as Set) << all[j];
            rank += at.sends(1, all[j]) as usize;
        }
        (sums, bad)
    }

    /// Whether the sums fit, and whether the claimed keys then meet them.
    fn fit(&self, w: &Weights, i: usize, sums: &[Sums]) -> (bool, bool) {
        let Some(sum) = audit::fitted(&self.terms, self.source.preparers(), sums) else {
            return (false, true);
        };
        match audit::claimed(&self.opened[i]) {
            Some(keys) => (true, w.on_keys(&keys) == sum),
            None => (true, false),
        }
    }

    /// The tests on audited attempt number i, after these faults. It gives all faults and both verdicts of fit.
    fn test(
        &self,
        p: &Profile,
        (i, late): (usize, &[u8]),
        messages: &[Vec<u8>],
        bad: Set,
    ) -> (Set, bool, bool) {
        let at = At::new(p, &self.source, self.audited[i]);
        let w = Weights::new(p, &self.last, self.audited[i], late);
        let (sums, more) = self.meet((p, &at, &w), i, messages);
        if bad | more != 0 {
            return (bad | more, true, true);
        }
        let (fits, claims) = self.fit(&w, i, &sums);
        (0, fits, claims)
    }

    fn summed(&mut self, group: &Group, late: &[u8; 32], messages: &[Vec<u8>]) -> Next {
        let (mut bad, mut fits, mut claims) = (0, true, true);
        for i in 0..self.audited.len() {
            let found = self.test(&group.profile, (i, late), messages, bad);
            bad = found.0;
            fits &= found.1;
            claims &= found.2;
        }
        if bad != 0 {
            Next::End(bad, 0)
        } else if !fits {
            self.misfit(group, late, messages)
        } else if !claims && rule::holds(self.without, rule::TERM_KEYS) {
            self.stage = Stage::Keys;
            self.send(letter::KEYS, vec![Vec::new()])
        } else {
            self.done()
        }
    }

    /// The members whose claims differ from the true keys.
    fn liars(&self, p: &Profile, keys: &[K]) -> Set {
        let (each, mut out) = (p.panels[1] * (p.panels[1] + 1) / 2, 0);
        for i in 0..self.audited.len() {
            let at = At::new(p, &self.source, self.audited[i]);
            out |= audit::false_keys(&at, &self.opened[i], &keys[each * i..each * (i + 1)]);
        }
        out
    }

    /// Among T answers the well-formed ones hold f + 1 true points, so the keys are true if these answers fit.
    fn single(&mut self, group: &Group, messages: &[Vec<u8>], late: Set) -> Next {
        let (p, senders) = (&group.profile, self.source.preparers());
        let count = p.panels[1] * (p.panels[1] + 1) / 2 * self.audited.len();
        let (points, from) = points(messages, &members(senders), count);
        let (bad, fits) = (senders & !from & !late, fit::fits(&self.terms, Ring::K, count, from, &points));
        if from == senders && !fits {
            return self.misfit(group, &[], messages);
        }
        if !fits || ((from | bad).count_ones() as usize) < p.t || from.count_ones() as usize <= p.f {
            return Next::End(bad, late);
        }
        let keys = fit::read(&self.terms, Ring::K, count, from, &points, fit::At::Slot(0));
        let bad = bad | self.liars(p, keys.k());
        Next::End(bad, late & !bad)
    }

    /// What is kept of attempt a, if it has sums. It appends the commitment.
    fn kept(&mut self, a: usize, out: &mut Vec<u8>) -> Option<Kept> {
        let (e, w) = self.sums[a].take()?;
        let from = out.len();
        put_commitment(&w, out);
        let d = view::attempt(&Name { batch: self.digest, index: a }, &out[from..]);
        Some(Kept { e, w, d, shown: core::mem::take(&mut self.shown[a]) })
    }

    /// The items, and the commitments.
    fn done(&mut self) -> Next {
        let (mut attempts, mut out) = (Vec::new(), Vec::new());
        for a in 0..self.sums.len() {
            attempts.push(self.kept(a, &mut out));
        }
        let (digest, source, kits) = (self.digest, self.source.clone(), core::mem::take(&mut self.kits));
        Next::Done(Box::new(Stored { digest, source, attempts, kits }), out)
    }

    /// After a failed Join or tally of the batch.
    fn dead(&mut self, group: &Group, (relay, layout): (Box<Relay>, Layout), lists: Vec<Vec<u8>>) -> Next {
        let aid = self.aid(&relay, &layout);
        let (search, next) = Search::new(*relay, &group.setup);
        self.search((Box::new(search), aid), next, 0, vec![(letter::STEP, lists)])
    }

    /// What the search reads of the given wires. After a failed Join there are none.
    fn aid(&self, relay: &Relay, layout: &Layout) -> Aid {
        if relay.views().len() == 1 { Aid::default() } else { Aid::new(layout, self.source.slots, relay) }
    }

    /// The next step of the search, after these parts.
    fn search(
        &mut self,
        (search, aid): (Box<Search>, Aid),
        next: dispute::Next,
        active: Set,
        before: Vec<(u8, Vec<Vec<u8>>)>,
    ) -> Next {
        match next {
            dispute::Next::Ask(to, question) => {
                self.stage = Stage::Dead(search, aid, to);
                Next::After(before, letter::QUESTION, to, vec![question])
            }
            dispute::Next::Key(request) => {
                self.stage = Stage::Dead(search, aid, active);
                Next::After(before, letter::KEY, active, vec![request])
            }
            dispute::Next::End(fault) => ended(fault),
            dispute::Next::Accounts(row, claims) => match self.on_claims(&search, row, &claims) {
                Some(inquiry) => Next::Accounts(before, Box::new(inquiry)),
                None => Next::End(0, 0),
            },
        }
    }

    /// The call for accounts on the claims of all preparers.
    fn on_claims(&self, search: &Search, row: Basic, claims: &[Data]) -> Option<Inquiry> {
        let ((plan, views), provers, mut ask) = (search.view(), self.source.preparers(), vec![case::BASIC]);
        ask.extend_from_slice(&case::ask(row));
        let (all, last, mut good) = (members(provers), case::last(plan, views), true);
        let Ok(row) = case::row(&self.source, plan, &ask, &mut Reader(1)) else { return None };
        let mut out = Inquiry::new(provers, ask);
        for j in 0..all.len() {
            if good {
                let of = (&self.source, plan, &last);
                good = out.add(case::basic((&self.terms, all[j]), of, row, &claims[j]));
            }
        }
        if good { Some(out) } else { None }
    }

    /// After a failed check of the run.
    fn failed(&mut self, relay: Box<Relay>, lists: Vec<Vec<u8>>) -> Next {
        let (mut out, beside) =
            (Inquiry::new(self.source.preparers(), vec![case::CHECK]), in_a_row(&self.described));
        let made = case::check(&self.terms, (&self.source, &self.digest), &beside, &*relay);
        let Ok((case, rows)) = made else { return Next::End(0, 0) };
        (out.case, out.beside, out.run) = (case, beside, Some((relay, rows)));
        Next::Accounts(vec![(letter::STEP, lists)], Box::new(out))
    }

    /// The descriptions of the first count audited attempts, in a row.
    fn told(&self, count: usize) -> Vec<u8> {
        let mut out = Vec::new();
        for i in 0..count {
            if self.audited[i] < self.described.len() {
                out.extend_from_slice(&self.described[self.audited[i]]);
            }
        }
        out
    }

    /// The case and the shadow on the message of preparer j.
    fn on_message(
        &self,
        (group, j): (&Group, usize),
        (late, beside): (&[u8], &[u8]),
        message: &[u8],
    ) -> Result<(Vec<u8>, Sheet), Abort> {
        let of = (group, &self.terms, j);
        if late.is_empty() {
            case::keys(of, &self.source, &self.audited, &audit::elements(message))
        } else {
            let sums = all_sums(&group.profile, message, self.audited.len());
            case::sums(of, (&self.source, &self.last, late), (&self.audited, beside), &sums)
        }
    }

    /// After sums (on these bytes) or points of single keys (no bytes) that do not fit.
    fn misfit(&mut self, group: &Group, late: &[u8], messages: &[Vec<u8>]) -> Next {
        let (provers, keys) = (self.source.preparers(), late.is_empty());
        let kind = if keys { case::KEYS } else { case::AUDIT };
        let mut out = Inquiry::new(provers, vec![kind]);
        let beside = self.told(if keys { 0 } else { self.audited.len() });
        let (all, mut good) = (members(provers), true);
        for j in 0..all.len() {
            if good {
                good = out.add(self.on_message((group, all[j]), (late, &beside), &messages[j]));
            }
        }
        if !good {
            return Next::End(0, 0);
        }
        out.beside = beside;
        Next::Accounts(Vec::new(), Box::new(out))
    }
}

#[cfg(feature = "lab")]
impl Watch {
    /// In place of batch and run. The next answers hold the root before Commit, and go to Watch::dealt_round.
    pub fn dealt(terms: &Terms, told: &crate::ideal::Public, coins: &[u8; 32]) -> Watch {
        let mut out = Watch::of(terms, told.source.clone(), Stage::Passed, 0, coins);
        (out.digest, out.last, out.audited) = (told.digest, told.last, told.audited.clone());
        (out.shown, out.kits) = (told.shown.clone(), told.kits.clone());
        out
    }

    /// Takes the answers of Ahead::dealt by rank.
    pub fn dealt_round(&mut self, group: &Group, messages: &[Vec<u8>]) -> Next {
        self.roots = messages.iter().map(|m| m[..64].try_into().unwrap()).collect();
        self.stage = Stage::Over;
        self.committed(group, &messages.iter().map(|m| m[64..].to_vec()).collect::<Vec<_>>())
    }
}
