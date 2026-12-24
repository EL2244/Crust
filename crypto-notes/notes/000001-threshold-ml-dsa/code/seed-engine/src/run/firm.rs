//! A party's part of a firm batch or run, through take, send and finish. A failed tally keeps all points.
use super::*;
use crate::bundle::firm as vectors;
use crate::check::slots;
use crate::check::slots::Spread;
use crate::draw::draw_among;
use crate::firm::crew::Crew;
use crate::firm::mirror::copy;
use crate::firm::pads;
use crate::firm::pads::Class;
use crate::firm::pads::Label;
use crate::firm::rule as firm_rule;
use crate::firm::tally;
use crate::firm::tally::Birth;
use crate::firm::words;
use crate::program::firm::Carry;
use crate::program::firm::Load;
use crate::program::firm::Test;

/// Where a firm batch or run stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Join is under way.
    Joining,
    /// Join has failed after the own reveal.
    Apart,
    /// Rounds and tallies are under way.
    Working,
    /// After a failed tally, close or an audit's reveal. Points serve audits, accounts and an opening only.
    Closed,
    /// The party has passed and locked.
    Locked,
    /// All preimages are in.
    Ready,
    /// The batch was opened.
    Dead,
    /// The run was stopped. It keeps view, public values, messages, passes and the work on an opened batch.
    Stopped,
}

/// A tally of this party: its name and digest, the own entry, and the root once it is taken.
pub(crate) struct Pending {
    pub name: Digest,
    pub view: Digest,
    pub entry: Vec<u8>,
    pub root: Option<Digest>,
    pub revealed: bool,
}

impl Drop for Pending {
    fn drop(&mut self) {
        self.entry.zeroize();
    }
}

type Spreads = Vec<(usize, usize, Spread)>;

/// What a firm run adds to its state.
pub(crate) struct State {
    pub crew: Option<Crew>,
    pub phase: Phase,
    pub views: Vec<Digest>,
    /// The own messages by round, where that of round 0 is the reveal of Join.
    pub sent: Vec<Vec<u8>>,
    /// Whether each check has passed.
    pub passed: Vec<bool>,
    /// The key of salts and of the preimage.
    coins: [[u8; 32]; 2],
    pending: Option<Pending>,
    /// The claims in work, with their check and ring.
    spreads: Spreads,
    /// The public bytes after the places of a reply.
    appended: Vec<u8>,
}

impl Drop for State {
    fn drop(&mut self) {
        self.coins.zeroize();
    }
}

impl State {
    fn new(crew: Option<Crew>, phase: Phase, name: &Digest, coins: &[u8; 64]) -> Box<State> {
        let mut key = [[0; 32]; 2];
        key.as_flattened_mut().copy_from_slice(coins);
        let (views, sent, passed, spreads) = (vec![*name], vec![Vec::new()], Vec::new(), Vec::new());
        Box::new(State {
            crew,
            phase,
            views,
            sent,
            passed,
            coins: key,
            pending: None,
            spreads,
            appended: Vec::new(),
        })
    }

    /// Marks the batch as dead, and erases its copy of the key for salts and the preimage.
    pub(super) fn kill(&mut self) {
        (self.phase, self.pending) = (Phase::Dead, None);
        self.spreads.clear();
        self.coins.zeroize();
    }

    /// The salt of a tally, or the preimage of the lock under the number past that of Join.
    fn secret(&self, number: usize) -> [u8; 32] {
        let number = (number as u32).to_le_bytes();
        hash::short(&self.coins[0], "seed-engine/firm-salt", &[&self.coins[1], &self.views[0], &number])
    }
}

/// Adds the pads of one stream to a part from an offset on, with the sign of the pair.
fn add_pad(part: &mut Part, whole: bool, (bytes, values): (&[u8], &[u32]), at: usize, add: bool) {
    match part {
        Part::Bytes(x) => {
            for i in 0..x.len() {
                x[i] ^= bytes[at + i];
            }
        }
        Part::Values(x) => {
            for i in 0..x.len() {
                x[i] = if add { ring::add(x[i], values[at + i]) } else { ring::sub(x[i], values[at + i]) };
            }
        }
        Part::Short(x) => {
            for i in 0..x.len() {
                x[i] = if add { fp::add(x[i], values[at + i]) } else { fp::sub(x[i], values[at + i]) };
            }
        }
        Part::Wide(x, n) => {
            for i in 0..x.len() {
                let pad = pads::value(&values[at..], *n, i, if whole { 0 } else { x.len() });
                x[i] = if add { x[i].wrapping_add(pad) } else { x[i].wrapping_sub(pad) };
            }
        }
        _ => {}
    }
}

/// Moves the masks of a place by its reply. A run keeps the points of its masks.
fn unmask(store: &mut Store, step: &Step, shown: &Data, run: bool) {
    let (Some(first), Some(to)) = (step.mask, step.out) else { return };
    for k in 0..1 + step.also.len() {
        let (mask, out) = if k == 0 { (first, to) } else { step.also[k - 1] };
        let mut points = if run {
            copy(store.point(mask))
        } else {
            core::mem::replace(&mut store.points[mask.0], Data::None)
        };
        terms::shift(&mut points, shown, step.ring);
        store.points[out.0] = points;
        store.values[mask.0] = Data::None;
    }
}

/// The entries of all senders, from the own one and the list of the others.
/// The own entry is public by then.
fn entries(all: &[usize], me: usize, own: &[u8], list: &[u8]) -> Vec<Vec<u8>> {
    let (mut out, mut at) = (Vec::with_capacity(all.len()), 0);
    for i in 0..all.len() {
        if all[i] == me {
            out.push(own.to_vec());
        } else {
            out.push(list[at..at + own.len()].to_vec());
            at += own.len();
        }
    }
    out
}

/// Folds claim number i at the coin of round r, if it has a level there.
fn fold_one(state: &mut State, plan: &Plan, store: &Store, (i, r): (usize, usize), without: u64) -> bool {
    let (check, ring) = (state.spreads[i].0, state.spreads[i].1);
    let test = &plan.tallies()[check].tests[ring];
    if r - test.weighed > test.levels.len() {
        return true;
    }
    let before = rule::off(without, rule::LEVEL_COINS) as usize;
    let mut coins = tally::coins(&state.views[r - before], check, test.ring);
    state.spreads[i].2.fold(plan, test, store, r - test.weighed - 1, &mut coins)
}

/// The same for all claims, up to the first that fails.
fn fold_all(state: &mut State, plan: &Plan, store: &Store, r: usize, without: u64) -> bool {
    for i in 0..state.spreads.len() {
        if !fold_one(state, plan, store, (i, r), without) {
            return false;
        }
    }
    true
}

/// Forms the claims of a check whose weights come from round done.
fn weigh(state: &mut State, plan: &Plan, store: &Store, (check, done): (usize, usize), without: u64) {
    for ring in 0..plan.tallies()[check].tests.len() {
        let test = &plan.tallies()[check].tests[ring];
        if test.weighed == done {
            let before = (done > 0 && rule::off(without, rule::WEIGHTS)) as usize;
            let mut coins = tally::coins(&state.views[done - before], check, test.ring);
            state.spreads.push((check, ring, Spread::new(plan, test, store, &mut coins, without)));
        }
    }
}

fn cut_all(all: &mut [Lam], n: usize) {
    for i in 0..all.len() {
        crate::lifts::cut(&mut all[i].0, n);
    }
}

/// Cuts elements of the check ring over 2^n to their n bits.
fn cut(mut x: Data, ring: Ring) -> Data {
    if let Data::L(all) = &mut x
        && let Ring::L(n) = ring
    {
        cut_all(all, n);
    }
    x
}

/// Hands in the level and the Open of a claim for the round after done.
fn hand(plan: &Plan, test: &Test, spread: &Spread, store: &mut Store, (done, me): (usize, usize)) {
    let level = done - test.weighed;
    if level < test.levels.len() {
        store.handed[test.levels[level].0] = cut(spread.values(plan, test, store, level, me), test.ring);
    }
    for k in 0..test.lasts.len() {
        let place = test.lasts[k].place;
        if plan.round(place) == done + 1 && (plan.steps[place.0].senders >> me) & 1 == 1 {
            store.handed[place.0] = cut(spread.left(test.lasts[k].slot), test.ring);
        }
    }
}

/// The claims of a check, and the others, both in order.
fn apart(mut all: Spreads, check: usize) -> (Spreads, Spreads) {
    let (mut found, mut left) = (Vec::with_capacity(all.len()), Vec::new());
    all.reverse();
    while let Some(one) = all.pop() {
        if one.0 == check {
            found.push(one);
        } else {
            left.push(one);
        }
    }
    (found, left)
}

/// Whether a vector is of this class and holder l sends it. Pads also need an own part, which callers test.
fn shares(load: &Load, class: Class, l: usize) -> bool {
    load.ask.class == class && (load.senders >> l) & 1 == 1
}

/// The pads of a class toward holder l, for the vectors that have a part.
fn pad_count(loads: &[Load], parts: &[Option<Part>], class: Class, l: usize) -> usize {
    let mut out = 0;
    for i in 0..loads.len() {
        if parts[i].is_some() && shares(&loads[i], class, l) {
            out += loads[i].ask.count;
        }
    }
    out
}

/// Adds the pads of a vector from an offset on, if it has a part, and gives their count.
fn pad_load(load: &Load, part: &mut Option<Part>, pads: (&[u8], &[u32]), at: usize, add: bool) -> usize {
    let Some(part) = part else { return 0 };
    add_pad(part, load.ring.whole(), pads, at, add);
    load.ask.count
}

/// Adds one stream of pads toward holder l.
fn pad_toward(
    loads: &[Load],
    parts: &mut [Option<Part>],
    (class, me, l): (Class, usize, usize),
    (bytes, values): (&[u8], &[u32]),
) {
    let mut at = 0;
    for i in 0..loads.len() {
        if shares(&loads[i], class, l) {
            at += pad_load(&loads[i], &mut parts[i], (bytes, values), at, me < l);
        }
    }
}

/// Adds the pads of one class toward some holders, at most LANES. The caller wipes keys.
fn pad_these(
    (crew, me, label): (&Crew, usize, &Label),
    these: &[usize],
    keys: &mut [[u8; 32]; LANES],
    loads: &[Load],
    parts: &mut [Option<Part>],
) {
    let (class, mut sets, mut most) = (label.class, [0; LANES], 0);
    for k in 0..these.len() {
        (keys[k], sets[k]) = (crew.pairs[these[k]], 1 << me | 1 << these[k]);
        let count = pad_count(loads, parts, class, these[k]);
        most = if count > most { count } else { most };
    }
    if most > 0 {
        let (mut bytes, mut values) = pads::streams(label, &keys[..these.len()], &sets[..these.len()], most);
        for k in 0..these.len() {
            if class == Class::Bits {
                pad_toward(loads, parts, (class, me, these[k]), (&bytes[k], &[]));
            } else {
                pad_toward(loads, parts, (class, me, these[k]), (&[], &values[k]));
            }
        }
        bytes.zeroize();
        values.zeroize();
    }
}

/// Adds y to the start of a vector modulo 2^n.
fn add_wide(sum: &mut Data, y: &[u64]) {
    let Data::Wide(x) = sum else { return };
    for l in 0..y.len() {
        x[l] = x[l].wrapping_add(y[l]);
    }
}

impl Run {
    /// As start, for a firm plan. It gives the commit of Join. The coins are the key for the salts of tallies and the
    /// preimage.
    pub fn start_firm(
        keys: &Keys,
        crew: &Crew,
        salt: Salt,
        (request, held): (&Request, &[u8]),
        plan: Plan,
        coins: &[u8; 64],
    ) -> Result<(Run, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Run::begin_firm(keys, crew, salt, (request, held), (plan, 0), coins) })
    }

    /// The same, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn start_firm_without(
        keys: &Keys,
        crew: &Crew,
        salt: Salt,
        asked: (&Request, &[u8]),
        plan: (Plan, u64),
        coins: &[u8; 64],
    ) -> Result<(Run, Vec<u8>), Abort> {
        Run::begin_firm(keys, crew, salt, asked, plan, coins)
    }

    fn begin_firm(
        keys: &Keys,
        crew: &Crew,
        salt: Salt,
        (request, held): (&Request, &[u8]),
        (plan, without): (Plan, u64),
        coins: &[u8; 64],
    ) -> Result<(Run, Vec<u8>), Abort> {
        request.admits(keys, &salt)?;
        let same = plan.parties.preparers == request.preparers && crew.preparers == request.preparers;
        let same = same && crew.fits(keys) && crew.kid == request.kid;
        if plan.run || !plan.is_firm() || !plan.serves(keys) || !same || request.outsiders != 0 {
            return Err(Abort::Order);
        }
        let (rid, rounds) = (Birth::of(request, held).rid(), plan.rounds());
        let (mut waiting, mut given) = (vec![Vec::new(); rounds + 1], Vec::new());
        for i in 0..plan.nodes.len() {
            if matches!(plan.nodes[i].op, Op::Given) {
                given.push(i);
            } else if !matches!(plan.nodes[i].op, Op::Drawn(..) | Op::Shown) {
                waiting[plan.nodes[i].ready].push(i);
            }
        }
        let store = Store {
            points: nothing(plan.nodes.len()),
            values: nothing(plan.nodes.len()),
            publics: nothing(plan.publics.len()),
            handed: nothing(plan.steps.len()),
            stars: Vec::new(),
        };
        let mut run = Run::empty(keys, &rid, plan, store, Vec::new(), without);
        (run.waiting, run.given) = (waiting, given);
        run.firm = Some(State::new(Some(crew.clone()), Phase::Joining, &rid, coins));
        let words = run.words(keys, 0);
        let sum = slots::sum(&run.plan, keys.me, &Data::None, &words[0]);
        let out = run.commit(tally::name(&rid, 0, tally::JOIN), tally::JOIN, &[Ring::K], &[sum]);
        Ok((run, out.to_vec()))
    }

    /// As open, for a firm plan.
    pub fn open_firm(
        keys: &Keys,
        name: &Digest,
        names: &[Digest],
        plan: Plan,
        coins: &[u8; 64],
    ) -> Result<Run, Abort> {
        ct::wiped!(STACK, { Run::opened_firm(keys, name, names, (plan, 0), coins) })
    }

    /// The same, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn open_firm_without(
        keys: &Keys,
        name: &Digest,
        names: &[Digest],
        plan: (Plan, u64),
        coins: &[u8; 64],
    ) -> Result<Run, Abort> {
        Run::opened_firm(keys, name, names, plan, coins)
    }

    fn opened_firm(
        keys: &Keys,
        name: &Digest,
        names: &[Digest],
        (plan, without): (Plan, u64),
        coins: &[u8; 64],
    ) -> Result<Run, Abort> {
        if !plan.is_firm() {
            return Err(Abort::Order);
        }
        let mut run = Run::opened(keys, name, names, plan, without)?;
        run.firm = Some(State::new(None, Phase::Working, name, coins));
        Ok(run)
    }

    pub(crate) fn state(&self) -> &State {
        match &self.firm {
            Some(state) => state,
            None => panic!("the run is not firm"),
        }
    }

    pub(crate) fn state_mut(&mut self) -> &mut State {
        match &mut self.firm {
            Some(state) => state,
            None => panic!("the run is not firm"),
        }
    }

    /// The phase. A run that is not firm panics here and in close until a stop, and always in views.
    pub fn phase(&self) -> Phase {
        if self.stage == Stage::Stopped { Phase::Stopped } else { self.state().phase }
    }

    /// Closes a batch or run that is under way, which keeps its points, messages and view.
    pub fn close(&mut self) {
        if self.phase() == Phase::Working {
            let own = self.holds(firm_rule::AUDIT_LABELS);
            let state = self.state_mut();
            state.phase = Phase::Closed;
            if own {
                state.pending = None;
            }
            state.spreads.clear();
        }
    }

    /// Erases crew, open tally, claims in work and coins. View, messages, passes and appended bytes stay.
    pub(super) fn stop_firm(&mut self) {
        if let Some(state) = &mut self.firm {
            (state.crew, state.pending) = (None, None);
            state.spreads.clear();
            state.coins.zeroize();
        }
    }

    /// The digests g_0, g_1, ... so far.
    pub fn views(&self) -> &[Digest] {
        &self.state().views
    }

    /// The public bytes that a reply held after its places (Program::append), or nothing.
    pub fn appended(&self) -> &[u8] {
        &self.state().appended
    }

    /// Whether this party has passed a check.
    pub fn has_passed(&self, check: crate::program::Check) -> bool {
        check.0 < self.state().passed.len() && self.state().passed[check.0]
    }

    /// The own message of a round, or nothing if it was not sent. That of round 0 is the reveal of Join.
    pub(crate) fn sent(&self, r: usize) -> &[u8] {
        let all = &self.state().sent;
        if r < all.len() { &all[r] } else { Default::default() }
    }

    /// The own words of round r. Those of a commit or of Join come as whole values, those of places do not.
    pub(crate) fn words(&self, keys: &Keys, r: usize) -> Vec<Data> {
        let ((asks, first), views) = (self.plan.asks(r), &self.state().views);
        if asks.is_empty() {
            return Vec::new();
        }
        let mut label = words::label(&views[0], r, &views[r.saturating_sub(1)]);
        if !self.holds(firm_rule::WORD_VIEW) {
            label = words::label(&[0; 64], r, &[0; 64]);
        }
        let senders = self.plan.parties.preparers;
        let mut out = words::words(keys, &label, senders, &asks, &vec![true; asks.len()], self.me);
        let mut rings = vec![Ring::K];
        if let Some(check) = self.plan.commit_in(r) {
            rings = self.plan.rings_of(check);
        }
        for i in first..out.len() {
            let word = core::mem::replace(&mut out[i], Data::None);
            out[i] = tally::whole(&self.plan.terms, rings[i - first], 1, word);
        }
        out
    }

    /// Forms the own entry of a tally, and gives its commit.
    fn commit(&mut self, name: Digest, number: usize, rings: &[Ring], sums: &[Data]) -> Digest {
        let (view, me, mut entry) = (self.g, self.me, Vec::with_capacity(Ring::elements(rings) + 40));
        for i in 0..sums.len() {
            tally::put_in(&mut entry, rings[i], &sums[i]);
        }
        let mut salt = if self.holds(firm_rule::SALT) { self.state().secret(number) } else { [0; 32] };
        entry.extend_from_slice(&salt);
        salt.zeroize();
        let out = ct::open(tally::commit(&name, &view, me, &entry));
        self.state_mut().pending = Some(Pending { name, view, entry, root: None, revealed: false });
        out
    }

    /// Changes a byte of the own entry of the open tally, and gives the commit that fits.
    #[cfg(feature = "lab")]
    pub fn bend_entry(&mut self, at: usize, by: u8) -> Digest {
        let (me, p) = (self.me, self.state_mut().pending.as_mut().expect("a tally"));
        p.entry[at] ^= by;
        let out = tally::commit(&p.name, &p.view, me, &p.entry);
        if let Some(sent) = self.state_mut().sent.last_mut().filter(|m| m.len() >= 64) {
            let from = sent.len() - 64;
            sent[from..].copy_from_slice(&out);
        }
        out
    }

    /// The entry of an audit that took the labels of the open tally.
    #[cfg(feature = "lab")]
    pub fn reveal_closed(&mut self) -> Result<Vec<u8>, Abort> {
        self.reveal()
    }

    /// The own point on the word of Join of holder j. A cheater reads it, and others show it without JOIN_WORD only.
    #[cfg(feature = "lab")]
    pub fn join_word(&self, keys: &Keys, j: usize) -> Result<Data, Abort> {
        if self.holds(firm_rule::JOIN_WORD) {
            return Err(Abort::Order);
        }
        let (asks, label) = (self.plan.asks(0).0, words::label(&self.rid, 0, &self.rid));
        let word = words::words(keys, &label, self.plan.parties.preparers, &asks, &[true], j).remove(0);
        Ok(tally::whole(&self.plan.terms, Ring::K, 1, word))
    }

    /// The own entry, once a root is taken.
    fn reveal(&mut self) -> Result<Vec<u8>, Abort> {
        match &mut self.state_mut().pending {
            Some(p) if p.root.is_some() && !p.revealed => {
                p.revealed = true;
                ct::open_slice(&p.entry);
                Ok(p.entry.clone())
            }
            _ => Err(Abort::Order),
        }
    }

    fn take_root(&mut self, root: &[u8]) -> Result<(), Abort> {
        match &mut self.state_mut().pending {
            Some(p) if root.len() == 64 && p.root.is_none() => {
                let mut digest = [0; 64];
                digest.copy_from_slice(root);
                p.root = Some(digest);
                Ok(())
            }
            _ => Err(Abort::Malformed),
        }
    }

    /// Whether the list, with the own entry in its place, gives the root and sums to zero. A list in another form fails.
    fn take_list(&mut self, rings: &[Ring], list: &[u8]) -> bool {
        let (senders, me, bound) = (self.plan.parties.preparers, self.me, self.holds(firm_rule::COMMIT));
        let Some(p) = self.state_mut().pending.take() else { return false };
        let all = members(senders);
        if !p.revealed || list.len() != p.entry.len() * (all.len() - 1) {
            return false;
        }
        let entries = entries(&all, me, &p.entry, list);
        let rooted = !bound || Some(tally::root_of(&p.name, &p.view, senders, &entries)) == p.root;
        rooted && matches!(tally::cancels(rings, &entries), Ok(true))
    }

    /// take. A failed tally keeps all points. Other keys, or a call past Joining and Working, change nothing.
    pub(super) fn take_firm(&mut self, keys: &Keys, reply: &[u8]) -> Result<(), Abort> {
        let phase = self.phase();
        if !self.fits(keys) || (phase != Phase::Joining && phase != Phase::Working) {
            return Err(Abort::Order);
        }
        let result = if phase == Phase::Joining { self.joining(keys, reply) } else { self.taken_firm(reply) };
        if self.state().phase == phase { self.ends(result) } else { result }
    }

    fn joining(&mut self, keys: &Keys, reply: &[u8]) -> Result<(), Abort> {
        if self.sent(0).is_empty() {
            return self.take_root(reply);
        }
        if !self.take_list(&[Ring::K], reply) {
            self.state_mut().phase = Phase::Apart;
            return Err(Abort::Test);
        }
        draw(keys, &self.plan, Use::Source, &self.rid, &mut self.store);
        draw(keys, &self.plan, Use::Mask, &self.rid, &mut self.store);
        if self.plan.link.is_some() {
            self.link = Some(link::State::start(&self.plan, self.me, &mut self.store, self.without));
        }
        let note = ct::open(tally::lock(&self.rid, self.me, &self.state().secret(tally::JOIN + 1)));
        let rank = (self.plan.parties.preparers & ((1 << self.me) - 1)).count_ones() as usize;
        self.store.handed[self.plan.locks()[rank].0] = Data::decode(Ring::Bit, 512, &note)?;
        (self.state_mut().phase, self.stage) = (Phase::Working, Stage::Ready);
        Ok(())
    }

    /// Takes one place of a reply.
    fn place_firm(
        &mut self,
        place: usize,
        reply: &[u8],
        at: &mut [usize; 2],
        chain: &mut Xof,
    ) -> Result<(), Abort> {
        let step = &self.plan.steps[place];
        let shown = self.read(step, reply, at, chain)?.0;
        unmask(&mut self.store, step, &shown, self.plan.run);
        if let Some(p) = step.public {
            self.store.publics[p.0] = shown;
        }
        Ok(())
    }

    fn read_firm(&mut self, reply: &[u8], at: &mut [usize; 2], chain: &mut Xof) -> Result<(), Abort> {
        for i in 0..self.plan.rounds[self.done].len() {
            self.place_firm(self.plan.rounds[self.done][i], reply, at, chain)?;
        }
        Ok(())
    }

    /// Takes the list of a check, and notes the verdict.
    fn tallied(&mut self, check: usize, list: &[u8]) -> Result<(), Abort> {
        let listed = self.take_list(&self.plan.rings_of(check), list);
        let passes = listed | !self.holds(self.plan.tallies()[check].rule);
        let (run, state) = (self.plan.run, self.state_mut());
        if state.passed.len() <= check {
            state.passed.resize(check + 1, false);
        }
        state.passed[check] = passes;
        if !passes || !run {
            state.phase = if passes { Phase::Locked } else { Phase::Closed };
        }
        if passes { Ok(()) } else { Err(Abort::Test) }
    }

    /// Takes the root or the list at the end of the reply of round r.
    fn take_tail(&mut self, r: usize, tail: &[u8]) -> Result<(), Abort> {
        if self.plan.commit_in(r).is_some() {
            self.take_root(tail)?;
        }
        match self.plan.reveal_in(r) {
            Some(check) => self.tallied(check, tail),
            None => Ok(()),
        }
    }

    fn taken_firm(&mut self, reply: &[u8]) -> Result<(), Abort> {
        let r = self.done + 1;
        if self.stage != Stage::Sent {
            return Err(Abort::Order);
        }
        if reply.len() != self.plan.replied(r, self.me) {
            return Err(Abort::Malformed);
        }
        let (mut at, mut chain) = ([0; 2], hash::chain(r, &self.g));
        self.read_firm(reply, &mut at, &mut chain)?;
        let more = self.plan.appended(r);
        if more > 0 {
            chain.absorb(&reply[at[0]..at[0] + more]);
            self.state_mut().appended = reply[at[0]..at[0] + more].to_vec();
            at[0] += more;
        }
        let g = hash::close(chain).0;
        (self.g, self.done, self.stage) = (g, r, Stage::Ready);
        self.state_mut().views.push(g);
        if let (Some(link), Some(state)) = (&self.plan.link, &mut self.link)
            && r == link.after + 1
        {
            state.weigh(&self.plan, &self.rid, &self.store);
        }
        self.take_tail(r, &reply[at[0]..])?;
        let Some(state) = &mut self.firm else { return Err(Abort::Order) };
        if fold_all(state, &self.plan, &self.store, r, self.without) { Ok(()) } else { Err(Abort::Test) }
    }

    /// Forms the claims whose weights come from the last round, and hands in the levels and Open of the next.
    pub(super) fn prepare_firm(&mut self) {
        let (plan, done, me) = (&self.plan, self.done, self.me);
        let Some(state) = &mut self.firm else { return };
        for check in 0..plan.tallies().len() {
            weigh(state, plan, &self.store, (check, done), self.without);
        }
        for i in 0..state.spreads.len() {
            let test = &plan.tallies()[state.spreads[i].0].tests[state.spreads[i].1];
            hand(plan, test, &state.spreads[i].2, &mut self.store, (done, me));
        }
    }

    /// send. A refusal on other keys, or outside Joining and Working, changes nothing.
    pub(super) fn send_firm(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        let phase = self.phase();
        if !self.fits(keys) {
            return Err(Abort::Order);
        }
        if phase == Phase::Locked && self.stage == Stage::Ready {
            self.stage = Stage::Verdict;
            return Ok(ct::open(self.state().secret(tally::JOIN + 1)).to_vec());
        }
        if phase == Phase::Joining {
            let out = self.reveal();
            if let Ok(out) = &out {
                self.state_mut().sent[0] = out.clone();
            }
            return self.ends(out);
        }
        if phase != Phase::Working {
            return Err(Abort::Order);
        }
        let out = self.round_firm(keys);
        self.ends(out)
    }

    /// Appends the commit or the reveal of round r.
    fn put_tail(&mut self, keys: &Keys, r: usize, words: &[Data], out: &mut Vec<u8>) -> Result<(), Abort> {
        if let Some(check) = self.plan.commit_in(r) {
            let first = words.len() - self.plan.tallies()[check].tests.len();
            let sums = self.sums(keys, check, &words[first..]);
            let name = tally::name(&self.rid, self.plan.tallies()[check].name, check);
            out.extend_from_slice(&self.commit(name, check, &self.plan.rings_of(check), &sums));
        }
        if self.plan.reveal_in(r).is_some() {
            out.extend_from_slice(&self.reveal()?);
        }
        Ok(())
    }

    fn ready_firm(&mut self) -> Result<(), Abort> {
        if self.done + 1 > self.plan.rounds() {
            Err(Abort::Order)
        } else if self.stage != Stage::Prepared {
            self.prepare()
        } else {
            Ok(())
        }
    }

    fn round_firm(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        let r = self.done + 1;
        self.ready_firm()?;
        let words = self.words(keys, r);
        let mut out = self.places_firm(r, &words)?;
        self.put_tail(keys, r, &words, &mut out)?;
        ct::open_slice(&out);
        self.stage = Stage::Sent;
        self.state_mut().sent.push(out.clone());
        if self.plan.reveal_in(r).is_some() && self.plan.is_audit() {
            self.close();
        }
        Ok(out)
    }

    /// The gap of the ties of a ring by slot, or nothing.
    pub(crate) fn gap(&self, check: usize, ring: usize) -> Data {
        let test = &self.plan.tallies()[check].tests[ring];
        let short = (test.ring == Ring::P26) as usize;
        let held = self.holds([rule::LINK_SUMS, rule::SHORT_SUMS][short]) as usize * self.plan.terms.slots;
        match &self.link {
            Some(link) if !test.gap.is_empty() => link.gap(&self.plan, &self.store, short, held),
            _ => Data::None,
        }
    }

    /// Draws the blinds of a check, and gives the own element in each ring.
    fn sums(&mut self, keys: &Keys, check: usize, words: &[Data]) -> Vec<Data> {
        let c = &self.plan.tallies()[check];
        if self.plan.run {
            let among = (c.name, c.regions.0, c.regions.1);
            draw_among(keys, &self.plan, Use::RunBlind, among, &self.names[c.name], &mut self.store);
        } else {
            draw(keys, &self.plan, Use::Blind, &self.rid, &mut self.store);
        }
        #[cfg(feature = "lab")]
        crate::lab::spoil_tally(&self.plan, check, &mut self.store, self.without);
        let (found, left) = apart(core::mem::take(&mut self.state_mut().spreads), check);
        self.state_mut().spreads = left;
        let mut out = Vec::new();
        for ring in 0..words.len() {
            for i in 0..found.len() {
                if found[i].1 == ring {
                    let test = &self.plan.tallies()[check].tests[ring];
                    let terms =
                        found[i].2.terms(&self.plan, test, &self.store, self.me, &self.gap(check, ring));
                    out.push(cut(slots::sum(&self.plan, self.me, &terms, &words[ring]), test.ring));
                }
            }
        }
        out
    }

    /// Adds the pads toward all other senders to the parts of the plain places of a batch.
    fn pad_all(&self, r: usize, loads: &[Load], parts: &mut [Option<Part>]) {
        let (me, mut others) = (self.me, 0);
        let Some(crew) = &self.state().crew else { return };
        for i in 0..loads.len() {
            if parts[i].is_some() {
                others |= loads[i].senders & !(1 << me);
            }
        }
        let (others, view) = (members(others), if self.holds(rule::ROUND_VIEW) { self.g } else { self.rid });
        let mut keys = [[0u8; 32]; LANES];
        for step in 0..4 * others.len().div_ceil(LANES) {
            let class = [Class::Bits, Class::Long, Class::Short, Class::Wide][step % 4];
            let rest = &others[LANES * (step / 4)..];
            let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
            let label = Label { setup: self.setup, round: r, view, class };
            pad_these((crew, me, &label), these, &mut keys, loads, parts);
        }
        keys.zeroize();
    }

    /// Adds the weight at slot 0 times the words to the part of a plain place of a run.
    fn add_words(&mut self, load: &Load, part: &mut Part, words: Data) {
        let weight = self.weight(load.senders, 0);
        let count = if let Carry::Plain(at) = load.carry { self.plan.steps[at].count } else { 0 };
        let whole = tally::whole(&self.plan.terms, load.ring, count, words);
        if let Ring::L(n) = load.ring {
            part.join(&terms::weigh_l(whole.l(), &[], &Lam::embed(&self.z, &weight.ring, n), n));
        } else {
            part.join(&terms::weighed(load.ring, &whole, &Data::None, &weight));
        }
    }

    /// Whether the masks of all kept places of round r stand.
    fn masks_stand(&self, r: usize) -> bool {
        let mut good = true;
        for i in 0..self.plan.rounds[r - 1].len() {
            let step = &self.plan.steps[self.plan.rounds[r - 1][i]];
            if let (Kind::Kept, Some(mask)) = (step.kind, step.mask) {
                good &= self.store.point(mask).is_some();
            }
        }
        good
    }

    /// Stores the star of a packed place modulo 2^n.
    fn keep_star(&mut self, place: usize) {
        let step = &self.plan.steps[place];
        if let (Some(form), Ring::Z(n), true) = (&step.form, step.ring, step.packed.is_some())
            && let Some((x, s)) = form.star
        {
            let (left, right) = (self.store.point(x).wide(), self.store.point(s).wide());
            let points = crate::lam::star(self.small, left, right, n);
            self.store.stars.push(((x, s), Data::Wide(points)));
        }
    }

    /// The covers of the bundles modulo 2^n of a batch.
    fn covers(&self, r: usize, loads: &[Load]) -> Vec<Data> {
        if let (Some(crew), true) = (&self.state().crew, self.holds(rule::COVERS)) {
            let label = Label { setup: self.setup, round: r, view: self.g, class: Class::Wide };
            vectors::wide_covers(&self.plan, crew, self.me, &label, loads)
        } else {
            Vec::new()
        }
    }

    /// The own part of a plain place, but for bits in a run.
    fn plain(&mut self, load: &Load) -> Result<Option<Part>, Abort> {
        let whole = self.plan.run && load.ring == Ring::Bit;
        match load.carry {
            Carry::Plain(at) if (load.senders >> self.me) & 1 == 1 && !whole => Ok(Some(self.part(at)?)),
            _ => Ok(None),
        }
    }

    fn plain_all(&mut self, loads: &[Load], parts: &mut Vec<Option<Part>>) -> Result<(), Abort> {
        for i in 0..loads.len() {
            parts.push(self.plain(&loads[i])?);
        }
        Ok(())
    }

    /// Appends the list of an input or a note.
    fn put_own(&mut self, at: usize, ring: Ring, out: &mut Vec<u8>) -> Result<(), Abort> {
        let note = matches!(self.plan.steps[at].kind, Kind::Note(_));
        if note && ring == Ring::Bit {
            wire::put_bits(out, self.store.handed[at].words(), self.plan.steps[at].count);
        } else {
            put(out, &self.part(at)?, ring, self.plan.steps[at].count);
        }
        Ok(())
    }

    /// The same, also to the own lists.
    fn put_list(&mut self, at: usize, ring: Ring, out: &mut Vec<u8>) -> Result<(), Abort> {
        let from = out.len();
        self.put_own(at, ring, out)?;
        ct::open_slice(&out[from..]);
        self.lists.extend_from_slice(&out[from..]);
        Ok(())
    }

    /// Adds the word or the cover to the own term of a vector on bits or residues.
    fn hide(&self, r: usize, load: &Load, words: &[Data], sum: &mut Data) {
        let (me, terms, class) = (self.me, self.plan.terms, load.ask.class);
        if let Some(word) = load.word {
            let plain = matches!(load.carry, Carry::Plain(_));
            let a = if plain { vectors::weight(&terms, class, load.senders, me, 0) } else { 1 };
            vectors::add_scaled(&terms, class, sum, &words[word], a);
        } else if let (Some(crew), true) = (&self.state().crew, self.holds(rule::COVERS)) {
            let label = Label { setup: self.setup, round: r, view: self.g, class };
            vectors::cover(&terms, crew, me, &label, load, sum);
        }
    }

    /// Appends the own term of a bundle, or of a plain place on bits of a run, under its word or cover.
    fn put_term(&self, r: usize, load: &Load, words: &[Data], cover: &[u64], out: &mut Vec<u8>) {
        let mut sum = vectors::term(&self.plan, &self.store, load, self.me);
        if load.ask.class != Class::Wide {
            self.hide(r, load, words, &mut sum);
        } else if let Some(word) = load.word {
            add_wide(&mut sum, words[word].wide());
        } else {
            add_wide(&mut sum, cover);
        }
        vectors::put(&self.plan.terms, load, &sum, out);
    }

    /// Appends one vector, if this party sends it.
    fn put_load(
        &mut self,
        (r, load): (usize, &Load),
        part: &mut Option<Part>,
        (words, cover): (&[Data], &[u64]),
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        if (load.senders >> self.me) & 1 == 0 {
            return Ok(());
        }
        if let (Some(part), Carry::Plain(at)) = (part, &load.carry) {
            if let Some(word) = load.word {
                self.add_words(load, part, copy(&words[word]));
            }
            put(out, part, load.ring, self.plan.steps[*at].count);
        } else if let Carry::List(at) = load.carry {
            return self.put_list(at, load.ring, out);
        } else if let Carry::Bare(at) = load.carry {
            let points = vectors::part(&self.plan, &self.store, &self.plan.steps[at]);
            vectors::put(&self.plan.terms, load, &points, out);
        } else {
            self.put_term(r, load, words, cover, out);
        }
        Ok(())
    }

    fn put_all(
        &mut self,
        (r, loads): (usize, &[Load]),
        parts: &mut [Option<Part>],
        (words, covers): (&[Data], &[Data]),
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        for i in 0..loads.len() {
            let cover = if i < covers.len() { covers[i].wide() } else { &[] };
            self.put_load((r, &loads[i]), &mut parts[i], (words, cover), out)?;
        }
        Ok(())
    }

    /// The vectors of the own message of round r.
    fn places_firm(&mut self, r: usize, words: &[Data]) -> Result<Vec<u8>, Abort> {
        let loads = self.plan.loads(r);
        let mut parts = Vec::with_capacity(loads.len());
        if !self.masks_stand(r) {
            return Err(Abort::Order);
        }
        if self.z.is_empty() && self.plan.firm_bits() > 0 {
            self.z = Lam::powers(self.small, self.plan.firm_bits());
        }
        for i in 0..self.plan.rounds[r - 1].len() {
            self.keep_star(self.plan.rounds[r - 1][i]);
        }
        let covers = self.covers(r, &loads);
        self.plain_all(&loads, &mut parts)?;
        self.pad_all(r, &loads, &mut parts);
        let mut out = Vec::with_capacity(self.plan.sent(r, self.me));
        self.lists.clear();
        self.put_all((r, &loads), &mut parts, (words, &covers), &mut out)?;
        Ok(out)
    }

    /// Whether the preimages of all other preparers open their notes.
    fn unlocks(&self, all: &[usize], reply: &[u8]) -> bool {
        let (mut at, mut good) = (0, true);
        for i in 0..all.len() {
            if let (Some(note), true) = (self.plan.steps[self.plan.locks()[i].0].public, all[i] != self.me) {
                let mut bytes = Vec::with_capacity(64);
                wire::put_bits(&mut bytes, self.store.public(note).words(), 512);
                good &= bytes == tally::lock(&self.rid, all[i], &reply[at..at + 32]);
                at += 32;
            }
        }
        good
    }

    /// Erases the wires of link and check, and the crew.
    fn release(&mut self) {
        for i in self.plan.own_wires..self.plan.nodes.len() {
            self.store.points[i] = Data::None;
            self.store.values[i] = Data::None;
        }
        (self.state_mut().phase, self.stage, self.link) = (Phase::Ready, Stage::Passed, None);
        self.state_mut().crew = None;
    }

    /// finish: it takes the preimages of all other preparers. A refusal changes nothing.
    pub(super) fn finish_firm(&mut self, reply: &[u8]) -> Result<Digest, Abort> {
        let all = members(self.plan.parties.preparers);
        if self.phase() != Phase::Locked || self.stage != Stage::Verdict {
            return Err(Abort::Order);
        }
        if reply.len() != 32 * (all.len() - 1) {
            return Err(Abort::Malformed);
        }
        if !self.unlocks(&all, reply) && self.holds(firm_rule::LOCK) {
            return Err(Abort::Test);
        }
        self.release();
        Ok(self.g)
    }
}
