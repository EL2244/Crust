//! Runs: programs after the message, which grow round by round.
use super::*;
use crate::rule;

// The ranges of positions start at multiples of 2^32.
const _: () = assert!(usize::BITS == 64);

/// A check of a run.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Checked {
    /// The number of the name of its streams.
    pub name: usize,
    pub folds: Vec<Folds>,
    /// The round of its Verdict.
    pub verdict: usize,
    /// The regions among which its blinds lie, and its own wires: the first, and the first after them.
    pub regions: (usize, usize),
    pub wires: (usize, usize),
    /// The rule under which tests leave it out.
    pub rule: u64,
}

impl Clone for Checked {
    fn clone(&self) -> Checked {
        Checked { folds: self.folds.clone(), ..*self }
    }
}

/// An open place of degree three.
struct Ahead {
    place: usize,
    dot: Dot,
    inner: Dot,
    linear: Wire,
    name: usize,
    kept: bool,
    rule: u64,
}

/// How far a run under construction has come.
#[derive(Default)]
pub(super) struct Growth {
    fixed: bool,
    /// Whether a check covers the line, for all lines that have their names.
    covered: Vec<bool>,
    /// The steps, wires and regions of the last plan.
    steps: usize,
    nodes: usize,
    regions: usize,
    ahead: Vec<Ahead>,
    /// The lines, checks and early places that have taken their rules.
    tagged: (usize, usize, usize),
    #[cfg(feature = "firm")]
    tallies: usize,
    without: u64,
}

/// The small ring, the check ring and the lanes of a group, in the order of coins, blinds and Verdict.
pub(super) const RINGS: [(Ring, Ring, usize); 3] =
    [(Ring::Bit, Ring::K, 256), (Ring::Residue, Ring::F, 11), (Ring::Short, Ring::P26, 26)];

fn product_of(list: &[usize]) -> usize {
    let mut out = 1;
    for i in 0..list.len() {
        out *= list[i];
    }
    out
}

/// Block counts of least total whose product exceeds n, on this many levels, as far as counts from 2 to 8 allow.
pub(crate) fn least(n: usize, levels: usize) -> Vec<usize> {
    let most = (usize::BITS - n.leading_zeros()) as usize;
    let mut out = vec![2; larger(most.div_ceil(3), if levels < most { levels } else { most })];
    while product_of(&out) <= n {
        out = vec![out[0] + 1; out.len()];
    }
    for i in 0..out.len() {
        if out[i] > 2 && product_of(&out) / out[i] * (out[i] - 1) > n {
            out[i] -= 1;
        }
    }
    out
}

/// A ring of a new check: its lines, the block counts that fix the round of Open, its whole products if they
/// alone fold, and the last round after which a line's wire or reply stands, or the caller's round if later.
struct Due {
    ring: Ring,
    small: Vec<usize>,
    whole: Vec<usize>,
    blocks: Vec<usize>,
    split: bool,
    single: usize,
    stands: usize,
}

impl Due {
    /// The round of Open that the ring asks for, or 0 if it has no level.
    fn open(&self) -> usize {
        if self.blocks.is_empty() { 0 } else { self.stands + self.blocks.len() + 1 }
    }

    /// The block counts, where Open is sent in this round.
    fn counts(&self, open: usize) -> Vec<usize> {
        if self.single > 0 { least(self.single, open - 1 - self.stands) } else { self.blocks.clone() }
    }
}

fn tag_lines(lines: &mut [Line], from: usize, rule: u64) {
    for i in from..lines.len() {
        if lines[i].rule & rule::EARLY_ROWS == 0 {
            lines[i].rule |= rule;
        }
    }
}

fn tag_places(ahead: &mut [Ahead], from: usize, rule: u64) {
    for i in from..ahead.len() {
        ahead[i].rule |= rule;
    }
}

fn tag_checks(checks: &mut [Checked], from: usize, rule: u64) {
    for i in from..checks.len() {
        checks[i].rule |= rule;
    }
}

/// Whether a place is open and has no product.
fn open_and_linear(step: &Step) -> bool {
    if let (Kind::Open, Some(form), None) = (step.kind, &step.form, step.dot) {
        form.products.is_empty()
    } else {
        false
    }
}

/// Whether a run, or a plan on a covering, takes such a wire.
pub(super) fn taken(node: &Node) -> bool {
    match node.op {
        Op::OfSet(_) => false,
        Op::Given => node.known == 0,
        _ => true,
    }
}

/// The stream that takes the place of this one in a run.
fn in_runs(stream: Use) -> Use {
    if stream == Use::Mask { Use::RunMask } else { Use::RunBlind }
}

/// The first block of region i in a stream of runs. Each class of a position has its own range. So no block is read
/// under two moduli, whatever two requests lay there, and refused strings show nothing of a piece that serves.
fn first_block(regions: &[Region], i: usize, stream: Use) -> usize {
    let r = &regions[i];
    if let Some(first) = r.copy {
        return regions[first].start;
    }
    let class = (r.unit == Unit::String) as usize + 2 * (r.unit == Unit::Short) as usize;
    let mut start = (4 * r.name.1 + class + 3 * matches!(r.unit, Unit::Number(_)) as usize) << 32;
    for k in 0..i {
        let other = &regions[k];
        if other.stream == stream && other.name == r.name && other.start >> 32 == start >> 32 {
            start = larger(start, other.start + other.unit.blocks(other.len));
        }
    }
    start
}

/// Whether each round up to rounds has a kept place.
fn kept_in(steps: &[Step], rounds: usize) -> Vec<bool> {
    let mut kept = vec![false; rounds + 1];
    for i in 0..steps.len() {
        kept[steps[i].round] |= steps[i].kind == Kind::Kept;
    }
    kept
}

/// Lists the places from number from on under their rounds.
fn file(rounds: &mut [Vec<usize>], steps: &[Step], from: usize) {
    for i in from..steps.len() {
        rounds[steps[i].round - 1].push(i);
    }
}

/// The lines that these rings test.
fn counted(rings: &[Due]) -> usize {
    let mut out = 0;
    for i in 0..rings.len() {
        out += rings[i].small.len() + rings[i].whole.len();
    }
    out
}

impl Program {
    /// An empty run among the online parties. fixed says that the set is fixed, and folds that its checks fold.
    pub fn run(terms: &Terms, online: Set, fixed: bool, folds: bool) -> Program {
        let parties = Parties { preparers: online, outsiders: 0, wide: online, narrow: online, folds };
        let mut out = Program::new(terms, parties);
        (out.plan.run, out.growth.fixed, out.follows, out.packs) = (true, fixed, true, false);
        out.need((terms.slots == 1) | !folds);
        out
    }

    /// Leaves rules on the form of a run out.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64) {
        self.growth.without = rules;
        #[cfg(feature = "firm")]
        if let (Some(firm), true) = (&mut self.plan.firm, rule::off(rules, crate::firm::rule::SPAN)) {
            firm.span = self.plan.terms.slots;
        }
    }

    /// Gives the present name to the lines that have none. A line with no place is a claim.
    fn settle(&mut self) {
        for i in self.growth.covered.len()..self.plan.lines.len() {
            self.name_line(i);
        }
    }

    fn name_line(&mut self, i: usize) {
        self.need(self.plan.lines[i].wire.is_some() | self.plan.lines[i].public.is_some());
        self.plan.lines[i].name = self.name.0;
        self.growth.covered.push(false);
    }

    /// Later rows belong to attempt number name. Its later masks and blinds count from block 2^32 (4 position + class),
    /// after those that earlier calls have drawn there. The classes are bits, q, p and 2^n, each with its check ring.
    pub fn named(&mut self, name: usize, position: usize) {
        self.need(self.plan.run & (position < 1 << 16));
        self.settle();
        self.name = (name, position);
    }

    /// Rows, checks and early places added since the last such call take this rule, which tests leave out.
    /// The row of an early place has the place's rule at late. Callers take bits 44 on, in firm plans to 50.
    pub fn tag(&mut self, rule: u64) {
        tag_lines(&mut self.plan.lines, self.growth.tagged.0, rule);
        tag_places(&mut self.growth.ahead, self.growth.tagged.2, rule);
        tag_checks(&mut self.plan.checks, self.growth.tagged.1, rule);
        self.growth.tagged = (self.plan.lines.len(), self.plan.checks.len(), self.growth.ahead.len());
        #[cfg(feature = "firm")]
        if let Some(firm) = &mut self.plan.firm {
            for i in self.growth.tallies..firm.tallies.len() {
                firm.tallies[i].rule |= rule;
            }
            self.growth.tallies = firm.tallies.len();
        }
    }

    /// Whether a wire holds residues modulo p in the present slot and stands before this round.
    fn before(&self, w: Wire, round: usize) -> bool {
        let node = &self.plan.nodes[w.0];
        (node.ring == Ring::Short) & (node.slot == self.slot) & (node.ready < round)
    }

    /// An open place modulo p of degree three in this round, in a run with no folds: lane o is the linear part plus the
    /// sum over the rows r of inner of lane o of the left entry (0, r) times lane r cols + o of inner, which has one
    /// outer lane. It has no row until late keeps inner.
    pub fn early(&mut self, left: View, inner: Dot, linear: Wire, round: usize) -> (Early, Public) {
        let (online, count) = (self.plan.parties.preparers, inner.cols);
        let right = View { wire: linear, start: 0, row: 0, step: 1 };
        let dot = Dot { left, right, outer: count, rows: 1, cols: 1, inner: inner.rows };
        self.dotted(&inner, None);
        self.dotted(&dot, Some(linear));
        self.need(self.before(left.wire, round) & self.before(linear, round));
        self.need(self.before(inner.left.wire, round) & self.before(inner.right.wire, round));
        self.need(self.plan.run & !self.plan.parties.folds & (inner.outer == 1));
        let place = self.step(round, Kind::Open, Ring::Short, count, online);
        let public = self.shown(Ring::Short, count, round, false);
        let step = &mut self.plan.steps[place];
        (step.public, step.slot, step.form) = (Some(public), self.slot, Some(Form::linear(linear)));
        (step.dot, step.inner) = (Some(dot), Some(inner));
        self.growth.ahead.push(Ahead { place, dot, inner, linear, name: self.name.0, kept: false, rule: 0 });
        (Early(self.growth.ahead.len() - 1), public)
    }

    /// Keeps inner after the early round (or in it, if firm) and past round after. Adds rows for both places.
    pub fn late(&mut self, early: Early, after: usize) -> Wire {
        let a = &self.growth.ahead[early.0];
        let (place, mut dot, inner, form) = (a.place, a.dot, a.inner, Form::linear(a.linear));
        let (fits, rule, before) = (!a.kept & (a.name == self.name.0), rule::EARLY_ROWS | a.rule, self.slot);
        let step = &self.plan.steps[place];
        let (round, slot, public) = (step.round, step.slot, step.public);
        self.need(fits);
        (self.growth.ahead[early.0].kept, self.slot) = (true, slot);
        #[cfg(feature = "firm")]
        let round = round.saturating_sub(self.plan.firm.is_some() as usize);
        let kept = self.keep_dot(inner, self.plan.parties.preparers, larger(after, round));
        let mut line = Line::plain((Ring::Short, dot.outer), form, (None, public), Some(slot), rule);
        dot.right.wire = kept;
        line.dot = Some(dot);
        self.plan.lines.push(line);
        self.slot = before;
        kept
    }

    /// The round after which a wire stands, or 0 if there is none.
    fn ready_if(&self, w: Option<Wire>) -> usize {
        if let Some(w) = w { self.ready(w) } else { 0 }
    }

    fn shown_if(&self, p: Option<Public>) -> usize {
        if let Some(p) = p { self.ready_public(p) } else { 0 }
    }

    fn dot_ready(&self, dot: Option<Dot>) -> usize {
        if let Some(dot) = dot { larger(self.ready(dot.left.wire), self.ready(dot.right.wire)) } else { 0 }
    }

    /// The last round after which a wire or the reply of a line stands.
    fn line_stands(&self, line: &Line) -> usize {
        let mut out = larger(self.ready_if(line.form.linear), self.ready_if(line.wire));
        out = larger(out, larger(self.shown_if(line.public), self.dot_ready(line.dot)));
        #[cfg(feature = "firm")]
        if let Some((x, s)) = line.form.star {
            out = larger(out, larger(self.ready(x), self.ready(s)));
        }
        for k in 0..line.parts.len() {
            out = larger(out, self.ready(line.parts[k]));
        }
        for t in 0..line.form.products.len() {
            let (left, right) = line.form.products[t];
            out = larger(out, larger(self.ready(left), self.ready(right)));
        }
        out
    }

    /// The same for these lines.
    pub(super) fn stands(&self, lines: &[usize]) -> usize {
        let mut out = 0;
        for i in 0..lines.len() {
            out = larger(out, self.line_stands(&self.plan.lines[lines[i]]));
        }
        out
    }

    /// The slots in which a line has parts, one bit for each.
    fn line_slots(&self, line: &Line) -> u32 {
        let mut out = 1 << line.slot.unwrap_or(0);
        for k in 0..line.parts.len() {
            out |= 1 << self.plan.nodes[line.parts[k].0].slot;
        }
        out
    }

    /// The same for these lines.
    fn slots_of(&self, lines: &[usize]) -> u32 {
        let mut out = 0;
        for i in 0..lines.len() {
            out |= self.line_slots(&self.plan.lines[lines[i]]);
        }
        out
    }

    /// Marks the lines of the present name that no check covers, and lists them.
    fn cover(&mut self) -> Vec<usize> {
        let (lines, covered, mut among) = (&self.plan.lines, &mut self.growth.covered, Vec::new());
        for i in 0..lines.len() {
            if !covered[i] & (lines[i].name == self.name.0) {
                among.push(i);
                covered[i] = true;
            }
        }
        among
    }

    /// Ring number i of a check on these lines.
    fn due(&self, among: &[usize], i: usize, after: usize) -> Due {
        let (small, ring, pack) = RINGS[i];
        let (small, whole, groups, single) = self.sorted(among, small, ring, pack);
        let (blocks, split) = self.eights(ring, pack, (groups, single), 0);
        let stands = larger(after, larger(self.stands(&small), self.stands(&whole)));
        if (groups == 0) & !blocks.is_empty() {
            Due { ring, small, whole, blocks: least(single, 0), split, single, stands }
        } else {
            Due { ring, small, whole, blocks, split, single: 0, stands }
        }
    }

    /// The rings that have lines, the round of Open and the round of Verdict.
    fn rings_due(&self, among: &[usize], after: usize) -> (Vec<Due>, usize, usize) {
        let (mut rings, mut open, mut last) = (Vec::new(), 0, 0);
        for i in 0..3 {
            let due = self.due(among, i, after);
            open = larger(open, due.open());
            if due.small.len() + due.whole.len() > 0 {
                last = larger(last, due.stands);
                rings.push(due);
            }
        }
        (rings, open, larger(last, open) + 1)
    }

    /// The senders of Open.
    fn openers(&self) -> Set {
        let mut panel = self.plan.parties.preparers;
        while rule::off(self.growth.without, rule::OPEN_FROM_ALL)
            && panel.count_ones() as usize > self.plan.terms.f + 1
        {
            panel ^= 1 << (31 - panel.leading_zeros());
        }
        panel
    }

    fn level(&mut self, ring: Ring, blocks: usize, round: usize) -> Place {
        let at = self.step(round, Kind::Kept, ring, 2 * blocks - 2, self.plan.parties.preparers);
        self.masked(at, Family::All, 0);
        Place(at)
    }

    /// The places of the levels, which follow round weighed.
    fn levels(&mut self, ring: Ring, blocks: &[usize], weighed: usize) -> Vec<Place> {
        let mut out = Vec::new();
        for l in 0..blocks.len() {
            out.push(self.level(ring, blocks[l], weighed + 1 + l));
        }
        out
    }

    /// The last mask and the place of Open, if there are levels.
    fn last(&mut self, ring: Ring, levels: usize, open: usize) -> Option<(Wire, Place)> {
        if levels == 0 {
            return None;
        }
        let mask = self.drawn(Use::Mask, Family::All, ring, 1);
        let at = self.step(open, Kind::Open, ring, 1, self.openers());
        self.plan.steps[at].public = Some(self.shown(ring, 1, open, false));
        Some((mask, Place(at)))
    }

    /// The blinds in a further slot. A slot with no row has the part zero, which needs no blind.
    fn copy_if(&mut self, used: bool, blinds: Wire, slot: usize, first: usize) -> Wire {
        let (ring, count) = (self.plan.nodes[blinds.0].ring, self.count(blinds));
        if used { self.apart(Use::Blind, ring, count, slot, Some(first)) } else { blinds }
    }

    /// The blinds in the slots from 1 on, where the last region holds those of slot 0.
    fn copies(&mut self, blinds: Wire, used: u32) -> Vec<Wire> {
        let (first, mut out) = (self.plan.regions.len() - 1, Vec::new());
        for slot in 1..self.plan.terms.slots {
            out.push(self.copy_if((used >> slot) & 1 == 1, blinds, slot, first));
        }
        out
    }

    /// The places and wires of one ring.
    fn folds(&mut self, due: &Due, open: usize, verdict: usize) -> Folds {
        let (ring, blocks) = (due.ring, due.counts(open));
        let weighed = if blocks.is_empty() { verdict - 1 } else { open - 1 - blocks.len() };
        let levels = self.levels(ring, &blocks, weighed);
        let last = self.last(ring, blocks.len(), open);
        let tested = 1 + last.is_some() as usize;
        let blinds = self.apart(Use::Blind, ring, tested * self.plan.terms.n, 0, None);
        let further = self.copies(blinds, self.slots_of(&due.small));
        let (small, whole, split) = (due.small.clone(), due.whole.clone(), due.split);
        let (by_slot, alone) = (Vec::new(), false);
        Folds {
            ring,
            small,
            whole,
            weighed,
            blocks,
            levels,
            split,
            last,
            tested,
            blinds,
            further,
            by_slot,
            alone,
        }
    }

    fn all_folds(&mut self, rings: &[Due], open: usize, verdict: usize) -> Vec<Folds> {
        let mut out = Vec::new();
        for i in 0..rings.len() {
            out.push(self.folds(&rings[i], open, verdict));
        }
        out
    }

    /// A check on all rows of the present name that no earlier check covers. It sends nothing up to round after.
    pub fn check(&mut self, after: usize) -> Check {
        self.settle();
        let (among, before) = (self.cover(), self.slot);
        let (rings, open, verdict) = self.rings_due(&among, after);
        self.need(self.plan.run & !among.is_empty() & self.plan.verdict_in(verdict).is_none());
        self.need(counted(&rings) == among.len());
        let (regions, wires) = (self.plan.regions.len(), self.plan.nodes.len());
        self.slot = 0;
        let folds = self.all_folds(&rings, open, verdict);
        self.slot = before;
        let (regions, wires) = ((regions, self.plan.regions.len()), (wires, self.plan.nodes.len()));
        let (name, rule) = (self.name.0, rule::CHECKS);
        self.plan.checks.push(Checked { name, folds, verdict, regions, wires, rule });
        Check(self.plan.checks.len() - 1)
    }

    /// In a firm run, a check on all rows of the present name that no earlier check covers and that stand after round
    /// upto or before. It sends nothing up to round after.
    #[cfg(feature = "firm")]
    pub fn tally(&mut self, upto: usize, after: usize) -> Check {
        self.settle();
        let mut among = Vec::new();
        for i in 0..self.plan.lines.len() {
            if !self.growth.covered[i] && self.plan.lines[i].name == self.name.0 && self.stands(&[i]) <= upto
            {
                among.push(i);
                self.growth.covered[i] = true;
            }
        }
        self.need(self.plan.run && (!self.plan.is_audit() || self.plan.tallies().is_empty()));
        self.tallied(&among, after)
    }

    /// The round in which the Verdict of a check is sent.
    pub fn verdict(&self, check: Check) -> usize {
        self.plan.checks[check.0].verdict
    }

    /// Whether the round before this one has a Verdict and no kept place.
    fn after_verdict(&self, round: usize, kept: &[bool]) -> bool {
        !kept[round - 1] & self.plan.verdict_in(round - 1).is_some()
    }

    /// Whether a place may have its senders in this round.
    fn sent_by(&self, round: usize, all: bool, linear: bool, kept: &[bool]) -> bool {
        if round == 1 {
            linear & (all | self.growth.fixed)
        } else {
            all || (linear && self.after_verdict(round, kept))
        }
    }

    /// Rule (R3) for a place. kept says for each round whether it has a kept place.
    fn admits(&self, step: &Step, kept: &[bool]) -> bool {
        let kind = ((step.kind == Kind::Kept) | (step.kind == Kind::Open)) & step.also.is_empty();
        // A packed place runs before all honest parties have sent, as one on a panel does.
        let whole = step.packed.is_none() | (step.kind == Kind::Kept);
        let all = (step.senders == self.plan.parties.preparers) & whole;
        let free = step.form.is_none() & rule::off(self.growth.without, rule::OPEN_FROM_ALL);
        kind & (self.sent_by(step.round, all, open_and_linear(step), kept) | free)
    }

    fn place_region(&mut self, i: usize) {
        let r = self.plan.regions[i];
        self.need((r.stream != Use::Source) & (r.family == Family::All) & (r.also == 0));
        let stream = in_runs(r.stream);
        let start = first_block(&self.plan.regions, i, stream);
        let r = &mut self.plan.regions[i];
        (r.stream, r.start, r.apart) = (stream, start, true);
    }

    /// Turns the new regions to the streams of runs, closes them and fixes their places.
    fn place(&mut self) {
        for i in self.growth.regions..self.plan.regions.len() {
            self.place_region(i);
        }
    }

    /// Whether a run takes all new wires, and each can stand within 255 rounds.
    fn takes_all(&self) -> bool {
        let mut good = true;
        for i in self.growth.nodes..self.plan.nodes.len() {
            good &= taken(&self.plan.nodes[i]) & (self.plan.nodes[i].ready < 256);
        }
        good
    }

    /// The last round with a place or a Verdict.
    fn last_round(&self) -> usize {
        let mut rounds = self.plan.rounds.len();
        for i in 0..self.plan.checks.len() {
            rounds = larger(rounds, self.plan.checks[i].verdict);
        }
        for i in self.growth.steps..self.plan.steps.len() {
            rounds = larger(rounds, self.plan.steps[i].round);
        }
        #[cfg(feature = "firm")]
        let rounds = larger(rounds, self.plan.last_reveal());
        rounds
    }

    /// A new kept place can stand beside the Verdict before an old panel, so all places are tested again.
    fn admits_all(&self, rounds: usize) -> bool {
        #[cfg(feature = "firm")]
        if self.plan.firm.is_some() {
            return self.admits_firm_run();
        }
        let (kept, mut good) = (kept_in(&self.plan.steps, rounds), true);
        for i in 0..self.plan.steps.len() {
            good &= self.admits(&self.plan.steps[i], &kept);
        }
        good
    }

    /// The plan so far. Order if a rule was broken. A run refuses a plan that adds a place to a round that was sent.
    pub fn grow(&mut self) -> Result<Plan, Abort> {
        self.settle();
        self.place();
        #[cfg(feature = "whitened")]
        self.fit_numbers();
        self.unmixed();
        let rounds = self.last_round();
        self.need(self.plan.run & self.plan.ties.is_empty() & self.plan.numbers.is_empty());
        self.need(rounds < 256);
        if self.refused {
            return Err(Abort::Order);
        }
        self.need(self.takes_all() & self.admits_all(rounds));
        if self.refused {
            return Err(Abort::Order);
        }
        self.plan.rounds.resize(rounds, Vec::new());
        file(&mut self.plan.rounds, &self.plan.steps, self.growth.steps);
        #[cfg(all(feature = "whitened", feature = "firm"))]
        if !self.plan.reads_few() {
            self.refused = true;
            return Err(Abort::Order);
        }
        let g = &mut self.growth;
        (g.steps, g.nodes, g.regions) =
            (self.plan.steps.len(), self.plan.nodes.len(), self.plan.regions.len());
        Ok(self.plan.clone())
    }
}

impl Plan {
    /// The check whose Verdict is sent in round r of a run.
    pub(crate) fn verdict_in(&self, r: usize) -> Option<usize> {
        let mut out = None;
        for i in 0..self.checks.len() {
            if self.checks[i].verdict == r {
                out = Some(i);
            }
        }
        out
    }

    /// The rings of this Verdict, or none.
    pub(crate) fn rings_in(&self, r: usize) -> Vec<Ring> {
        let mut out = Vec::with_capacity(3);
        if let Some(c) = self.verdict_in(r) {
            for i in 0..self.checks[c].folds.len() {
                out.push(self.checks[c].folds[i].ring);
            }
        }
        out
    }

    /// Bytes of one element of each of these rings.
    pub(crate) fn tail(&self, r: usize) -> usize {
        let (rings, mut sum) = (self.rings_in(r), 0);
        for i in 0..rings.len() {
            sum += rings[i].bytes(1);
        }
        sum
    }

    /// Whether all lists of a plan that is not longer stand unchanged at the start, but for the rules of tests. Then
    /// new wires lie in new regions, and these follow the old ones.
    fn begins_with(&self, old: &Plan) -> bool {
        let mut good = self.nodes[..old.nodes.len()] == old.nodes[..];
        good &= self.steps[..old.steps.len()] == old.steps[..];
        good &= self.publics[..old.publics.len()] == old.publics[..];
        good &= self.regions[..old.regions.len()] == old.regions[..];
        good & same_lines(&self.lines, &old.lines) & same_checks(&self.checks, &old.checks)
    }

    /// Whether it is a run on the terms and parties of another, with no list shorter than there.
    fn covers(&self, old: &Plan) -> bool {
        let mut good = self.run & old.run & (self.terms == old.terms) & (self.parties == old.parties);
        good &= (self.nodes.len() >= old.nodes.len()) & (self.publics.len() >= old.publics.len());
        good &= (self.steps.len() >= old.steps.len()) & (self.checks.len() >= old.checks.len());
        good &= (self.regions.len() >= old.regions.len()) & (self.rounds.len() >= old.rounds.len());
        good & (self.lines.len() >= old.lines.len())
    }

    /// Whether this plan of a run extends an earlier one whose rounds up to done were sent.
    pub(crate) fn extends(&self, old: &Plan, done: usize) -> bool {
        if !self.covers(old) || !self.begins_with(old) {
            return false;
        }
        #[cfg(feature = "firm")]
        if !self.extends_firm(old, done) {
            return false;
        }
        #[cfg(feature = "sealed")]
        if !self.extends_seals(old) {
            return false;
        }
        let mut good = true;
        for i in old.steps.len()..self.steps.len() {
            good &= self.steps[i].round > done;
        }
        for i in old.nodes.len()..self.nodes.len() {
            good &= in_time(&self.nodes[i], done);
        }
        for i in old.publics.len()..self.publics.len() {
            good &= self.publics[i].ready >= done;
        }
        for i in old.checks.len()..self.checks.len() {
            good &= weighed_from(&self.checks[i].folds, done);
        }
        good
    }
}

/// Whether two lines differ in their rules alone.
fn same_line(a: &Line, b: &Line) -> bool {
    let Line { ring, count, form, wire, public, slot, rule: _, dot, parts, name } = a;
    let good = (*ring == b.ring) & (*count == b.count) & (*form == b.form) & (*wire == b.wire);
    let good = good & (*public == b.public) & (*slot == b.slot) & (*dot == b.dot);
    good & (*parts == b.parts) & (*name == b.name)
}

/// The same for two checks.
fn same_check(a: &Checked, b: &Checked) -> bool {
    let Checked { name, folds, verdict, regions, wires, rule: _ } = a;
    let good = (*name == b.name) & (*folds == b.folds) & (*verdict == b.verdict);
    good & (*regions == b.regions) & (*wires == b.wires)
}

/// Whether the old lines stand at the start of the new ones, but for their rules.
fn same_lines(new: &[Line], old: &[Line]) -> bool {
    let mut good = true;
    for i in 0..old.len() {
        good &= same_line(&new[i], &old[i]);
    }
    good
}

/// The same for checks.
fn same_checks(new: &[Checked], old: &[Checked]) -> bool {
    let mut good = true;
    for i in 0..old.len() {
        good &= same_check(&new[i], &old[i]);
    }
    good
}

/// Whether a new wire is not a given one that stands before round done.
fn in_time(node: &Node, done: usize) -> bool {
    node.ready >= done || !matches!(node.op, Op::Given)
}

/// Whether all these rings take their weights from round done on.
fn weighed_from(folds: &[Folds], done: usize) -> bool {
    let mut good = true;
    for k in 0..folds.len() {
        good &= folds[k].weighed >= done;
    }
    good
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The blocks of each class in the stream of masks, when a check on bits and modulo p may take more levels on bits.
    fn blocks(late: usize) -> [(usize, usize); 2] {
        let terms = Terms { n: 4, f: 1, holders: [1; 64], long: crate::keys::Long::Aes, slots: 1 };
        let mut p = Program::run(&terms, 7, false, true);
        for (ring, ready) in [(Ring::Bit, 0), (Ring::Short, late)] {
            let x = p.given(ring, 64, ready, 0);
            let view = View { wire: x, start: 0, row: 0, step: 1 };
            let dot = Dot { left: view, right: view, outer: 1, rows: 1, cols: 1, inner: 64 };
            p.named(0, 0);
            p.keep_dot(dot, 7, 1);
        }
        p.named(0, 3);
        p.check(0);
        let plan = p.grow().unwrap();
        [Unit::Word, Unit::Short].map(|unit| {
            let here = |r: &&Region| (r.stream, r.unit, r.name) == (Use::RunMask, unit, (0, 3));
            let r = plan.regions.iter().find(here).unwrap();
            (r.start, r.start + unit.blocks(r.len))
        })
    }

    #[test]
    fn two_requests_read_no_block_under_two_moduli() {
        let (few, many) = (blocks(1), blocks(5));
        assert!(many[0].1 < few[0].1);
        assert!(few[0].1 <= many[1].0 && few[1].0 == many[1].0);
    }

    #[test]
    fn block_counts_have_the_least_total() {
        assert_eq!((least(1400, 0), least(1400, 4)), (vec![6, 6, 6, 7], vec![6, 6, 6, 7]));
        assert_eq!(
            (least(174, 3), least(174, 4), least(174, 99)),
            (vec![5, 6, 6], vec![3, 4, 4, 4], vec![2; 8])
        );
        assert_eq!(
            (least(1, 0), least(7, 0), least(8, 0), least(63, 2)),
            (vec![2], vec![8], vec![3, 3], vec![8, 8])
        );
    }
}
