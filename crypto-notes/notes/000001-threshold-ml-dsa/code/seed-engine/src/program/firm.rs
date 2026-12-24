//! Firm programs: batches among any 2f + 1 or more preparers and runs among any such online set, whose checks end in
//! tallies.
use super::*;
use crate::firm::pads;
use crate::firm::pads::Class;
use crate::firm::spot;
use crate::firm::words::Ask;
use crate::rule;

/// The place that opens X in one slot, with x_0 and the blind of X - x, both in this slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Last {
    pub slot: usize,
    pub mask: Wire,
    pub place: Place,
    pub blind: Wire,
}

/// A check in one ring, with a part in each slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Test {
    /// K, F, P26 or L.
    pub ring: Ring,
    /// Its lines, as in Folds, each list slot by slot. Weights go through all of small, then all of whole.
    pub small: Vec<usize>,
    pub whole: Vec<usize>,
    pub weighed: usize,
    /// The block counts, which serve all slots, and the place of each level.
    pub blocks: Vec<usize>,
    pub split: bool,
    pub levels: Vec<Place>,
    /// One for each slot with products, if there are levels.
    pub lasts: Vec<Last>,
    /// The blind of the sum of the rows, by slot, where the sum has a part. Empty if the ring has no row.
    pub rows: Vec<Option<Wire>>,
    /// The same for the gap of the ties.
    pub gap: Vec<Option<Wire>>,
}

/// A check that ends in a tally.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Tallied {
    /// The number of the name of its streams.
    pub name: usize,
    pub tests: Vec<Test>,
    /// The round of the commit. The reveal follows in the next.
    pub commit: usize,
    /// The regions of its blinds, and its own wires: the first, and the first after them.
    pub regions: (usize, usize),
    pub wires: (usize, usize),
    pub rule: u64,
}

impl Clone for Tallied {
    fn clone(&self) -> Tallied {
        Tallied { tests: self.tests.clone(), ..*self }
    }
}

/// A ring of a check before its places stand. single counts the products of a run with no groups.
struct Draft {
    ring: Ring,
    small: Vec<usize>,
    whole: Vec<usize>,
    blocks: Vec<usize>,
    split: bool,
    single: usize,
    stands: usize,
}

/// A vector of ties whose side is mu plus the reply of a sum place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Summed {
    pub tie: Tie,
    pub place: Place,
    pub mu: Wire,
}

/// What a firm program adds to its plan.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Firm {
    /// The slots of a bundle: slot s travels in set s / span. In a batch only set 0 is packed, and none if span is 1.
    pub span: usize,
    pub tallies: Vec<Tallied>,
    /// Whether it is an audit, which ends with its reveal.
    pub audit: bool,
    /// The bare places, and the notes of the lock by rank.
    pub bare: Vec<Place>,
    pub locks: Vec<Place>,
    pub summed: Vec<Summed>,
    /// The owner of each own claim and of each row of the link, by line.
    pub owners: Vec<(usize, usize)>,
    /// The bits of the check ring over 2^n, if the program names one.
    pub wide: usize,
    /// A round of a run whose reply has public bytes after its places, and their number.
    pub appended: (usize, usize),
}

impl Clone for Firm {
    fn clone(&self) -> Firm {
        let (tallies, bare, locks) = (self.tallies.clone(), self.bare.clone(), self.locks.clone());
        let (summed, owners) = (self.summed.clone(), self.owners.clone());
        let (span, audit, wide, appended) = (self.span, self.audit, self.wide, self.appended);
        Firm { span, tallies, audit, bare, locks, summed, owners, wide, appended }
    }
}

/// What a vector of a message carries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Carry {
    /// The packed places of one ring on a set of slots: each with its slot and its first lane there.
    Packed(Vec<(usize, usize, usize)>),
    /// A place that the coordinator adds up.
    Plain(usize),
    /// A place of bare points.
    Bare(usize),
    /// An input or a note.
    List(usize),
}

/// A vector of the messages of a round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Load {
    pub carry: Carry,
    pub ring: Ring,
    pub senders: Set,
    /// Its class, its elements and its slots. For a plain place of a batch the count is that of the bytes,
    /// the residues or, modulo 2^n, the units of 16 bits of its pads.
    pub ask: Ask,
    /// In a run, the number of its ask among those of the round.
    pub word: Option<usize>,
    pub bytes: usize,
}

/// The class of the streams that hide values of a ring.
pub(crate) fn class(ring: Ring) -> Class {
    match ring {
        Ring::Residue | Ring::F => Class::Long,
        Ring::Short | Ring::P26 => Class::Short,
        Ring::Z(_) | Ring::L(_) => Class::Wide,
        Ring::Large | Ring::Large6 => Class::Large,
        _ => Class::Bits,
    }
}

/// The words for count values of a ring at an unpacked place.
pub(crate) fn ask(terms: &Terms, ring: Ring, count: usize) -> Ask {
    let m = terms.small().m;
    let count = match ring {
        Ring::Bit | Ring::Z(_) => count.div_ceil(m),
        Ring::K | Ring::L(_) => count * 256 / m,
        Ring::F => 11 * count,
        Ring::P26 => 26 * count,
        _ => count,
    };
    Ask { class: class(ring), count, slots: (0, 1) }
}

/// The units, bytes or residues of the pads of a plain place of a batch.
fn padded(ring: Ring, count: usize, ask: Ask, bytes: usize) -> usize {
    match ring {
        Ring::Z(n) => pads::units(n) * count,
        Ring::L(n) => pads::units(n) * 256 * count,
        _ if ask.class == Class::Bits => bytes,
        _ => ask.count,
    }
}

/// Whether a firm program with a check ring of so many bits takes wires of this ring.
fn within(ring: Ring, bits: usize) -> bool {
    match ring {
        Ring::Z(n) => n <= bits,
        Ring::L(n) => n == bits,
        ring => !matches!(ring, Ring::P | Ring::Six | Ring::Large | Ring::Large6),
    }
}

/// Whether it takes this place, as far as values modulo 2^n go.
fn opens_wide(step: &Step, run: bool, bits: usize) -> bool {
    let open = (step.kind == Kind::Open) & step.parts.is_empty();
    let packed = step.packed.is_some() & (step.ring == Ring::Z(17)) & (bits == 17);
    !matches!(step.ring, Ring::Z(_)) | (open & (!run | packed))
}

/// The slots of these wires.
fn slots_of(nodes: &[Node], wires: &[Wire]) -> u32 {
    let mut out = 0;
    for k in 0..wires.len() {
        out |= 1 << nodes[wires[k].0].slot;
    }
    out
}

/// The slots of the bits of all numbers.
fn number_slots(nodes: &[Node], numbers: &[Numbers]) -> u32 {
    let mut out = 0;
    for k in 0..numbers.len() {
        for b in 0..numbers[k].bits.len() {
            out |= 1 << nodes[numbers[k].bits[b].0.0].slot;
        }
    }
    out
}

/// Whether a kept place lies one or two rounds before this one.
fn kept_before(steps: &[Step], round: usize) -> bool {
    let mut out = false;
    for i in 0..steps.len() {
        let other = &steps[i];
        out |= (other.kind == Kind::Kept) & (other.round < round) & (round <= other.round + 2);
    }
    out
}

/// Whether a form opens with no dot or products, and whether it has products or whole values, stars aside.
fn linear_or_small(step: &Step) -> (bool, bool) {
    let Some(form) = &step.form else { return (false, false) };
    let plain = form.products.is_empty();
    ((step.kind == Kind::Open) & step.dot.is_none() & plain, !plain | step.ring.whole())
}

/// Whether a wire reads no other than a drawn one modulo 2.
fn low_of_drawn(nodes: &[Node], op: &Op) -> bool {
    if let Op::Low(a) = op { matches!(nodes[a.0].op, Op::Drawn(..)) } else { true }
}

/// Whether a search takes a wire of the program, where bits are those of the check ring over 2^n.
fn searchable(nodes: &[Node], node: &Node, bits: usize) -> bool {
    let (drawn, whole) = (low_of_drawn(nodes, &node.op), node.ring.whole());
    let given = matches!(node.op, Op::Given);
    let wide = if let Ring::Z(n) = node.ring { (bits == 22) & ((n == 22) | !given) } else { true };
    (!given | (!whole & (node.known == 0))) & drawn & wide
}

/// Bits of the note of a lock.
pub(crate) const LOCK: usize = 512;

impl Program {
    fn firm_among(terms: &Terms, among: Set, run: bool) -> Program {
        let (count, f) = (among.count_ones() as usize, terms.f);
        let good = terms.valid() && terms.n == 3 * f + 1 && terms.slots == f + 1 && among >> terms.n == 0;
        let (list, mut narrow) = (members(among), 0);
        for i in 0..list.len() {
            narrow |= ((run | (i <= f)) as Set) << list[i];
        }
        let parties = Parties { preparers: among, outsiders: 0, wide: among, narrow, folds: count <= 3 * f };
        let mut out = Program::new(terms, parties);
        (out.refused, out.follows, out.packs, out.plan.run) = (!good || count <= 2 * f, true, !run, run);
        out.plan.firm = Some(Firm { span: larger(count.saturating_sub(2 * f), 1), ..Firm::default() });
        out
    }

    /// An empty firm batch, as after follow. It has folds if it has 3f or fewer preparers, packs on as many slots as
    /// these pass 2f, and starts with the notes of the lock. finish ends it.
    pub fn firm(terms: &Terms, preparers: Set) -> Program {
        let (mut out, list) = (Program::firm_among(terms, preparers, false), members(preparers));
        for i in 0..list.len() {
            let place = out.noted(list[i], Ring::Bit, LOCK, 1).0;
            out.extra().locks.push(place);
        }
        out
    }

    /// An empty firm run. All online parties send each place under words, but for bare places. Packed places travel on
    /// sets of up to as many slots as online parties pass 2f. early, late, grow and tag act as in other runs,
    /// but late may keep in the round of its early place, and products of bits and residues stand in dots only.
    pub fn firm_run(terms: &Terms, online: Set) -> Program {
        Program::firm_among(terms, online, true)
    }

    /// An empty audit: a firm run with one check, which ends with the reveal.
    pub fn firm_audit(terms: &Terms, online: Set) -> Program {
        let mut out = Program::firm_among(terms, online, true);
        out.extra().audit = true;
        out
    }

    /// What the plan adds. Calls on other programs mark them as refused.
    fn extra(&mut self) -> &mut Firm {
        self.refused |= self.plan.firm.is_none();
        self.plan.firm.get_or_insert(Firm::default())
    }

    /// The reply of this round of a firm run has so many public bytes after its places, which enter the chain. One round
    /// of a run takes them.
    pub fn append(&mut self, round: usize, bytes: usize) {
        self.need(self.plan.run && round > 0 && bytes > 0);
        self.refused |= self.extra().appended != (0, 0);
        self.extra().appended = (round, bytes);
    }

    /// Whether values modulo 2^n stand in a firm program that names a check ring of 22 bits or fewer for them, and no
    /// others of the rings that unmixed refuses. In a run they stand in packed places alone, with n and the ring at 17.
    pub(super) fn widens(&mut self) -> bool {
        let (bits, mut good) = (self.wide.unwrap_or(0), self.plan.firm.is_some());
        for i in 0..self.plan.nodes.len() {
            good &= within(self.plan.nodes[i].ring, bits);
        }
        for i in 0..self.plan.steps.len() {
            good &= opens_wide(&self.plan.steps[i], self.plan.run, bits);
        }
        if let Some(firm) = &mut self.plan.firm {
            firm.wide = bits;
        }
        good && bits <= 22
    }

    /// The small ring, the check ring and the lanes of a group, where those over 2^n come last.
    fn ring_at(&self, at: usize) -> (Ring, Ring, usize) {
        let bits = self.wide.unwrap_or(1);
        if at < 3 { runs::RINGS[at] } else { (Ring::Z(bits), Ring::L(bits), 256) }
    }

    /// Whether a place in this slot that all send travels in a bundle, while packing is on.
    pub(super) fn spans(&self, slot: usize) -> bool {
        match &self.plan.firm {
            Some(firm) => self.plan.run || (firm.span > 1 && slot < firm.span),
            None => true,
        }
    }

    /// A source that is also held in further slots, one bit for each, from the same pieces.
    pub fn source_in(&mut self, family: Family, ring: Ring, count: usize, slots: u32) -> Vec<Wire> {
        let fits = slots >> self.plan.terms.slots == 0 && (slots >> self.slot_of(ring)) & 1 == 0;
        self.need(fits && self.plan.is_firm() && matches!(ring, Ring::Bit | Ring::Residue | Ring::Short));
        self.drawn_in(Use::Source, family, ring, count, if fits { slots } else { 0 })
    }

    /// Ties on a given side, which is mu plus the reply of the sum place. Both wires lie in slot 0.
    pub fn tie_sum(&mut self, side: Wire, place: Place, mu: Wire) -> Tie {
        let (step, a, b) = (&self.plan.steps[place.0], &self.plan.nodes[side.0], &self.plan.nodes[mu.0]);
        let (given, drawn) = (matches!(a.op, Op::Given), matches!(b.op, Op::Drawn(..)));
        let kinds = (step.kind == Kind::Sum) & given & drawn & (b.ring == Ring::Residue);
        let sizes = (a.count == step.count) & (b.count == step.count) & (b.slot == 0);
        let good = kinds & sizes & (a.ready >= step.round);
        self.need(good);
        let tie = self.tie(side);
        self.extra().summed.push(Summed { tie, place, mu });
        tie
    }

    /// Opens residues of the present slot by bare points from a panel of f + 1 or more, in the round after a reveal.
    pub fn bare(&mut self, w: Wire, panel: Set, after: usize) -> Public {
        let packs = self.packs;
        self.need(self.plan.run && self.plan.nodes[w.0].ring == Ring::Residue);
        self.packs = false;
        let (place, public) = self.opened(Form::linear(w), panel, after, rule::OPEN_ROWS);
        self.packs = packs;
        self.extra().bare.push(place);
        public
    }

    /// The round of the reveal of a check.
    pub fn reveal(&self, check: Check) -> usize {
        match &self.plan.firm {
            Some(firm) if check.0 < firm.tallies.len() => firm.tallies[check.0].commit + 1,
            _ => 0,
        }
    }

    /// One whole blind, held in these slots from the same pieces.
    fn blind(&mut self, ring: Ring, slots: u32) -> Vec<Option<Wire>> {
        let (mut out, first) = (vec![None; self.plan.terms.slots], self.plan.regions.len());
        for s in 0..if slots == 0 { 0 } else { out.len() } {
            if (slots >> s) & 1 == 1 {
                let copy = if self.plan.regions.len() > first { Some(first) } else { None };
                out[s] = Some(self.apart(Use::Blind, ring, 1, s, copy));
            }
        }
        if slots == 0 { Vec::new() } else { out }
    }

    /// The slots in which a line has parts, and its slot if it has products.
    fn line_parts(&self, line: &Line) -> (u32, u32) {
        let own = 1 << line.slot.unwrap_or(0);
        let multiplies = line.dot.is_some() | !line.form.products.is_empty() | line.form.star.is_some();
        let mut parts = own | slots_of(&self.plan.nodes, &line.parts);
        if line.slot.is_none() {
            parts |= number_slots(&self.plan.nodes, &self.plan.numbers);
        }
        (parts, if multiplies { own } else { 0 })
    }

    /// The slots in which lines have parts, and those in which they have products.
    fn parts_in(&self, lines: &[usize]) -> (u32, u32) {
        let (mut parts, mut products) = (0, 0);
        for i in 0..lines.len() {
            let (a, b) = self.line_parts(&self.plan.lines[lines[i]]);
            (parts, products) = (parts | a, products | b);
        }
        (parts, products)
    }

    fn slots(&self) -> usize {
        self.plan.terms.slots
    }

    /// The lines of one check ring, slot by slot, with the greatest counts of groups and of whole products in a slot.
    fn by_slot(&self, among: &[usize], at: usize) -> (Vec<usize>, Vec<usize>, usize, usize) {
        let (mut out, (small, ring, pack)) = ((Vec::new(), Vec::new(), 0, 0), self.ring_at(at));
        for s in 0..self.slots() {
            let (a, b, groups, single) = self.sorted(&self.in_slot(among, s), small, ring, pack);
            out.0.extend_from_slice(&a);
            out.1.extend_from_slice(&b);
            (out.2, out.3) = (larger(out.2, groups), larger(out.3, single));
        }
        out
    }

    /// The lines of check ring number at among these lines, with their blocks.
    fn draft(&self, among: &[usize], after: usize, at: usize) -> Draft {
        let (ring, pack, (small, whole, groups, single)) =
            (self.ring_at(at).1, self.ring_at(at).2, self.by_slot(among, at));
        let (blocks, split) = self.eights(ring, pack, (groups, single), 0);
        let stands = larger(after, larger(self.stands(&small), self.stands(&whole)));
        if self.plan.run & (groups == 0) & !blocks.is_empty() {
            return Draft { ring, small, whole, blocks: runs::least(single, 0), split, single, stands };
        }
        Draft { ring, small, whole, blocks, split, single: 0, stands }
    }

    /// The rings that take part, the round of Open and the round of the commit.
    fn drafts(&self, among: &[usize], after: usize) -> (Vec<Draft>, usize, usize) {
        let (mut rings, mut open, mut commit) = (Vec::new(), 0, 0);
        for i in 0..4 {
            let d = self.draft(among, after, i);
            if !d.blocks.is_empty() {
                open = larger(open, d.stands + d.blocks.len() + 1);
            }
            if d.small.len() + d.whole.len() > 0 || self.plan.linked(d.ring).0 {
                commit = larger(commit, d.stands);
                rings.push(d);
            }
        }
        (rings, open, larger(commit, open) + 1)
    }

    /// The places of the levels, from the round after weighed on.
    fn firm_levels(&mut self, ring: Ring, blocks: &[usize], weighed: usize) -> Vec<Place> {
        let mut out = Vec::new();
        for l in 0..blocks.len() {
            let at = self.step(weighed + 1 + l, Kind::Kept, ring, 2 * blocks[l] - 2, self.plan.parties.wide);
            self.masked(at, Family::All, 0);
            out.push(Place(at));
        }
        out
    }

    /// The places of Open in these slots.
    fn lasts(&mut self, ring: Ring, open: usize, slots: u32) -> Vec<Last> {
        let mut out = Vec::new();
        for slot in 0..self.plan.terms.slots {
            if (slots >> slot) & 1 == 1 {
                let mask = self.apart(Use::Mask, ring, 1, slot, None);
                let at = self.step(open, Kind::Open, ring, 1, self.plan.parties.narrow);
                self.plan.steps[at].public = Some(self.shown(ring, 1, open, false));
                self.plan.steps[at].slot = slot;
                let blind = self.apart(Use::Blind, ring, 1, slot, None);
                out.push(Last { slot, mask, place: Place(at), blind });
            }
        }
        out
    }

    /// The slots of the sides of a vector of ties, if it lies under this check ring.
    fn sides_of(&self, tie: usize, ring: Ring) -> u32 {
        let (here, mut out) = (MODULI[self.plan.modulus(tie)].check == ring, 0);
        for k in 0..self.plan.ties[tie].len() {
            out |= (here as u32) << self.plan.nodes[self.plan.ties[tie][k].0].slot;
        }
        out
    }

    /// The same for the first count vectors.
    fn sides_upto(&self, count: usize, ring: Ring) -> u32 {
        let mut out = 0;
        for t in 0..count {
            out |= self.sides_of(t, ring);
        }
        out
    }

    /// The slots in which the gap of the ties of a check ring has a part.
    fn sides(&self, ring: Ring) -> u32 {
        self.plan.linked(ring).0 as u32 | self.sides_upto(self.plan.ties.len(), ring)
    }

    /// Adds the places and blinds of one ring.
    fn test(&mut self, d: &Draft, after: usize, open: usize, commit: usize) -> Test {
        let (ring, run, split) = (d.ring, self.plan.run, d.split);
        let blocks = if d.single > 0 { runs::least(d.single, open - 1 - d.stands) } else { d.blocks.clone() };
        let (a, b) = (self.parts_in(&d.small), self.parts_in(&d.whole));
        let (mut parts, mut weighed, mut lasts) =
            (a.0 | b.0, if run { commit - 1 } else { after }, Vec::new());
        self.slot = 0;
        if !blocks.is_empty() {
            weighed = if run { open - 1 - blocks.len() } else { after };
            parts |= 1;
        }
        let levels = self.firm_levels(ring, &blocks, weighed);
        if !blocks.is_empty() {
            lasts = self.lasts(ring, open, a.1 | b.1);
        }
        let sides = self.sides(ring);
        let (rows, gap) = (self.blind(ring, parts), self.blind(ring, sides));
        let (small, whole) = (d.small.clone(), d.whole.clone());
        Test { ring, small, whole, weighed, blocks, split, levels, lasts, rows, gap }
    }

    /// Adds a check on these lines, which sends nothing up to round after. In a batch all rings take their weights in
    /// one round, and in a run levels end in one round.
    pub(super) fn tallied(&mut self, among: &[usize], after: usize) -> Check {
        let (before, (rings, open, commit)) = (self.slot, self.drafts(among, after));
        let mut free = !rings.is_empty();
        for r in commit - 1..commit + 2 {
            free &= self.plan.commit_in(r).is_none();
        }
        self.need(free);
        let (regions, wires, mut tests) = (self.plan.regions.len(), self.plan.nodes.len(), Vec::new());
        for i in 0..rings.len() {
            tests.push(self.test(&rings[i], after, open, commit));
        }
        self.slot = before;
        let (regions, wires) = ((regions, self.plan.regions.len()), (wires, self.plan.nodes.len()));
        let (name, rule) = (self.name.0, rule::CHECKS);
        self.extra().tallies.push(Tallied { name, tests, commit, regions, wires, rule });
        Check(self.extra().tallies.len() - 1)
    }

    /// The holders that know all wires of a line.
    fn knowers(&self, line: &Line) -> Set {
        let mut known = self.holders();
        for t in 0..line.form.products.len() {
            let (a, b) = line.form.products[t];
            known &= self.plan.nodes[a.0].known & self.plan.nodes[b.0].known;
        }
        if let Some(w) = line.form.linear {
            known &= self.plan.nodes[w.0].known;
        }
        known
    }

    /// The owner of each own claim among these lines, and whether each has one.
    fn claimers(&self, lines: &[Line]) -> (Vec<(usize, usize)>, bool) {
        let (mut out, mut good) = (Vec::new(), true);
        for i in 0..lines.len() {
            if (lines[i].ring == Ring::Bit) & lines[i].wire.is_none() & lines[i].public.is_none() {
                let known = self.knowers(&lines[i]);
                out.push((i, known.trailing_zeros() as usize));
                good &= known.count_ones() == 1;
            }
        }
        (out, good)
    }

    /// The same for all lines, and then the owner of each row of the link.
    fn owners(&self) -> (Vec<(usize, usize)>, bool) {
        let (mut out, good) = self.claimers(&self.plan.lines);
        if let Some(link) = &self.plan.link {
            let first = self.plan.lines.len() - 2 * link.dealers.len();
            for i in 0..2 * link.dealers.len() {
                out.push((first + i, link.dealers[i / 2].owner));
            }
        }
        (out, good)
    }

    /// Whether all values stand before the reveal, and all streams keep their bounds.
    fn in_reach(&self) -> bool {
        let reveal = self.plan.rounds.len();
        let mut good = reveal < 256;
        for i in 0..self.plan.nodes.len() {
            good &= self.plan.nodes[i].ready < reveal;
        }
        for i in 0..self.plan.publics.len() {
            good &= self.plan.publics[i].ready < reveal;
        }
        let reach = self.plan.reach();
        for c in 0..reach.len() {
            good &= reach[c] <= spot::ENDS[c];
        }
        good
    }

    /// The end of finish, after the link.
    pub(super) fn finish_firm(mut self, weighed: usize) -> Result<Plan, Abort> {
        let (mut all, (owners, mut good)) = (Vec::new(), self.owners());
        for i in 0..self.plan.lines.len() {
            all.push(i);
        }
        for i in 0..self.plan.steps.len() {
            good &= !matches!(self.plan.steps[i].kind, Kind::Loose(_) | Kind::Cut(_));
        }
        self.need(good & self.plan.searchable());
        self.extra().owners = owners;
        let check = self.tallied(&all, weighed);
        self.need(self.plan.tallies_once());
        if self.refused {
            return Err(Abort::Order);
        }
        self.place_regions();
        #[cfg(feature = "whitened")]
        self.fit_numbers();
        self.plan.rounds = vec![Vec::new(); self.reveal(check)];
        for i in 0..self.plan.steps.len() {
            self.plan.rounds[self.plan.steps[i].round - 1].push(i);
        }
        self.need(self.in_reach());
        if self.refused { Err(Abort::Order) } else { Ok(self.plan) }
    }

    /// Whether a firm run has tallies alone, and admits all its places.
    pub(super) fn admits_firm_run(&self) -> bool {
        self.plan.checks.is_empty() & self.admits_upto(self.plan.steps.len())
    }

    fn admits_upto(&self, count: usize) -> bool {
        let mut good = true;
        for i in 0..count {
            good &= self.admits_firm(i);
        }
        good
    }

    /// Rule (R3') for a place of a firm run.
    fn admits_firm(&self, at: usize) -> bool {
        let step = &self.plan.steps[at];
        let ((linear, small), kept) = (linear_or_small(step), kept_before(&self.plan.steps, step.round));
        let kind = ((step.kind == Kind::Kept) | (step.kind == Kind::Open)) & step.also.is_empty() & !small;
        if self.plan.is_bare(at) {
            return kind & !kept & self.plan.after_reveal(step.round);
        }
        let early = step.packed.is_some() & (step.kind == Kind::Open);
        kind & (step.senders == self.plan.parties.preparers) & (!early | (linear & (step.round == 1)))
    }
}

/// Whether two checks differ in their rules alone.
fn same_tally(a: &Tallied, b: &Tallied) -> bool {
    let Tallied { name, tests, commit, regions, wires, rule: _ } = a;
    let good = (*name == b.name) & (*tests == b.tests) & (*commit == b.commit);
    good & (*regions == b.regions) & (*wires == b.wires)
}

/// Whether all these rings take their weights from round done on.
fn weighed_from(tests: &[Test], done: usize) -> bool {
    let mut good = true;
    for k in 0..tests.len() {
        good &= tests[k].weighed >= done;
    }
    good
}

/// Whether the old checks stand at the start of the new ones, and the rest take their weights from round done on.
fn extends_tallies(new: &[Tallied], old: &[Tallied], done: usize) -> bool {
    if new.len() < old.len() {
        return false;
    }
    let mut good = true;
    for i in 0..old.len() {
        good &= same_tally(&new[i], &old[i]);
    }
    for i in old.len()..new.len() {
        good &= weighed_from(&new[i].tests, done);
    }
    good
}

/// Whether the span, the check ring over 2^n and the public bytes stand.
fn extends_sizes(new: &Firm, was: &Firm, done: usize) -> bool {
    let good = (new.span == was.span) & ((new.wide == was.wide) | (was.wide == 0));
    good & ((new.appended == was.appended) | ((was.appended.1 == 0) & (new.appended.0 > done)))
}

impl Plan {
    /// Whether it is a firm batch or run.
    pub fn is_firm(&self) -> bool {
        self.firm.is_some()
    }

    /// Whether a search can cut all: each tie has a sum place or one owner, each sum place has its ties, neither
    /// factors nor whole or known values are given, and only drawn values are read modulo 2.
    fn searchable(&self) -> bool {
        let (mut good, bits) = (self.factors.is_empty() & self.owned(self.sums()), self.firm_bits());
        for i in 0..self.lines.len() {
            good &= self.lines[i].form.star.is_none();
        }
        for i in 0..self.own_wires {
            good &= searchable(&self.nodes, &self.nodes[i], bits);
        }
        good
    }

    /// The vectors of ties on sum places.
    fn sums(&self) -> &[Summed] {
        match &self.firm {
            Some(firm) => &firm.summed,
            None => Default::default(),
        }
    }

    /// Whether each tie has a sum place or one owner, and each sum place has its ties.
    fn owned(&self, sums: &[Summed]) -> bool {
        let (mut good, mut owners, mut left) = (true, vec![0 as Set; self.ties.len()], 0);
        for i in 0..self.numbers.len() {
            if let Factors::Direct(tie, _) = self.numbers[i].factors {
                owners[tie.0] |= 1 << self.numbers[i].owner;
            }
        }
        for i in 0..self.steps.len() {
            left += (self.steps[i].kind == Kind::Sum) as usize;
        }
        for i in 0..sums.len() {
            good &= owners[sums[i].tie.0] & !self.steps[sums[i].place.0].senders == 0;
            for k in 0..i {
                good &= sums[k].place != sums[i].place;
            }
            owners[sums[i].tie.0] = 1;
        }
        for i in 0..owners.len() {
            good &= owners[i].count_ones() == 1;
        }
        good & (left == sums.len())
    }

    /// Whether the round before r holds a reveal.
    fn after_reveal(&self, r: usize) -> bool {
        r > 2 && self.commit_in(r - 2).is_some()
    }

    /// The checks of a firm plan.
    pub(crate) fn tallies(&self) -> &[Tallied] {
        match &self.firm {
            Some(firm) => &firm.tallies,
            None => Default::default(),
        }
    }

    /// The notes of the lock, by rank.
    pub(crate) fn locks(&self) -> &[Place] {
        match &self.firm {
            Some(firm) => &firm.locks,
            None => Default::default(),
        }
    }

    pub(crate) fn is_bare(&self, step: usize) -> bool {
        match &self.firm {
            Some(firm) => firm.bare.contains(&Place(step)),
            None => false,
        }
    }

    pub(crate) fn is_audit(&self) -> bool {
        matches!(&self.firm, Some(firm) if firm.audit)
    }

    /// The check whose commit is sent in round r.
    pub(crate) fn commit_in(&self, r: usize) -> Option<usize> {
        let (all, mut out) = (self.tallies(), None);
        for i in 0..all.len() {
            if all[i].commit == r {
                out = Some(i);
            }
        }
        out
    }

    /// The check whose reveal is sent in round r.
    pub(crate) fn reveal_in(&self, r: usize) -> Option<usize> {
        if r > 0 { self.commit_in(r - 1) } else { None }
    }

    /// The rings of a check.
    pub(crate) fn rings_of(&self, check: usize) -> Vec<Ring> {
        let (tests, mut out) = (&self.tallies()[check].tests, Vec::with_capacity(3));
        for i in 0..tests.len() {
            out.push(tests[i].ring);
        }
        out
    }

    /// The last round of a tally so far.
    pub(crate) fn last_reveal(&self) -> usize {
        let (all, mut out) = (self.tallies(), 0);
        for i in 0..all.len() {
            out = larger(out, all[i].commit + 1);
        }
        out
    }

    /// Whether the same places among the first count are bare.
    fn same_bare(&self, old: &Plan, count: usize) -> bool {
        let mut good = true;
        for i in 0..count {
            good &= self.is_bare(i) == old.is_bare(i);
        }
        good
    }

    /// Whether the checks of an earlier plan stand unchanged, and new ones take their weights after round done or later.
    pub(crate) fn extends_firm(&self, old: &Plan, done: usize) -> bool {
        let kinds = (self.is_firm() == old.is_firm()) & (self.is_audit() == old.is_audit());
        let good = kinds && extends_tallies(self.tallies(), old.tallies(), done);
        let good = good & self.same_bare(old, old.steps.len());
        match (&self.firm, &old.firm) {
            (Some(new), Some(was)) => good & extends_sizes(new, was, done),
            _ => good,
        }
    }

    /// The rings of the bundles among these places: bits, q, p and the widths modulo 2^n. None if no place is packed.
    fn bundle_rings(&self, places: &[usize]) -> Vec<Ring> {
        let (mut any, mut widths) = (false, 0u64);
        for i in 0..places.len() {
            let step = &self.steps[places[i]];
            any |= step.packed.is_some();
            if let (Ring::Z(n), true) = (step.ring, step.packed.is_some()) {
                widths |= 1 << n;
            }
        }
        let mut out = if any { vec![Ring::Bit, Ring::Residue, Ring::Short] } else { Vec::new() };
        while widths != 0 {
            out.push(Ring::Z(widths.trailing_zeros() as usize));
            widths &= widths - 1;
        }
        out
    }

    /// The packed places of a ring on a set of slots, and the most lanes in a slot.
    fn packed_on(
        &self,
        places: &[usize],
        ring: Ring,
        (first, len): (usize, usize),
    ) -> (Vec<(usize, usize, usize)>, usize) {
        let (mut steps, mut lanes, mut most) = (Vec::new(), vec![0; self.terms.slots], 0);
        for i in 0..places.len() {
            let step = &self.steps[places[i]];
            if let (Some(s), true) = (step.packed, step.ring == ring)
                && first <= s
                && s < first + len
            {
                steps.push((places[i], s, lanes[s]));
                lanes[s] += step.count;
                most = larger(most, lanes[s]);
            }
        }
        (steps, most)
    }

    /// The bundle of these packed places, where word is the number of its ask.
    fn bundle_of(
        &self,
        (steps, most): (Vec<(usize, usize, usize)>, usize),
        ring: Ring,
        slots: (usize, usize),
        word: usize,
    ) -> Load {
        let Ask { class, count, .. } = ask(&self.terms, ring, most);
        let points = matches!(ring, Ring::Bit | Ring::Z(_));
        let bytes = ring.bytes(if points { self.terms.small().m * count } else { most });
        let (senders, word) = (self.parties.preparers, if self.run { Some(word) } else { None });
        Load { carry: Carry::Packed(steps), ring, senders, ask: Ask { class, count, slots }, word, bytes }
    }

    /// The bundles among these places, by set of span slots and there by ring.
    fn bundles(&self, places: &[usize], slots: usize, span: usize) -> Vec<Load> {
        let (rings, mut out) = (self.bundle_rings(places), Vec::new());
        for k in 0..if rings.is_empty() { 0 } else { rings.len() * slots.div_ceil(span) } {
            let (first, ring) = (span * (k / rings.len()), rings[k % rings.len()]);
            let len = if slots - first < span { slots - first } else { span };
            let packed = self.packed_on(places, ring, (first, len));
            if packed.1 > 0 {
                out.push(self.bundle_of(packed, ring, (first, len), out.len()));
            }
        }
        out
    }

    /// The vector of a place that is not packed, where words is the number of the next ask.
    fn single(&self, place: usize, words: usize) -> Load {
        let step = &self.steps[place];
        let (ring, senders, bytes) = (step.ring, step.senders, step.size());
        let ask = ask(&self.terms, ring, step.count);
        let list = matches!(step.kind, Kind::Input(_) | Kind::Note(_));
        if list {
            return Load { carry: Carry::List(place), ring, senders, ask, word: None, bytes };
        }
        if self.is_bare(place) {
            return Load { carry: Carry::Bare(place), ring, senders, ask, word: None, bytes };
        }
        if !self.run {
            let ask = Ask { class: ask.class, count: padded(ring, step.count, ask, bytes), slots: ask.slots };
            return Load { carry: Carry::Plain(place), ring, senders, ask, word: None, bytes };
        }
        let bytes = if ring == Ring::Bit { wire::bytes(ask.count, self.terms.small().m) } else { bytes };
        Load { carry: Carry::Plain(place), ring, senders, ask, word: Some(words), bytes }
    }

    /// Appends the vectors of the places that are not packed.
    fn singles(&self, places: &[usize], out: &mut Vec<Load>) {
        let mut words = out.len();
        for i in 0..places.len() {
            if self.steps[places[i]].packed.is_none() {
                let load = self.single(places[i], words);
                words += load.word.is_some() as usize;
                out.push(load);
            }
        }
    }

    /// The vectors of the messages of round r: the bundles by set of slots and there for bits, q, p and each
    /// 2^n by rising n, and then the other places.
    pub(crate) fn loads(&self, r: usize) -> Vec<Load> {
        let span = if let Some(firm) = &self.firm { firm.span } else { 1 };
        let mut out = self.bundles(&self.rounds[r - 1], self.terms.slots, span);
        self.singles(&self.rounds[r - 1], &mut out);
        out
    }

    /// The words of the vectors of round r of a run.
    fn worded(&self, r: usize) -> Vec<Ask> {
        let (loads, mut out) = (if r > 0 && self.run { self.loads(r) } else { Vec::new() }, Vec::new());
        for i in 0..loads.len() {
            if loads[i].word.is_some() {
                out.push(loads[i].ask);
            }
        }
        out
    }

    /// The rings of the commit of round r, or of Join.
    fn committed(&self, r: usize) -> Vec<Ring> {
        match self.commit_in(r) {
            Some(check) => self.rings_of(check),
            None if r == 0 => vec![Ring::K],
            None => Vec::new(),
        }
    }

    /// Whether it has one check, in three rings or fewer.
    fn tallies_once(&self) -> bool {
        self.tallies().len() == 1 && self.tallies()[0].tests.len() <= 3
    }

    /// The words of round r: those of its vectors in a run, and then one whole element for each ring of a commit. The
    /// second value is the number of the first of these. Round 0 is Join.
    pub(crate) fn asks(&self, r: usize) -> (Vec<Ask>, usize) {
        let (mut out, rings) = (self.worded(r), self.committed(r));
        let first = out.len();
        for i in 0..rings.len() {
            out.push(ask(&self.terms, rings[i], 1));
        }
        (out, first)
    }

    /// The offset of the pads of a plain place of a batch in the stream of its class for a pair of its senders.
    pub(crate) fn pad_at(&self, loads: &[Load], at: usize, pair: Set) -> usize {
        let mut out = 0;
        for i in 0..at {
            let shared = matches!(loads[i].carry, Carry::Plain(_)) && loads[i].senders & pair == pair;
            if shared && loads[i].ask.class == loads[at].ask.class {
                out += loads[i].ask.count;
            }
        }
        out
    }

    /// A bound on the values that a batch reads from one stream of pads or covers, for bits, residues modulo q and p, and
    /// units.
    pub fn reach(&self) -> [usize; 4] {
        let (mut out, m) = ([0; 4], self.terms().small().m);
        for r in 1..self.rounds() + 1 {
            let (loads, mut plain) = (self.loads(r), [0; 4]);
            for i in 0..loads.len() {
                let (class, count) = (loads[i].ask.class as usize, loads[i].ask.count);
                match loads[i].carry {
                    Carry::Plain(_) if class < 4 => plain[class] += count * [8, 1, 1, 1][class],
                    Carry::Packed(_) if class < 3 => {
                        out[class] = larger(out[class], count * [m, 1, 1][class])
                    }
                    _ => {}
                }
            }
            out[3] = larger(out[3], self.cover_at(&loads, loads.len()));
            for c in 0..4 {
                out[c] = larger(out[c], plain[c]);
            }
        }
        out
    }

    /// Whether each round of a firm run on whitened streams sends at most a quarter of the bounds of a batch, over all
    /// its bundles and places. This bounds its words.
    #[cfg(feature = "whitened")]
    pub(crate) fn reads_few(&self) -> bool {
        if !self.is_firm() || self.terms.long != crate::keys::Long::Whitened {
            return true;
        }
        let (mut good, m) = (self.reach()[3] <= spot::ENDS[3] >> 2, self.terms.small().m);
        for r in 1..self.rounds.len() + 1 {
            let (loads, mut sum) = (self.loads(r), [0; 4]);
            for i in 0..loads.len() {
                let (class, plain) = (loads[i].ask.class as usize, matches!(loads[i].carry, Carry::Plain(_)));
                let each = if class > 0 {
                    1
                } else if plain {
                    8
                } else {
                    m
                };
                sum[class.min(3)] += loads[i].ask.count * each;
            }
            for c in 0..4 {
                good &= sum[c] <= spot::ENDS[c] >> 2;
            }
        }
        good
    }

    /// The offset of the cover of a bundle modulo 2^n in its stream, in units. Such bundles of a round share one stream.
    pub(crate) fn cover_at(&self, loads: &[Load], at: usize) -> usize {
        let mut out = 0;
        for i in 0..at {
            if let (Carry::Packed(_), Ring::Z(n)) = (&loads[i].carry, loads[i].ring) {
                out += pads::units(n) * self.terms.small().m * loads[i].ask.count;
            }
        }
        out
    }

    /// The bits of the check ring over 2^n of a firm plan, or 0.
    pub(crate) fn firm_bits(&self) -> usize {
        if let Some(firm) = &self.firm { firm.wide } else { 0 }
    }

    /// The same if the checks fold.
    pub(super) fn folded_bits(&self) -> usize {
        if self.parties.folds { self.firm_bits() } else { 0 }
    }

    /// The public bytes after the places of the reply of round r.
    pub(crate) fn appended(&self, r: usize) -> usize {
        match &self.firm {
            Some(firm) if firm.appended.0 == r => firm.appended.1,
            _ => 0,
        }
    }

    /// The first byte of a vector in the message of sender j. With the count of all vectors it is that of the tail.
    pub(crate) fn load_at(&self, loads: &[Load], at: usize, j: usize) -> usize {
        let mut out = 0;
        for i in 0..at {
            out += ((loads[i].senders >> j) & 1) as usize * loads[i].bytes;
        }
        out
    }

    /// Bytes of the commit or the reveal that ends a message of round r, and of the root or list that ends its reply.
    pub(crate) fn tails(&self, r: usize) -> (usize, usize) {
        if let Some(check) = self.reveal_in(r) {
            let entry = Ring::elements(&self.rings_of(check)) + 32;
            let others = self.parties.preparers.count_ones() as usize - 1;
            (entry, if self.is_audit() { 0 } else { others * entry })
        } else if self.commit_in(r).is_some() {
            (64, 64)
        } else {
            (0, 0)
        }
    }

    /// Bytes of the message of party j in round r.
    pub(crate) fn sent_firm(&self, r: usize, j: usize) -> usize {
        let loads = self.loads(r);
        self.load_at(&loads, loads.len(), j) + self.tails(r).0
    }
}
