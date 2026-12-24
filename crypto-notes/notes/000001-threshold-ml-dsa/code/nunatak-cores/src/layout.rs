//! The program of a batch (Algorithms 2 and 3), and the names of its wires and places.
use crate::Abort;
use crate::circuit;
use crate::circuit::Builder;
use crate::circuit::Gates;
use crate::items::Order;
use crate::profile::CORE;
use crate::profile::Form as Kind;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::profile::Roles;
use crate::profile::Runs;
use crate::values;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::keys::Terms;
use seed_engine::program::Cut;
use seed_engine::program::Factors;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Place;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Tie;
use seed_engine::program::Wire;
use seed_engine::program::members;
use seed_engine::roots::SPARES;

/// The new nonces or the new blocks of a batch.
pub struct Fresh {
    /// Places of an item in the slot.
    pub places: usize,
    /// Groups of an item in the slot.
    pub groups: usize,
    /// Digits below the top.
    pub digits: usize,
    /// Digits of the top.
    pub top: usize,
    /// The residues of the summands.
    pub xi: Vec<Wire>,
    /// For each dealer its inputs: 23 bits, then the upper bits of its arc.
    pub inputs: Vec<Vec<Wire>>,
    /// The word of the dealers' set, if there is one line.
    pub set: Vec<Wire>,
    /// By place, what an item keeps: the bits of Item.
    pub kept: Vec<Wire>,
    /// The digits of g.
    pub g: Vec<Public>,
}

/// A signer's piece of a mask.
pub struct Piece {
    /// The bits of v'.
    pub random: Vec<Wire>,
    /// The inputs for v.
    pub inputs: Vec<Wire>,
    /// The odd factor W_1 of its width.
    pub odd: u32,
}

impl Piece {
    fn new(c: &mut Builder, owner: usize, width: usize, lanes: usize) -> Piece {
        let (a, mut random, mut inputs) = (width.trailing_zeros(), Vec::new(), Vec::new());
        let odd = (width >> a) as u32;
        for _ in 0..a {
            random.push(c.program.source(Family::Known(owner, 0), Ring::Bit, lanes));
        }
        for _ in 0..(odd as usize).next_power_of_two().trailing_zeros() {
            inputs.push(c.program.input(owner, Ring::Bit, lanes, 1));
        }
        Piece { random, inputs, odd }
    }

    /// Its wires with their weights.
    pub fn weighed(&self) -> Vec<(Wire, u32)> {
        let (mut out, n) = (Vec::new(), self.inputs.len());
        for i in 0..n {
            out.push((self.inputs[i], if i + 1 < n { 1 << i } else { self.odd - (1 << i) }));
        }
        for i in 0..self.random.len() {
            out.push((self.random[i], self.odd << i));
        }
        out
    }
}

/// The masks of the exact form.
pub struct Masks {
    /// For each signer its pieces of m and m'.
    pub pieces: Vec<(Piece, Piece)>,
    /// The residues under the squares, and the squares.
    pub joint: Option<(Wire, Public)>,
}

/// The ties of the exact form.
pub struct Ties {
    /// The side of the ties of the difference.
    pub side: Wire,
    /// These ties.
    pub tie: Tie,
    /// The factors of the numbers V_j.
    pub factors: Factors,
}

/// The wires and places of the tags of one signer.
pub struct Tags {
    /// The loose place over F and its mask.
    pub residues: (Place, Wire),
    /// The loose place over K and its mask.
    pub bits: (Place, Wire),
}

/// Where an item of an attempt comes from, with its number among the new or the carried items of its kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// A new item.
    New(usize),
    /// A carried item, and its number among all carried items.
    Carried(usize, usize),
}

/// The wires of one slot. Lanes follow the items, and within an item its places in the slot.
pub struct Slot {
    /// The places of a nonce and of a block.
    pub runs: [Runs; 2],
    /// Their counts.
    pub counts: [usize; 2],
    /// The new nonces.
    pub nonces: Option<Fresh>,
    /// The new blocks.
    pub blocks: Option<Fresh>,
    /// The given wires for the bits of the carried nonces and of the carried blocks.
    pub carried: [Vec<Wire>; 2],
    /// The bits of u'_j, four for each signer.
    pub dithers: Vec<Wire>,
    /// The masks of the exact form.
    pub masks: Option<Masks>,
    /// The ties of the exact form.
    pub ties: Option<Ties>,
    /// The low bits of J'.
    pub j: Vec<Public>,
    /// The digits of W.
    pub w: Vec<Wire>,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The roles.
    pub roles: Roles,
    /// For each attempt and part, its item.
    pub from: Vec<Vec<Origin>>,
    /// The slots.
    pub slots: Vec<Slot>,
    /// The place of the difference and its reply.
    pub difference: (Place, Public),
    /// The bits for void attempts (coarse form).
    pub voids: Option<Public>,
    /// The tags, signer by signer.
    pub tags: Vec<Tags>,
}

/// Step 2 of Algorithm 2 for one dealer: its inputs and its word.
fn dealer(c: &mut Builder, owner: usize, xi: Wire, digits: usize, top: usize) -> (Vec<Wire>, Vec<Wire>) {
    let (lanes, mut inputs, mut weighed) = (c.program.count(xi), Vec::new(), Vec::new());
    for _ in 0..22 + top {
        inputs.push(c.program.input(owner, Ring::Bit, lanes, 1));
    }
    let mut word = inputs[23 - digits..23].to_vec();
    word.push(c.xor(inputs[10], inputs[0]));
    word.extend_from_slice(&inputs[23..]);
    let mut before = None;
    for e in 1..top {
        let both = c.xor(inputs[10 + e], inputs[e]);
        let borrow = c.xor(inputs[22 + e], both);
        let (mut left, mut right, mut linear) = (c.not(inputs[9 + e]), inputs[e - 1], borrow);
        if let Some(o) = before {
            (left, right, linear) = (c.xor(left, o), c.xor(right, o), c.xor(linear, o));
        }
        c.program.claim(Form::product(left, right, Some(linear)));
        before = Some(borrow);
    }
    for i in 0..23 {
        weighed.push((inputs[i], values::weight(i)));
    }
    let tie = c.program.tie(xi);
    c.program.numbers(owner, &weighed, Factors::Direct(tie, 1));
    (inputs, word)
}

/// One vector by place, from the vectors of the lines.
fn by_place(c: &mut Builder, lines: &[Wire], count: usize, runs: &Runs) -> Wire {
    let mut parts = Vec::new();
    for x in 0..count {
        for r in 0..lines.len() {
            parts.push((lines[r], x * runs[0].1, runs[r].1));
        }
    }
    c.program.concat(&parts)
}

/// The residues of the summands, and the set of the dealers if there is one line.
fn summands(c: &mut Builder, order: &[usize], dealers: usize, one: bool, lanes: usize) -> (Vec<Wire>, Set) {
    let (mut xi, mut within) = (Vec::new(), 0 as Set);
    for i in 0..dealers {
        xi.push(c.program.source(Family::Known(order[i], within), Ring::Residue, lanes));
        if one {
            within |= 1 << order[i];
        }
    }
    if one {
        xi.push(c.program.source(Family::One(within), Ring::Residue, lanes));
    }
    (xi, within)
}

/// The word of a set.
fn of_set(c: &mut Builder, within: Set, lanes: usize, digits: usize) -> Vec<Wire> {
    let mut out = Vec::new();
    for _ in 0..digits {
        out.push(c.program.of_set(within, lanes, 0));
    }
    out
}

/// The words, with that of the set if it has digits.
fn joined(mut words: Vec<Vec<Wire>>, set: &[Wire]) -> Vec<Vec<Wire>> {
    if !set.is_empty() {
        words.push(set.to_vec());
    }
    words
}

/// The dither of signer j has its digit e on line r at further[r][e][j] and at dithers[3 j + e][r].
fn dithered(
    c: &mut Builder,
    signers: &[usize],
    top: usize,
    lines: usize,
    lanes: usize,
) -> (Vec<Vec<Vec<Wire>>>, Vec<Vec<Wire>>) {
    let (mut further, mut dithers) =
        (vec![vec![Vec::new(); top]; lines], vec![Vec::new(); top * signers.len()]);
    for j in 0..signers.len() {
        for r in 0..lines {
            for e in 0..top {
                let u = c.program.source(Family::Known(signers[j], 0), Ring::Bit, lanes);
                further[r][e].push(u);
                dithers[top * j + e].push(u);
            }
        }
    }
    (further, dithers)
}

/// The digits from one number up to another, by place.
fn placed(
    c: &mut Builder,
    sums: &[Vec<Wire>],
    from: usize,
    to: usize,
    count: usize,
    runs: &Runs,
) -> Vec<Wire> {
    let mut out = Vec::new();
    for d in from..to {
        let mut digit = Vec::new();
        for r in 0..sums.len() {
            digit.push(sums[r][d]);
        }
        out.push(by_place(c, &digit, count, runs));
    }
    out
}

/// Opens the three digits of g.
fn opened(c: &mut Builder, p: &Profile, roles: &Roles, placed: &[Wire]) -> Vec<Public> {
    let mut g = Vec::new();
    for e in 0..3 {
        let panel = if p.slots == 1 { roles.narrow(e) } else { roles.preparers };
        g.push(c.program.open(Form::linear(placed[e]), panel, 0));
    }
    g
}

/// What a nonce keeps.
fn nonce_kept(c: &mut Builder, dithers: &[Vec<Wire>], count: usize, runs: &Runs) -> Vec<Wire> {
    let mut kept = Vec::new();
    for i in 0..dithers.len() {
        kept.push(by_place(c, &dithers[i], count, runs));
    }
    kept
}

/// What a block keeps.
fn block_kept(c: &mut Builder, placed: &[Wire], middle: usize) -> Vec<Wire> {
    let mut kept = placed[middle..].to_vec();
    kept.extend_from_slice(&placed[..middle]);
    for i in 0..middle / 2 {
        kept.push(c.keep(vec![(placed[2 * i], placed[2 * i + 1])], None));
    }
    kept
}

/// Step 5 of Algorithm 2: what an item keeps, and the digits of g.
fn ends(
    c: &mut Builder,
    p: &Profile,
    roles: &Roles,
    placed: &[Wire],
    dithers: &[Vec<Wire>],
    count: usize,
    runs: &Runs,
) -> (Vec<Wire>, Vec<Public>) {
    if dithers.is_empty() {
        return (block_kept(c, placed, p.middle), Vec::new());
    }
    let g = opened(c, p, roles, placed);
    (nonce_kept(c, dithers, count, runs), g)
}

/// Algorithm 2.
pub fn fresh(c: &mut Builder, p: &Profile, roles: &Roles, count: usize, nonce: bool, s: usize) -> Fresh {
    let runs = &p.runs(if nonce { NONCE } else { p.block() }, s);
    let order = &roles.order[p.first_dealer(s)..];
    let (digits, top) = if nonce { (p.nonce_digits, 3) } else { (p.block_digits, 4) };
    let (low, dither) = if nonce { (digits, 3) } else { (digits - p.middle, 0) };
    let (places, groups) = (values::count(runs), runs[0].1);
    let (chain, signers) = (p.chain(), members(roles.signers));
    let (lanes, lines) = (count * groups, chain.lines.len());
    let (dealers, shared) = if lines == 1 { (p.f, digits + top) } else { (chain.summands, 0) };
    let (xi, within) = summands(c, order, dealers, lines == 1, lanes);
    let (mut inputs, mut words) = (Vec::new(), Vec::new());
    for i in 0..dealers {
        let (own, word) = dealer(c, order[i], xi[i], digits, top);
        inputs.push(own);
        words.push(word);
    }
    let set = of_set(c, within, lanes, shared);
    let (further, dithers) = dithered(c, &signers, dither, lines, lanes);
    let sums = circuit::lines(c, &chain, joined(words, &set), &further);
    let placed = placed(c, &sums, low, digits + top, count, runs);
    let (kept, g) = ends(c, p, roles, &placed, &dithers, count, runs);
    for i in 0..kept.len() {
        c.program.output(kept[i]);
    }
    Fresh { places, groups, digits, top, xi, inputs, set, kept, g }
}

/// Kept vector number i of the nonces (side 0) or the blocks (side 1) of all attempts.
fn of_attempts(c: &mut Builder, from: &[Vec<Origin>], l: &Slot, side: usize, i: usize) -> Wire {
    let (new, places, mut parts) =
        (if side == 0 { &l.nonces } else { &l.blocks }, l.counts[side], Vec::new());
    for k in 0..from.len() {
        for part in side..if side == 0 { 1 } else { from[k].len() } {
            match (from[k][part], new) {
                (Origin::New(x), Some(new)) => parts.push((new.kept[i], x * places, places)),
                (Origin::New(_), None) => {}
                (Origin::Carried(x, _), _) => parts.push((l.carried[side][i], x * places, places)),
            }
        }
    }
    c.program.concat(&parts)
}

/// Steps 2 and 3 of Algorithm 3 in one slot, on these lanes of nonces and of cores.
fn masks(c: &mut Builder, p: &Profile, roles: &Roles, lanes: [usize; 2]) -> (Masks, Vec<Wire>) {
    let (signers, mut pieces, mut dithers) = (members(roles.signers), Vec::new(), Vec::new());
    for j in 0..signers.len() {
        let first = Piece::new(c, signers[j], p.masks[0], lanes[0]);
        pieces.push((first, Piece::new(c, signers[j], p.masks[2], lanes[1])));
        for _ in 0..4usize {
            dithers.push(c.program.source(Family::Known(signers[j], 0), Ring::Bit, lanes[1]));
        }
    }
    let (bits, mut joint) = (p.joint_bits(lanes[0], lanes[1]), None);
    if bits > 0 {
        let (a, here);
        if p.slots == 1 {
            a = c.program.source(Family::All, Ring::Residue, bits + SPARES);
            here = a;
        } else {
            (a, here) = c.program.paired(bits + SPARES);
        }
        joint = Some((a, c.program.open(Form::product(here, here, None), c.wide, 0)));
    }
    (Masks { pieces, joint }, dithers)
}

/// The ties of step 4 in one slot.
fn ties(c: &mut Builder, roles: &Roles, from: &[Vec<Origin>], l: &Slot, masks: &Masks, round: usize) -> Ties {
    let (signers, lanes) = (members(roles.signers), c.program.count(l.dithers[0]));
    let side = c.program.given(Ring::Residue, lanes, round, 0);
    let (tie, factors) = (c.program.tie(side), c.program.factors(from.len() * l.counts[0], 0));
    for j in 0..signers.len() {
        let (mut first, mut second) = (Vec::new(), Vec::new());
        for e in 0..3 {
            first.push((of_attempts(c, from, l, 0, 3 * j + e), 1 << e));
        }
        for e in 0..4 {
            second.push((l.dithers[4 * j + e], 1 << e));
        }
        let (m, m2) = (masks.pieces[j].0.weighed(), masks.pieces[j].1.weighed());
        for i in 0..m.len() {
            first.push((m[i].0, 8 * m[i].1));
        }
        for i in 0..m2.len() {
            second.push((m2[i].0, 16 * m2[i].1));
        }
        c.program.numbers(signers[j], &first, factors);
        c.program.numbers(signers[j], &second, Factors::Direct(tie, fq::inverse(16)));
    }
    Ties { side, tie, factors }
}

/// Steps 6 and 7 in one slot.
pub fn top(c: &mut Builder, p: &Profile, from: &[Vec<Origin>], l: &mut Slot, known: usize) {
    let (lanes, mut core) = (c.program.count(l.dithers[0]), Vec::new());
    for _ in 0..p.middle {
        l.j.push(c.program.given_public(lanes, known));
    }
    for i in 0..4 + p.middle + p.middle / 2 {
        core.push(of_attempts(c, from, l, 1, i));
    }
    let carry = circuit::carry(c, &core[4..4 + p.middle], &core[4 + p.middle..], &l.j);
    let mut columns = Vec::new();
    for e in 0..4 {
        let mut column = vec![core[e]];
        for j in 0..p.t() {
            column.push(l.dithers[4 * j + e]);
        }
        columns.push(column);
    }
    columns[0].push(carry);
    l.w = circuit::add(c, columns);
}

impl Slot {
    /// With no wire yet.
    pub fn new(p: &Profile, s: usize) -> Slot {
        let runs = [p.runs(NONCE, s), p.runs(p.block(), s)];
        Slot {
            counts: [values::count(&runs[0]), values::count(&runs[1])],
            runs,
            nonces: None,
            blocks: None,
            carried: [Vec::new(), Vec::new()],
            dithers: Vec::new(),
            masks: None,
            ties: None,
            j: Vec::new(),
            w: Vec::new(),
        }
    }

    /// The new nonces (side 0) or blocks (side 1).
    pub fn new_items(&self, side: usize) -> &Option<Fresh> {
        if side == 0 { &self.nonces } else { &self.blocks }
    }
}

/// For each attempt and part its origin, and the counts of the new and of the carried items of each kind.
fn origins(order: &Order) -> (Vec<Vec<Origin>>, [usize; 2], [usize; 2]) {
    let (mut from, mut new, mut old) = (Vec::new(), [0; 2], [0; 2]);
    for k in 0..order.attempts.len() {
        let mut items = Vec::new();
        for part in 0..order.attempts[k].len() {
            let side = (part > 0) as usize;
            if order.attempts[k][part].is_some() {
                items.push(Origin::Carried(old[side], old[0] + old[1]));
                old[side] += 1;
            } else {
                items.push(Origin::New(new[side]));
                new[side] += 1;
            }
        }
        from.push(items);
    }
    (from, new, old)
}

/// The carried wires of one slot, and steps 2 and 3 or the dithers of cores.
fn given(c: &mut Builder, p: &Profile, roles: &Roles, l: &mut Slot, old: [usize; 2], count: usize) {
    let signers = members(roles.signers);
    for i in 0..if old[0] > 0 && p.form == Kind::Exact { 3 * signers.len() } else { 0 } {
        l.carried[0].push(c.program.given(Ring::Bit, old[0] * l.counts[0], 0, 1 << signers[i / 3]));
    }
    for _ in 0..if old[1] > 0 { 4 + p.middle + p.middle / 2 } else { 0 } {
        l.carried[1].push(c.program.given(Ring::Bit, old[1] * l.counts[1], 0, 0));
    }
    let lanes = [count * l.counts[0], count * p.stages * l.counts[1]];
    if p.form == Kind::Exact {
        let (made, dithers) = masks(c, p, roles, lanes);
        (l.masks, l.dithers) = (Some(made), dithers);
    } else {
        for i in 0..4 * signers.len() {
            l.dithers.push(c.program.source(Family::Known(signers[i / 4], 0), Ring::Bit, lanes[1]));
        }
    }
}

/// The last round that opens a digit of g in a slot, or 0.
fn rounded(c: &Builder, l: &Slot) -> usize {
    let mut out = 0;
    if let Some(new) = &l.nonces {
        for e in 0..3 {
            out = out.max(c.program.ready_public(new.g[e]));
        }
    }
    out
}

/// Whether a slot has joint parts of masks.
fn joint(l: &Slot) -> bool {
    match &l.masks {
        Some(made) => made.joint.is_some(),
        None => false,
    }
}

/// The place of the difference with its reply, and the bits for void attempts.
fn difference(
    c: &mut Builder,
    p: &Profile,
    signers: Set,
    count: usize,
    round: usize,
) -> ((Place, Public), Option<Public>) {
    if p.form == Kind::Exact {
        return (c.program.sum(signers, count * CORE, round), None);
    }
    let offset = (1 << (p.cell_bits - 5)) + p.t() as u32 / 2;
    let cut = Cut { group: CORE, bits: p.cell_bits, kept: p.middle + 4, offset };
    let (place, reply, listed) = c.program.cut(signers, count * CORE, cut, round);
    ((place, reply), Some(listed))
}

/// The ties and steps 6 and 7 in one slot. It gives the round after W stands.
fn above(
    c: &mut Builder,
    p: &Profile,
    roles: &Roles,
    from: &[Vec<Origin>],
    l: &mut Slot,
    round: usize,
    known: usize,
) -> usize {
    let mut last = 0;
    l.ties = match &l.masks {
        Some(made) => Some(ties(c, roles, from, l, made, round)),
        None => None,
    };
    top(c, p, from, l, known);
    for e in 0..4 {
        c.program.output(l.w[e]);
        last = last.max(c.ready(l.w[e]) + 1);
    }
    last
}

impl Layout {
    /// The layout and plan of an order. Order if the sets are not admitted or the profile does not fit the terms.
    pub fn new(p: &Profile, terms: &Terms, preparers: Set, order: &Order) -> Result<(Layout, Plan), Abort> {
        let (count, mut good) = (order.attempts.len(), true);
        if !p.valid() || !p.fits(terms) || count == 0 {
            return Err(Abort::Order);
        }
        let roles = match Roles::new(p, order.signers, preparers) {
            Some(roles) => roles,
            None => return Err(Abort::Order),
        };
        for k in 0..count {
            good &= order.attempts[k].len() == 1 + p.stages;
        }
        if !good {
            return Err(Abort::Order);
        }
        let ((from, new, old), folds, mut slots) = (origins(order), p.slots == 1, Vec::new());
        let narrow = if folds { roles.narrow(p.f) } else { roles.panel(p.f + 1, 0) };
        #[cfg(feature = "sealed")]
        let narrow = if p.sealed { roles.signers } else { narrow };
        let parties = Parties { preparers, outsiders: 0, wide: preparers, narrow, folds };
        let mut c = Builder { program: Program::new(terms, parties), wide: preparers };
        #[cfg(feature = "sealed")]
        if p.sealed {
            c.program.guard(roles.signers, false);
        }
        for s in 0..p.slots {
            slots.push(Slot::new(p, s));
        }
        for s in 0..if new[0] > 0 { p.slots } else { 0 } {
            c.program.turn_to(s);
            slots[s].nonces = Some(fresh(&mut c, p, &roles, new[0], true, s));
        }
        for s in 0..if new[1] > 0 { p.slots } else { 0 } {
            c.program.turn_to(s);
            slots[s].blocks = Some(fresh(&mut c, p, &roles, new[1], false, s));
        }
        let (mut opened, mut round) = (0, 1);
        for s in 0..p.slots {
            c.program.turn_to(s);
            given(&mut c, p, &roles, &mut slots[s], old, count);
            opened = opened.max(rounded(&c, &slots[s]));
            round = 1 + joint(&slots[s]) as usize;
        }
        let first = if p.form == Kind::Exact { round } else { opened + 1 };
        let (difference, voids) = difference(&mut c, p, roles.signers, count, first);
        let known = opened.max(c.program.ready_public(difference.1));
        let mut last = known + 1;
        for s in 0..p.slots {
            c.program.turn_to(s);
            last = last.max(above(&mut c, p, &roles, &from, &mut slots[s], round, known));
        }
        c.program.turn_to(0);
        let (signers, mut tags) = (members(roles.signers), Vec::new());
        for v in 0..signers.len() {
            let panel = roles.panel(2 * p.f + 1, v);
            let residues = c.program.loose(Ring::F, count, signers[v], panel, last);
            tags.push(Tags { residues, bits: c.program.loose(Ring::K, count, signers[v], panel, last) });
        }
        Ok((Layout { roles, from, slots, difference, voids, tags }, c.program.finish()?))
    }
}
