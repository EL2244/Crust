//! The program of a batch, the names of its wires and places, and what follows from its public values.
use crate::Abort;
use crate::deal::Dealing;
use crate::deal::Late;
use crate::deal::Lines;
use crate::deal::Pool;
use crate::deal::weighed;
use crate::gates::Builder;
use crate::gates::Gates;
use crate::items::Named;
use crate::items::New;
use crate::items::Order;
use crate::lines;
use crate::profile::Code;
use crate::profile::GATE_BITS;
use crate::profile::Kind;
use crate::profile::LOW;
use crate::profile::Profile;
use crate::profile::in_turn;
use crate::profile::panel;
use crate::rule;
use crate::sign::Shown;
use crate::sort;
use mldsa::Q;
use seed_engine::Set;
use seed_engine::keys::Terms;
use seed_engine::program::Factors;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::NONE;
use seed_engine::program::Parties;
use seed_engine::program::Picks;
use seed_engine::program::Place;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;

/// The kinds in the order of a batch.
const IN_BATCH: [Kind; 3] = [Kind::Kept, Kind::Fresh, Kind::Low];

/// The lines of a pool that must give count places of nonces.
pub fn long_lines(count: usize) -> usize {
    ((count + count.isqrt()) * Q as usize).div_ceil(7 << 20)
}

/// The lines of a pool that must give count digits.
pub fn short_lines(count: usize) -> usize {
    if count == 0 { 0 } else { ((count + count.isqrt() + 2) * 1021).div_ceil(960) }
}

/// The digits for iota or for h, in all slots of the test of a sort.
pub struct Digits {
    /// Their bits.
    pub bits: usize,
    /// The lines that give them.
    pub picks: Picks,
    /// Whether a lane has a digit.
    pub have: Public,
    /// The opened digits from bits to 5.
    pub rest: Vec<Public>,
    /// The bits of theta.
    pub theta: Vec<Public>,
    /// The place of each lane in its vector of powers.
    pub at: Vec<usize>,
}

/// The new parts of one kind in one slot, or the low parts of its attempts. Slot j of the test of part a has the lane
/// j count + a.
pub struct Sort {
    /// The kind.
    pub kind: Kind,
    /// The number of the first among the new parts of this kind, or among the attempts.
    pub first: usize,
    /// Their count.
    pub count: usize,
    /// The lines that give the places of nonces.
    pub places: Option<Picks>,
    /// The digits for iota and for h.
    pub digits: Vec<Digits>,
    /// The first lane in the tables of the slot.
    pub from: usize,
    /// lambda.
    pub lambda: Option<Wire>,
}

/// The rounding in one slot.
pub struct Rounding {
    /// Its lines.
    pub lines: Lines,
    /// With leaders, for each run of attempts with one turn its first attempt, its count and its entries.
    pub runs: Vec<(usize, usize, Vec<usize>)>,
    /// Else the forms of D' with their replies, lane by lane.
    pub opened: Vec<(Wire, Public)>,
    /// The digits of w_1, by slot.
    pub tops: Vec<Vec<Wire>>,
}

/// What lies in one slot.
pub struct Slot {
    /// The sorts.
    pub sorts: Vec<Sort>,
    /// The lines of nonces, and for each pool its parts (sort, number there).
    pub nonces: Lines,
    /// See nonces.
    pub pools: Vec<Vec<(usize, usize)>>,
    /// The opened digits of these lines.
    pub top: Vec<Public>,
    /// The rounding.
    pub rounding: Option<Rounding>,
    /// The lines of digits, one pool for each slot.
    pub digits: Lines,
    /// Their opened digits.
    pub digit_top: Vec<Public>,
    /// The lines of masks, and the line of each lane of the tables.
    pub masks: Lines,
    /// See masks.
    pub mask_of: Vec<u32>,
    /// The entries of A and of B.
    pub high: Vec<Wire>,
    /// See high.
    pub low: Vec<Wire>,
}

/// The places of gates with one set of leaders.
pub struct GateRun {
    /// The leaders and one more preparer.
    pub senders: Vec<usize>,
    /// The set of the leaders.
    pub set: Set,
    /// The bits of each leader, and then those of the set.
    pub bits: Vec<Vec<Wire>>,
    /// mu.
    pub mu: Wire,
    /// The sum place.
    pub sum: (Place, Public),
    /// The side of the ties.
    pub side: Wire,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The profile.
    pub profile: Profile,
    /// The order.
    pub order: Order,
    /// The dealing.
    pub dealing: Dealing,
    /// The slots that hold parts or attempts.
    pub slots: Vec<(usize, Slot)>,
    /// The powers from the first on, for each slot and for digits of 4, 5 and 6 bits.
    pub powers: Vec<[Vec<Wire>; 3]>,
    /// The gates.
    pub gates: Vec<GateRun>,
    /// The fixed lists of lanes.
    pub lists: Vec<(Picks, Vec<u32>)>,
    /// The rounds after which the tops of nonces, the nonces of all attempts, the tops of digits and the rest of these
    /// stand.
    pub rounds: [usize; 4],
}

/// The lanes (first, count) of the items in slot s.
fn share(p: &Profile, count: usize, s: usize) -> (usize, usize) {
    let each = count.div_ceil(p.slots);
    let first = if each * s < count { each * s } else { count };
    (first, if first + each < count { each } else { count - first })
}

/// The lane of place n of attempt a among count in the rounding.
pub fn rounded(p: &Profile, count: usize, a: usize, n: usize) -> usize {
    let (first, len) = p.top(n / LOW.div_ceil(p.slots));
    count * first + a * len + n - first
}

impl Sort {
    /// The lanes.
    pub fn lanes(&self) -> usize {
        self.kind.shape().slots * self.count
    }

    /// The slot of the residues of a lane.
    pub fn short_slot(&self, p: &Profile, order: &Order, lane: usize) -> usize {
        p.short_slot(order.index(self.kind, self.first + lane % self.count), lane / self.count)
    }
}

/// Appends the lanes of sort number g whose residues lie in slot r, part by part.
fn needs_of(p: &Profile, order: &Order, sort: &Sort, g: usize, r: usize, out: &mut Vec<(usize, usize)>) {
    let slots = sort.kind.shape().slots;
    for i in 0..sort.count * slots {
        let lane = i % slots * sort.count + i / slots;
        if sort.short_slot(p, order, lane) == r {
            out.push((g, lane));
        }
    }
}

/// The lanes (sort, lane) of a slot whose residues lie in slot r, part by part.
fn needs(p: &Profile, order: &Order, sorts: &[Sort], r: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for g in 0..sorts.len() {
        needs_of(p, order, &sorts[g], g, r, &mut out);
    }
    out
}

/// 1 for a carried part, and else 0.
fn carries(part: Named) -> usize {
    match part {
        Named::New(_) => 0,
        Named::Carried(_) => 1,
    }
}

/// The turn of a part K, where used counts the carried parts before it.
fn turn_of(order: &Order, carried: &[New], part: Named, used: usize) -> usize {
    match part {
        Named::New(i) => order.kept[i].turn,
        Named::Carried(_) => carried[used].turn,
    }
}

/// The turn of each attempt.
fn turns(order: &Order, carried: &[New]) -> Vec<usize> {
    let (mut out, mut used) = (Vec::new(), 0);
    for a in 0..order.attempts.len() {
        let [kept, fresh] = order.attempts[a];
        out.push(turn_of(order, carried, kept, used));
        used += carries(kept) + carries(fresh);
    }
    out
}

/// New part i of a kind.
pub fn new_part(order: &Order, kind: Kind, i: usize) -> New {
    if kind == Kind::Kept { order.kept[i] } else { order.fresh[i] }
}

/// The place of a pair of turn and slot in a list, or the length of the list.
pub fn place_of(keys: &[New], new: New) -> usize {
    let mut at = keys.len();
    for i in 0..keys.len() {
        if keys[i] == new {
            at = i;
        }
    }
    at
}

/// Files the parts of sort number g under their turns and slots.
fn file(order: &Order, sort: &Sort, g: usize, keys: &mut Vec<New>, parts: &mut Vec<Vec<(usize, usize)>>) {
    for a in 0..sort.count {
        let new = new_part(order, sort.kind, sort.first + a);
        let at = place_of(keys, new);
        if at == keys.len() {
            keys.push(new);
            parts.push(Vec::new());
        }
        parts[at].push((g, a));
    }
}

/// The places of some parts.
pub fn places_of(sorts: &[Sort], parts: &[(usize, usize)]) -> usize {
    let mut out = 0;
    for k in 0..parts.len() {
        out += sorts[parts[k].0].kind.shape().places;
    }
    out
}

/// Whether the code has leaders.
fn leads(p: &Profile) -> bool {
    p.code().leaders() > 0
}

/// The pools of nonces in a slot, in the order of their first use.
fn nonce_pools(p: &Profile, order: &Order, sorts: &[Sort]) -> (Vec<Pool>, Vec<Vec<(usize, usize)>>) {
    let (mut keys, mut parts, mut out, leaders) = (Vec::new(), Vec::new(), Vec::new(), leads(p));
    for g in 0..sorts.len() {
        if sorts[g].kind != Kind::Low {
            file(order, &sorts[g], g, &mut keys, &mut parts);
        }
    }
    for i in 0..keys.len() {
        let (lines, new) = (long_lines(places_of(sorts, &parts[i])), keys[i]);
        out.push(Pool { lines, slot: new.slot, turn: if leaders { Some(new.turn) } else { None } });
    }
    (out, parts)
}

/// The stretches (first attempt, count) of attempts with one turn.
fn stretches(low: &Sort, turns: &[usize]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for a in low.first..low.first + low.count {
        if a == low.first || turns[a] != turns[a - 1] {
            out.push((a, 0));
        }
        let last = out.len() - 1;
        out[last].1 += 1;
    }
    out
}

/// The entries of run k, word by word.
pub fn entries_of(lines: &Lines, k: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for w in 0..lines.words.len() {
        out.push(lines.words[w][k].0);
    }
    out
}

/// The runs of lanes, slot by slot and attempt by attempt.
fn by_top(p: &Profile, count: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for i in 0..p.slots * count {
        let (first, len) = p.top(i / count);
        out.push((i % count * LOW + first, len));
    }
    out
}

/// The lines of the rounding under leaders.
fn led_lines(
    c: &mut Builder,
    d: &mut Dealing,
    p: &Profile,
    s: usize,
    low: &Sort,
    turns: &[usize],
) -> Rounding {
    let (all, mut pools, mut runs) = (stretches(low, turns), Vec::new(), Vec::new());
    for k in 0..all.len() {
        pools.push(Pool { lines: all[k].1 * LOW, slot: 0, turn: Some(turns[all[k].0]) });
    }
    let mut lines = d.lines(c, s, true, &pools, Late::All);
    for k in 0..all.len() {
        runs.push((all[k].0, all[k].1, entries_of(&lines, k)));
    }
    if p.slots > 1 {
        lines.reorder(&by_top(p, low.count));
    }
    Rounding { lines, runs, opened: Vec::new(), tops: Vec::new() }
}

/// The lines of the rounding for the attempts of a sort.
fn rounding_lines(
    c: &mut Builder,
    d: &mut Dealing,
    p: &Profile,
    s: usize,
    low: &Sort,
    turns: &[usize],
) -> Rounding {
    if leads(p) {
        return led_lines(c, d, p, s, low, turns);
    }
    let lines = d.lines(c, s, true, &[Pool { lines: low.count * LOW, slot: s, turn: None }], Late::First);
    Rounding { lines, runs: Vec::new(), opened: Vec::new(), tops: Vec::new() }
}

/// The sorts of a slot, and the lanes of their tables.
fn sorts_in(p: &Profile, order: &Order, s: usize) -> (Vec<Sort>, usize) {
    let (mut sorts, mut from) = (Vec::new(), 0);
    let counts = [order.kept.len(), order.fresh.len(), order.attempts.len()];
    for g in 0..3 {
        let (first, count) = share(p, counts[g], s);
        if count > 0 {
            let (kind, places, digits, lambda) = (IN_BATCH[g], None, Vec::new(), None);
            sorts.push(Sort { kind, first, count, places, digits, from, lambda });
            from += kind.shape().slots * count;
        }
    }
    (sorts, from)
}

/// For tests: pools of nonces with a tenth less.
fn shorten(pools: &mut [Pool]) {
    for i in 0..pools.len() {
        pools[i].lines -= pools[i].lines / 10;
    }
}

/// The pools of digits and of masks, one for each slot.
fn short_pools(p: &Profile, order: &Order, sorts: &[Sort], less: bool) -> (Vec<Pool>, Vec<Pool>) {
    let (mut digits, mut masks) = (Vec::new(), Vec::new());
    for r in 0..p.slots {
        let count = needs(p, order, sorts, r).len();
        let lines = short_lines(2 * count) - less as usize * (2 * count / 3);
        digits.push(Pool { lines, slot: r, turn: None });
        masks.push(Pool { lines: count, slot: r, turn: None });
    }
    (digits, masks)
}

/// Line i of pool r of masks serves need i.
pub fn serve(sorts: &[Sort], list: &[(usize, usize)], masks: &Lines, r: usize, mask_of: &mut [u32]) {
    for i in 0..list.len() {
        mask_of[sorts[list[i].0].from + list[i].1] = masks.lane(r, i) as u32;
    }
}

/// The sorts of a slot and the residues of all its lines.
fn sources(
    c: &mut Builder,
    d: &mut Dealing,
    p: &Profile,
    order: &Order,
    s: usize,
    turns: &[usize],
    without: u64,
) -> Slot {
    let ((sorts, lanes), mut rounding) = (sorts_in(p, order, s), None);
    let (mut long, pools) = nonce_pools(p, order, &sorts);
    if without & rule::POOLS[0] != 0 {
        shorten(&mut long);
    }
    let nonces = d.lines(c, s, true, &long, Late::No);
    if !sorts.is_empty() && sorts[sorts.len() - 1].kind == Kind::Low {
        rounding = Some(rounding_lines(c, d, p, s, &sorts[sorts.len() - 1], turns));
    }
    let (digit_pools, mask_pools) = short_pools(p, order, &sorts, without & rule::POOLS[1] != 0);
    let digits = d.lines(c, s, false, &digit_pools, Late::No);
    let (masks, mut mask_of) = (d.lines(c, s, false, &mask_pools, Late::No), vec![0; lanes]);
    for r in 0..p.slots {
        serve(&sorts, &needs(p, order, &sorts, r), &masks, r, &mut mask_of);
    }
    let (top, digit_top, high, low) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    Slot { sorts, nonces, pools, top, rounding, digits, digit_top, masks, mask_of, high, low }
}

/// The bits of one summand of gates.
pub fn gate_bits(c: &mut Builder, family: Family, lanes: usize) -> Vec<Wire> {
    let mut out = Vec::new();
    for _ in 0..GATE_BITS {
        out.push(c.program.source(family, Ring::Bit, lanes));
    }
    out
}

/// The places of gates whose leaders come in turn t.
fn gate_run(c: &mut Builder, f: usize, t: usize, lanes: usize) -> GateRun {
    let (senders, mut set, mut bits) = (in_turn(c.preparers, t, f + 1), 0, Vec::new());
    for i in 0..f {
        bits.push(gate_bits(c, Family::Known(senders[i], set), lanes));
        set |= 1 << senders[i];
    }
    bits.push(gate_bits(c, Family::One(set), lanes));
    let mu = c.program.source(Family::All, Ring::Residue, lanes);
    let sum = c.program.sum(panel(c.preparers, t, f + 1), lanes, 1);
    let side = c.program.given(Ring::Residue, lanes, 1, 0);
    let tie = c.program.tie(side);
    for i in 0..f {
        c.program.numbers(senders[i], &weighed(&bits[i]), Factors::Direct(tie, 1));
    }
    GateRun { senders, set, bits, mu, sum, side }
}

/// The gates, with their leaders in turns.
fn gates(c: &mut Builder, f: usize, count: usize) -> Vec<GateRun> {
    let (m, mut out) = (c.preparers.count_ones() as usize, Vec::new());
    c.turn_to(0);
    if count == 0 {
        return out;
    }
    for t in 0..m {
        out.push(gate_run(c, f, t, count * LOW * (t + 1) / m - count * LOW * t / m));
    }
    out
}

/// The last round after which one of these vectors stands.
pub fn latest(c: &Builder, shown: &[Public]) -> usize {
    let mut out = 0;
    for i in 0..shown.len() {
        let ready = c.program.ready_public(shown[i]);
        if ready > out {
            out = ready;
        }
    }
    out
}

/// The digits for iota or for h on some lanes. It appends their low bits to out.
fn digits_of(
    c: &mut Builder,
    all: &[Wire],
    (bits, lanes, ready): (usize, usize, usize),
    out: &mut Vec<Wire>,
) -> Digits {
    let (picks, mut rest) = (c.program.picks(lanes, ready), Vec::new());
    let have = c.program.given_public(lanes, ready);
    for i in 0..6 {
        let digit = c.program.pick(&[all[i]], picks);
        if i < bits {
            out.push(digit);
        } else {
            rest.push(c.open(digit, ready));
        }
    }
    Digits { bits, picks, have, rest, theta: Vec::new(), at: Vec::new() }
}

/// The digits of a sort, up to their last opened bits. It gives their bits.
fn digits(c: &mut Builder, sort: &mut Sort, all: &[Wire], ready: usize) -> Vec<Wire> {
    let (shape, lanes, mut out) = (sort.kind.shape(), sort.lanes(), Vec::new());
    let inner = digits_of(c, all, (shape.inner, lanes, ready), &mut out);
    let outer = digits_of(c, all, (shape.outer, lanes, ready), &mut out);
    sort.digits = vec![inner, outer];
    out
}

/// Residues that open in some parts, each from a panel of this size in turn.
pub fn pieces(c: &mut Builder, parts: usize, size: usize, count: usize, ready: usize) -> Vec<(Wire, Public)> {
    let mut out = Vec::with_capacity(parts);
    for k in 0..parts {
        let form = c.program.given(Ring::Residue, count * (k + 1) / parts - count * k / parts, ready, 0);
        out.push((form, c.program.open(Form::linear(form), panel(c.preparers, k, size), 0)));
    }
    out
}

/// Gives the forms of such pieces.
pub fn give_pieces(run: &mut Run, pieces: &[(Wire, Public)], form: &[u32]) {
    let mut at = 0;
    for k in 0..pieces.len() {
        let len = run.plan().count(pieces[k].0);
        run.give_residues(pieces[k].0, form[at..at + len].to_vec());
        at += len;
    }
}

/// Their replies.
pub fn opened(run: &Run, pieces: &[(Wire, Public)]) -> Vec<u32> {
    let mut out = Vec::new();
    for k in 0..pieces.len() {
        out.extend_from_slice(run.public_residues(pieces[k].1));
    }
    out
}

/// The runs of lanes that cover the digits of w_1 of count attempts on these lanes.
fn top_runs(p: &Profile, count: usize, lanes: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for s in 0..p.slots {
        let (first, len) = p.top(s);
        out.push((count * first, count * len));
    }
    if lanes > count * LOW {
        out.push((count * LOW, lanes - count * LOW));
    }
    out
}

/// For each lane of the sorting its lane in the rounding.
fn sorted_lanes(p: &Profile, count: usize) -> Vec<u32> {
    let (shape, mut out) = (Kind::Low.shape(), vec![0; count * LOW]);
    for i in 0..count * LOW {
        let (a, n) = (i / LOW, i % LOW);
        out[sort::lane(&shape, count, n, a)] = rounded(p, count, a, n) as u32;
    }
    out
}

/// The lanes of each vector that a list picks.
pub fn pick_each(c: &mut Builder, all: &[Wire], by: Picks) -> Vec<Wire> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        out.push(c.program.pick(&[all[i]], by));
    }
    out
}

/// The rounding of a slot. It gives the flags and the payload in the lanes of the sort.
fn round(c: &mut Builder, d: &Dealing, p: &Profile, r: &mut Rounding, count: usize) -> (Wire, Vec<Wire>) {
    let words = d.words(c, &r.lines);
    c.runs = top_runs(p, count, r.lines.count());
    let made = lines::rounding(c, &p.code(), &words);
    r.tops = core::mem::take(&mut c.tops);
    let by = c.fixed(sorted_lanes(p, count));
    let payload = pick_each(c, &made.payload, by);
    (c.program.pick(&[made.flag], by), payload)
}

/// Opens the bits of theta from the bits of the places and of the digits.
fn thetas(c: &mut Builder, place: &[Wire], v: &[Wire], have: Public, bare: bool) -> Vec<Public> {
    let mut out = Vec::new();
    for i in 0..place.len() {
        let mut bit = place[i];
        if !bare {
            bit = c.and(bit, have);
        }
        let sum = c.xor(bit, v[i]);
        out.push(c.open(sum, 0));
    }
    out
}

/// Sorting and the link to the digits. It gives the eleven bits of the payload, where a nonce has b_4 = 1, and nu'.
pub fn sorted(
    c: &mut Builder,
    sort: &mut Sort,
    near: &(Wire, Vec<Wire>),
    v: &[Wire],
    bare: bool,
) -> (Vec<Wire>, Wire) {
    let made = sort::sort(c, sort.kind, sort.count, near.0, &near.1);
    let (cut, mut payload) = (sort.digits[0].bits, made.payload[..9].to_vec());
    sort.digits[0].theta = thetas(c, &made.place[..cut], &v[..cut], sort.digits[0].have, bare);
    sort.digits[1].theta = thetas(c, &made.place[cut..], &v[cut..], sort.digits[1].have, bare);
    if sort.kind != Kind::Low {
        let zeros = c.zeros(sort.lanes());
        payload.push(c.not(zeros));
    }
    payload.extend_from_slice(&made.payload[9..]);
    c.program.output(made.lambda);
    sort.lambda = Some(made.lambda);
    (payload, made.live)
}

/// Bit i of the payloads of all sorts.
pub fn column(payloads: &[Vec<Wire>], i: usize) -> Vec<Wire> {
    let mut out = Vec::new();
    for g in 0..payloads.len() {
        out.push(payloads[g][i]);
    }
    out
}

/// For each line of masks the lane that it serves.
pub fn served(mask_of: &[u32], lines: usize) -> Vec<u32> {
    let mut out = vec![NONE; lines];
    for i in 0..mask_of.len() {
        out[mask_of[i] as usize] = i as u32;
    }
    out
}

/// Marks wires as outputs.
pub fn outputs(c: &mut Builder, all: &[Wire]) {
    for i in 0..all.len() {
        c.program.output(all[i]);
    }
}

/// The digits of n in the lanes of all sorts.
fn masked(c: &mut Builder, d: &Dealing, p: &Profile, l: &Slot, payloads: &[Vec<Wire>]) -> Vec<Wire> {
    let (there, mut payload) = (c.fixed(served(&l.mask_of, l.masks.count())), Vec::new());
    for i in 0..11 {
        payload.push(c.program.pick(&column(payloads, i), there));
    }
    let words = d.words(c, &l.masks);
    let folded = lines::mask(c, &p.code(), &words, &payload);
    let here = c.fixed(l.mask_of.clone());
    pick_each(c, &folded, here)
}

/// Sorting, the link to the digits, masks and tables.
fn slots(
    c: &mut Builder,
    d: &Dealing,
    p: &Profile,
    l: &mut Slot,
    near: &[(Wire, Vec<Wire>)],
    v: &[Vec<Wire>],
    bare: bool,
) {
    let (mut payloads, mut live) = (Vec::new(), Vec::new());
    for g in 0..l.sorts.len() {
        let (payload, alive) = sorted(c, &mut l.sorts[g], &near[g], &v[g], bare);
        payloads.push(payload);
        live.push((alive, 0, l.sorts[g].lanes()));
    }
    let n = masked(c, d, p, l, &payloads);
    let live = c.concat(&live);
    let (high, low) = sort::tables(c, &n, live);
    outputs(c, &high);
    outputs(c, &low);
    l.high = high;
    l.low = low;
}

/// The form a b.
pub fn product(a: Wire, b: Wire) -> Form {
    Form { products: vec![(a, b)], linear: None, star: None }
}

/// Appends the next powers, up to the power most.
fn raise(c: &mut Builder, out: &mut Vec<Wire>, most: usize) {
    let have = out.len();
    for i in 0..if have < most - have { have } else { most - have } {
        let form = product(out[have - 1], out[i]);
        out.push(c.program.keep(form, c.preparers, 0));
    }
}

/// The powers 1 to 2^bits - 1 of count digits, or none if there is no digit.
fn powers(c: &mut Builder, bits: usize, count: usize, ready: usize) -> Vec<Wire> {
    if count == 0 {
        return Vec::new();
    }
    let mut out = vec![c.program.given(Ring::Short, count, ready, 0)];
    while out.len() + 1 < 1 << bits {
        raise(c, &mut out, (1 << bits) - 1);
    }
    out
}

/// The public number at a lane.
pub fn number<S: Shown>(from: &S, digits: &[Public], lane: usize) -> u32 {
    let mut out = 0;
    for i in 0..digits.len() {
        out |= (((from.bits(digits[i])[lane / 64] >> (lane % 64)) & 1) as u32) << i;
    }
    out
}

/// The lanes of the kept lines of a pool, in order, with NONE up to count.
fn kept<S: Shown>(from: &S, lines: &Lines, top: &[Public], pool: usize, count: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(count);
    for i in 0..lines.pools[pool].1 * lines.each {
        let lane = lines.lane(pool, i);
        if out.len() < count && number(from, top, lane) != 0 {
            out.push(lane as u32);
        }
    }
    out.resize(count, NONE);
    out
}

/// Hands the kept lines of a pool to its parts, in order.
pub fn hand(sorts: &[Sort], parts: &[(usize, usize)], list: &[u32], out: &mut [Vec<u32>]) {
    let mut at = 0;
    for i in 0..parts.len() {
        let part = parts[i];
        let (g, a) = part;
        let n = sorts[g].kind.shape().places;
        out[g][a * n..(a + 1) * n].copy_from_slice(&list[at..at + n]);
        at += n;
    }
}

/// Hands the kept lines of a pool to its needs, two to each.
pub fn hand_digits(list: &[(usize, usize)], lanes: &[u32], out: &mut [[Vec<u32>; 2]]) {
    for i in 0..lanes.len() {
        let need = list[i / 2];
        let (g, lane) = need;
        out[g][i % 2][lane] = lanes[i];
    }
}

/// The places of the nonces of a sort.
pub fn room(sort: &Sort) -> usize {
    if sort.places.is_some() { sort.count * sort.kind.shape().places } else { 0 }
}

impl Slot {
    /// For each sort of nonces the line of each place, part by part.
    pub fn places<S: Shown>(&self, from: &S) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        for g in 0..self.sorts.len() {
            out.push(vec![NONE; room(&self.sorts[g])]);
        }
        for k in 0..self.pools.len() {
            let list = kept(from, &self.nonces, &self.top, k, places_of(&self.sorts, &self.pools[k]));
            hand(&self.sorts, &self.pools[k], &list, &mut out);
        }
        out
    }

    /// For each sort and side the line of the digit of each lane.
    pub fn picked<S: Shown>(&self, p: &Profile, order: &Order, from: &S) -> Vec<[Vec<u32>; 2]> {
        let mut out = Vec::new();
        for g in 0..self.sorts.len() {
            let lanes = self.sorts[g].lanes();
            out.push([vec![NONE; lanes], vec![NONE; lanes]]);
        }
        for r in 0..p.slots {
            let list = needs(p, order, &self.sorts, r);
            let lanes = kept(from, &self.digits, &self.digit_top, r, 2 * list.len());
            hand_digits(&list, &lanes, &mut out);
        }
        out
    }
}

/// A flag with its payload.
pub type Flagged = (Wire, Vec<Wire>);

/// Step 1 of the program: the slots that hold a sort.
fn all_sources(
    c: &mut Builder,
    d: &mut Dealing,
    p: &Profile,
    order: &Order,
    turns: &[usize],
    without: u64,
) -> Vec<(usize, Slot)> {
    let mut all = Vec::new();
    for s in 0..p.slots {
        let slot = sources(c, d, p, order, s, turns, without);
        if !slot.sorts.is_empty() {
            all.push((s, slot));
        }
    }
    all
}

/// The flag and the payload of a sort of nonces, from the digits of all lines.
fn flagged(c: &mut Builder, sort: &mut Sort, digits: &[Wire], ready: usize) -> Flagged {
    let by = c.program.picks(sort.count * sort.kind.shape().places, ready);
    let picked = pick_each(c, digits, by);
    sort.places = Some(by);
    lines::flag(c, &picked)
}

/// The nonces of a slot. It gives the flags of their sorts and the round of their tops.
fn nonces(c: &mut Builder, d: &Dealing, code: &Code, l: &mut Slot) -> (Vec<Flagged>, usize) {
    let (words, mut flags) = (d.words(c, &l.nonces), Vec::new());
    let made = lines::nonce(c, code, &words);
    l.top = made.top.to_vec();
    let ready = latest(c, &l.top);
    for g in 0..l.sorts.len() {
        if l.sorts[g].kind != Kind::Low {
            flags.push(flagged(c, &mut l.sorts[g], &made.digits, ready));
        }
    }
    (flags, ready)
}

/// The digits of a slot. It gives their bits, sort by sort, and the round of their tops.
fn all_digits(c: &mut Builder, d: &Dealing, code: &Code, l: &mut Slot) -> (Vec<Vec<Wire>>, usize) {
    let (words, mut bits) = (d.words(c, &l.digits), Vec::new());
    let made = lines::digit(c, code, &words, &[]);
    l.digit_top = made.top.to_vec();
    let ready = latest(c, &l.digit_top);
    for g in 0..l.sorts.len() {
        bits.push(digits(c, &mut l.sorts[g], &made.digits, ready));
    }
    (bits, ready)
}

/// What step 3 hands to steps 5 and 6, slot by slot, and the rounds of the tops.
pub struct Drawn {
    /// The flags of the sorts.
    pub near: Vec<Vec<Flagged>>,
    /// The bits of their digits.
    pub bits: Vec<Vec<Vec<Wire>>>,
    /// The round of the tops of nonces.
    pub nonces: usize,
    /// That of the tops of digits.
    pub digits: usize,
    /// Whether all slots have these rounds, and the last bits of digits open in the round after.
    pub steady: bool,
}

/// The last round after which the opened bits of the digits of some sorts stand.
fn last_bits(c: &Builder, sorts: &[Sort]) -> usize {
    let mut out = 0;
    for i in 0..2 * sorts.len() {
        let ready = latest(c, &sorts[i / 2].digits[i % 2].rest);
        if ready > out {
            out = ready;
        }
    }
    out
}

/// Step 3 in one slot.
fn draw(c: &mut Builder, d: &Dealing, code: &Code, l: &mut Slot, out: &mut Drawn) {
    let (mut flags, before) = (Vec::new(), out.nonces);
    if l.nonces.groups > 0 {
        (flags, out.nonces) = nonces(c, d, code, l);
    }
    let (bits, ready) = all_digits(c, d, code, l);
    out.steady &= (before == 0 || before == out.nonces) && (out.digits == 0 || out.digits == ready);
    out.steady &= last_bits(c, &l.sorts) <= ready + 1;
    out.digits = ready;
    out.near.push(flags);
    out.bits.push(bits);
}

/// Step 3.
pub fn all_drawn(c: &mut Builder, d: &Dealing, code: &Code, all: &mut [(usize, Slot)]) -> Drawn {
    let mut out = Drawn { near: Vec::new(), bits: Vec::new(), nonces: 0, digits: 0, steady: true };
    for i in 0..all.len() {
        c.turn_to(all[i].0);
        draw(c, d, code, &mut all[i].1, &mut out);
    }
    out
}

/// Whether an attempt names a new part.
fn names_new(order: &Order) -> bool {
    let mut out = false;
    for a in 0..order.attempts.len() {
        let [kept, fresh] = order.attempts[a];
        out |= carries(kept) + carries(fresh) < 2;
    }
    out
}

/// Step 4 in one slot, with a circulant code.
fn difference(c: &mut Builder, p: &Profile, l: &mut Slot, count: usize, ready: usize) {
    let (parts, size) = (if p.slots > 1 { 1 } else { p.m }, c.narrow);
    if let Some(r) = &mut l.rounding {
        r.opened = pieces(c, parts, size, count * LOW, ready);
    }
}

/// Step 4, up to the late entries.
fn differences(c: &mut Builder, p: &Profile, order: &Order, all: &mut [(usize, Slot)], ready: usize) {
    let opens = !leads(p);
    for i in 0..all.len() {
        let count = share(p, order.attempts.len(), all[i].0).1;
        c.turn_to(all[i].0);
        if opens {
            difference(c, p, &mut all[i].1, count, ready);
        }
    }
}

/// Step 5 in one slot.
fn rounds_in(c: &mut Builder, d: &Dealing, p: &Profile, l: &mut Slot, count: usize, near: &mut Vec<Flagged>) {
    if let Some(r) = &mut l.rounding {
        near.push(round(c, d, p, r, count));
    }
}

/// The place of each lane of a sort in its vector of powers, for digits with this many bits.
fn numbered(p: &Profile, order: &Order, sort: &Sort, bits: usize, counts: &mut [[usize; 3]]) -> Vec<usize> {
    let mut out = Vec::new();
    for lane in 0..sort.lanes() {
        let r = sort.short_slot(p, order, lane);
        out.push(counts[r][bits - 4]);
        counts[r][bits - 4] += 1;
    }
    out
}

/// The same for all digits of a slot.
fn number_all(p: &Profile, order: &Order, sorts: &mut [Sort], counts: &mut [[usize; 3]]) {
    for i in 0..2 * sorts.len() {
        let at = numbered(p, order, &sorts[i / 2], sorts[i / 2].digits[i % 2].bits, counts);
        sorts[i / 2].digits[i % 2].at = at;
    }
}

/// Steps 5 and 6 in slot s.
fn slot_steps(
    c: &mut Builder,
    d: &Dealing,
    (p, order): (&Profile, &Order),
    (s, l): (usize, &mut Slot),
    (near, bits): (&mut Vec<Flagged>, &[Vec<Wire>]),
    bare: bool,
) {
    c.turn_to(s);
    rounds_in(c, d, p, l, share(p, order.attempts.len(), s).1, near);
    slots(c, d, p, l, near, bits, bare);
}

/// Steps 5 and 6. It gives the counts of digits by slot and size.
fn all_slots(
    c: &mut Builder,
    d: &Dealing,
    (p, order): (&Profile, &Order),
    all: &mut [(usize, Slot)],
    mut drawn: Drawn,
    bare: bool,
) -> Vec<[usize; 3]> {
    let mut counts = vec![[0; 3]; p.slots];
    for i in 0..all.len() {
        slot_steps(c, d, (p, order), (all[i].0, &mut all[i].1), (&mut drawn.near[i], &drawn.bits[i]), bare);
        number_all(p, order, &mut all[i].1.sorts, &mut counts);
    }
    counts
}

/// Step 7.
pub fn all_powers(c: &mut Builder, counts: &[[usize; 3]], ready: usize) -> Vec<[Vec<Wire>; 3]> {
    let mut out = Vec::new();
    for r in 0..counts.len() {
        c.turn_to(r);
        let four = powers(c, 4, counts[r][0], ready);
        let five = powers(c, 5, counts[r][1], ready);
        let six = powers(c, 6, counts[r][2], ready);
        out.push([four, five, six]);
    }
    out
}

/// Clears the marks of the parts of a sort that lack a place.
pub fn lack_places(sort: &Sort, places: &[u32], good: &mut [bool]) {
    let each = sort.kind.shape().places;
    for n in 0..places.len() {
        good[sort.first + n / each] &= places[n] != NONE;
    }
}

/// The same for those that lack a digit.
pub fn lack_digits(sort: &Sort, picked: &[Vec<u32>; 2], good: &mut [bool]) {
    for lane in 0..sort.lanes() {
        good[sort.first + lane % sort.count] &= picked[0][lane] != NONE && picked[1][lane] != NONE;
    }
}

/// Whether a part is carried or gives an output.
fn stands(part: Named, made: &[bool]) -> bool {
    match part {
        Named::New(i) => made[i],
        Named::Carried(_) => true,
    }
}

impl Layout {
    /// The layout and the plan of an order, which Order::decode has passed. Tests leave out the rules in without.
    pub fn new(
        p: &Profile,
        terms: &Terms,
        preparers: Set,
        order: &Order,
        carried: &[New],
        without: u64,
    ) -> Result<(Layout, Plan), Abort> {
        let without = if cfg!(feature = "lab") { without } else { 0 };
        if !p.valid() || !p.fits(terms) || preparers.count_ones() as usize != p.m {
            return Err(Abort::Order);
        }
        order.fits(p, carried)?;
        let (narrow, code, turns) = (panel(preparers, 0, p.f + 1), p.code(), turns(order, carried));
        let parties = Parties { preparers, outsiders: 0, wide: preparers, narrow, folds: !p.flat };
        #[cfg(feature = "sealed")]
        let guards = if order.online == 0 { preparers } else { order.online };
        #[cfg(feature = "sealed")]
        let parties = p.guarded(parties, guards);
        let (mut c, mut d) = (Builder::new(terms, parties), Dealing::new(code, preparers));
        #[cfg(feature = "sealed")]
        p.guard(&mut c, guards);
        let mut all = all_sources(&mut c, &mut d, p, order, &turns, without);
        d.open(&mut c, false, 1);
        let gates = gates(&mut c, p.f, order.gates);
        let drawn = all_drawn(&mut c, &d, &code, &mut all);
        if !drawn.steady {
            return Err(Abort::Order);
        }
        let after = if names_new(order) { drawn.nonces } else { 0 };
        let rounds = [drawn.nonces, after, drawn.digits, drawn.digits + 1];
        differences(&mut c, p, order, &mut all, after);
        d.open(&mut c, true, after + 1 + !leads(p) as usize);
        let counts = all_slots(&mut c, &d, (p, order), &mut all, drawn, without & rule::LACKING != 0);
        let powers = all_powers(&mut c, &counts, rounds[3]);
        let (lists, order) = (c.lists, order.clone());
        let layout = Layout { profile: *p, order, dealing: d, slots: all, powers, gates, lists, rounds };
        Ok((layout, c.program.finish()?))
    }

    /// Clears the marks of the parts and attempts of a slot that lack a place or a digit.
    fn lacking<S: Shown>(&self, i: usize, from: &S, out: &mut [Vec<bool>; 3]) {
        let l = &self.slots[i].1;
        let (places, picked) = (l.places(from), l.picked(&self.profile, &self.order, from));
        for g in 0..l.sorts.len() {
            let at = side(l.sorts[g].kind);
            lack_places(&l.sorts[g], &places[g], &mut out[at]);
            lack_digits(&l.sorts[g], &picked[g], &mut out[at]);
        }
    }

    /// The same in all slots.
    fn all_lacking<S: Shown>(&self, from: &S, out: &mut [Vec<bool>; 3]) {
        for i in 0..self.slots.len() {
            self.lacking(i, from, out);
        }
    }

    /// Which new parts K, new parts F and attempts give an output.
    pub fn whole<S: Shown>(&self, from: &S) -> [Vec<bool>; 3] {
        let o = &self.order;
        let mut out = [vec![true; o.kept.len()], vec![true; o.fresh.len()], vec![true; o.attempts.len()]];
        self.all_lacking(from, &mut out);
        for a in 0..o.attempts.len() {
            let [kept, fresh] = o.attempts[a];
            let both = stands(kept, &out[0]) & stands(fresh, &out[1]);
            out[2][a] &= both;
        }
        out
    }
}

/// The place of a kind in the order of a batch.
pub fn side(kind: Kind) -> usize {
    match kind {
        Kind::Kept => 0,
        Kind::Fresh => 1,
        Kind::Low => 2,
    }
}
