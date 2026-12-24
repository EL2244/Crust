//! A batch: the values that a preparer computes between the rounds of the program that an order fixes.
use crate::Abort;
use crate::deal::Dealing;
use crate::deal::Lines;
use crate::deal::Secret;
use crate::deal::add_plane;
use crate::items::Gate;
use crate::items::Low;
use crate::items::Made;
use crate::items::Named;
use crate::items::Near;
use crate::items::New;
use crate::items::Order;
use crate::items::Origin;
use crate::items::Part;
use crate::items::Seen;
use crate::key::Group;
use crate::layout::Layout;
use crate::layout::Rounding;
use crate::layout::Slot;
use crate::layout::Sort;
use crate::layout::give_pieces;
use crate::layout::new_part;
use crate::layout::number;
use crate::layout::opened;
use crate::layout::rounded;
use crate::layout::side;
use crate::lines;
use crate::pool;
use crate::profile::Code;
use crate::profile::GAMMA1;
use crate::profile::GATE_BITS;
use crate::profile::Kind;
use crate::profile::LOW;
use crate::profile::Profile;
use crate::profile::panel;
use crate::sort;
use mldsa::Matrix;
use mldsa::Q;
use mldsa::ring;
use seed_engine::fp;
use seed_engine::fq;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::NONE;
use seed_engine::program::Public;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::wire::copy_bits;
use zeroize::Zeroize;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;

/// The residues of a part of a nonce, as in Part.
#[derive(Default)]
pub struct Held {
    /// y.
    pub y: Secret<u32>,
    /// The summands.
    pub summands: Secret<Vec<u32>>,
    /// The own values.
    pub own: Secret<u32>,
}

/// A preparer's state in a batch. It holds copies of what it reads from carried parts.
pub struct Batch {
    run: Run,
    layout: Layout,
    me: usize,
    /// The new parts K, the new parts F and the carried parts.
    held: [Vec<Held>; 3],
    /// For each attempt the places of its two parts in held.
    named: Vec<[(usize, usize); 2]>,
    /// The points of all gates.
    gates: Secret<u32>,
}

/// Appends -16 A v for the vector with these two parts.
pub fn times(a: &Matrix, kept: &[u32], fresh: &[u32], to: &mut Vec<u32>) {
    let (mut v, mut out) = ([[0; 256]; 5], [[0; 256]; 6]);
    v[0].copy_from_slice(&kept[..256]);
    v[1].copy_from_slice(&kept[256..512]);
    v[2].copy_from_slice(&kept[512..]);
    v[3].copy_from_slice(&fresh[..256]);
    v[4].copy_from_slice(&fresh[256..]);
    a.times(&v, &mut out);
    for l in 0..LOW {
        to.push(ring::mul(out[l / 256][l % 256], Q - 16));
    }
    v.zeroize();
    out.zeroize();
}

/// Multiplies a polynomial of degree m by X - m.
fn grow(all: &mut [u32], m: usize) {
    for i in 0..m + 1 {
        let top = m + 1 - i;
        all[top] = fp::sub(all[top - 1], fp::mul(all[top], m as u32));
    }
    all[0] = fp::sub(0, fp::mul(all[0], m as u32));
}

/// The quotient of all by X - k, divided by its value at k.
fn basis(all: &[u32], size: usize, k: usize) -> Vec<u32> {
    let (mut row, mut carry, mut value) = (vec![0; size], 0, 0);
    for i in 0..size {
        carry = fp::add(all[size - i], fp::mul(carry, k as u32));
        row[size - 1 - i] = carry;
        value = fp::add(carry, fp::mul(value, k as u32));
    }
    let scale = fp::inverse(value);
    for i in 0..size {
        row[i] = fp::mul(row[i], scale);
    }
    row
}

/// Row k holds the coefficients of the polynomial with the value 1 at k and zeros at the other numbers under size.
pub fn lagrange(size: usize) -> Vec<Vec<u32>> {
    let (mut all, mut out) = (vec![0; size + 1], Vec::with_capacity(size));
    all[0] = 1;
    for m in 0..size {
        grow(&mut all, m);
    }
    for k in 0..size {
        out.push(basis(&all, size, k));
    }
    out
}

/// Copies count lanes of one plane, from lane first on and step apart, to lane to and on.
fn stride(out: &mut [u64], to: usize, from: &[u64], (first, step, count): (usize, usize, usize)) {
    for i in 0..count {
        let lane = first + i * step;
        out[(to + i) / 64] |= ((from[lane / 64] >> (lane % 64)) & 1) << ((to + i) % 64);
    }
}

/// The same for vectors with m planes.
pub fn strided(out: &mut [u64], to: usize, from: &[u64], m: usize, lanes: (usize, usize, usize)) {
    let (a, b) = (out.len() / m, from.len() / m);
    for c in 0..m {
        stride(&mut out[c * a..(c + 1) * a], to, &from[c * b..(c + 1) * b], lanes);
    }
}

/// What the lines of nonces hold: the points of their sums, and with leaders the points of each word and the values
/// that this party knows.
pub struct Lined {
    mixed: Secret<u32>,
    words: Vec<Secret<u32>>,
    own: Secret<u32>,
}

/// A party knows one word of a line at most, and the others read as zeros.
fn merge(own: &mut [u32], known: &[u32]) {
    for lane in 0..own.len() {
        own[lane] = ring::add(own[lane], known[lane]);
    }
}

/// Reads them.
pub fn lined(d: &Dealing, run: &Run, lines: &Lines, leaders: usize) -> Lined {
    let (mixed, mut words) = (d.mixed(run, lines), Vec::new());
    let (count, lanes) = if leaders > 0 { (leaders + 1, mixed.len()) } else { (0, 0) };
    let mut own = Secret::new(vec![0; lanes]);
    for w in 0..count {
        merge(&mut own, &d.word(run, lines, w, true));
        words.push(d.word(run, lines, w, false));
    }
    Lined { mixed, words, own }
}

/// For each place the public number that y adds to its line, or 0 if it has none.
pub fn shifts(run: &Run, top: &[Public], lines: &[u32], constant: u32) -> Vec<u32> {
    let mut out = vec![0; lines.len()];
    for n in 0..lines.len() {
        if lines[n] != NONE {
            let shift = (constant + Q - (number(run, top, lines[n] as usize) << 20)) % Q;
            out[n] = shift;
        }
    }
    out
}

/// The value of the line of each place, or 0.
fn gather(from: &[u32], lines: &[u32]) -> Vec<u32> {
    let mut out = vec![0; lines.len()];
    for n in 0..lines.len() {
        if lines[n] != NONE {
            out[n] = from[lines[n] as usize];
        }
    }
    out
}

/// The same, plus times the shift.
fn gather_shifted(from: &[u32], lines: &[u32], shifts: &[u32], times: u32) -> Vec<u32> {
    let mut out = vec![0; lines.len()];
    for n in 0..lines.len() {
        if lines[n] != NONE {
            out[n] = ring::add(from[lines[n] as usize], shifts[n] * times);
        }
    }
    out
}

/// The residues of a part from its lines. outside is 1 if this party is no leader of the part.
pub fn residues(from: &Lined, lines: &[u32], shifts: &[u32], leaders: usize, outside: u32) -> Held {
    let y = Secret::new(gather_shifted(&from.mixed, lines, shifts, 1));
    let (mut summands, mut own) = (Secret::new(Vec::with_capacity(leaders)), Secret::new(Vec::new()));
    for w in 0..leaders {
        summands.push(gather(&from.words[w], lines));
    }
    if leaders > 0 {
        own = Secret::new(gather_shifted(&from.own, lines, shifts, outside));
    }
    Held { y, summands, own }
}

/// The lines of the places of a sort, in the lanes of the sorting.
pub fn in_lanes(sort: &Sort, places: &[u32]) -> Vec<u32> {
    let (shape, mut out) = (sort.kind.shape(), vec![NONE; places.len()]);
    for i in 0..places.len() {
        out[sort::lane(&shape, sort.count, i % shape.places, i / shape.places)] = places[i];
    }
    out
}

/// Puts x - xi on the lanes of attempt k among count.
fn subtract(p: &Profile, count: usize, k: usize, x: &[u32], form: &mut [u32]) {
    for n in 0..LOW {
        let lane = rounded(p, count, k, n);
        form[lane] = ring::sub(ring::add(x[n], Q / 2), form[lane]);
    }
}

/// The numbers of the set of leaders in the rounding.
pub fn last_words(code: &Code, own: &mut [u32]) {
    let rest = ring::sub(Q / 2, lines::rounding_constant(code));
    for l in 0..own.len() {
        own[l] = lines::last_word(code, ring::add(own[l], rest));
    }
}

/// D' less the constant of the rounding.
pub fn less(shift: &mut [u32], constant: u32) {
    for l in 0..shift.len() {
        shift[l] = ring::sub(shift[l], constant);
    }
}

/// The lanes that got a line.
pub fn have(list: &[u32]) -> Vec<u64> {
    let mut out = vec![0; list.len().div_ceil(64)];
    for lane in 0..list.len() {
        out[lane / 64] |= ((list[lane] != NONE) as u64) << (lane % 64);
    }
    out
}

/// Adds weight times the points, with no reduction.
fn add_times(row: &mut [u32], points: &[u32], weight: u32) {
    for l in 0..row.len() {
        row[l] = row[l].wrapping_add(points[l].wrapping_mul(weight));
    }
}

/// The points of a polynomial in V, from its coefficients and the powers of V.
fn evaluate(run: &Run, powers: &[Wire], weights: &[u32], row: &mut [u32]) {
    for l in 0..row.len() {
        row[l] = weights[0];
    }
    for i in 0..powers.len() {
        add_times(row, run.residues(powers[i]), weights[i + 1]);
    }
    for l in 0..row.len() {
        row[l] = fp::reduce(row[l]);
    }
}

/// The lanes of a list of powers.
fn lanes_of(run: &Run, powers: &[Wire]) -> usize {
    if powers.is_empty() { 0 } else { run.plan().count(powers[0]) }
}

/// Appends the entries k xor theta, for k under size, of one lane among count.
fn entries(table: &[u32], theta: usize, (lane, count): (usize, usize), size: usize, out: &mut Vec<u32>) {
    for k in 0..size {
        out.push(table[(k ^ theta) * count + lane]);
    }
}

/// The lanes of a part in each entry of a table.
fn table(run: &Run, all: &[Wire], m: usize, lanes: (usize, usize, usize)) -> Vec<u64> {
    let mut out = vec![0; m * (lanes.2 * all.len()).div_ceil(64)];
    for h in 0..all.len() {
        strided(&mut out, h * lanes.2, run.bits(all[h]), m, lanes);
    }
    out
}

/// The points of w_1 on len places of attempt a in slot s, digit by digit.
fn top_in(run: &Run, r: &Rounding, m: usize, s: usize, a: usize, len: usize) -> Vec<u64> {
    let words = (4 * len).div_ceil(64);
    let mut planes = vec![0; m * words];
    for i in 0..4 * m {
        let (from, c) = (run.bits(r.tops[i / m][s]), i % m);
        let each = from.len() / m;
        let plane = &from[c * each..(c + 1) * each];
        copy_bits(&mut planes[c * words..(c + 1) * words], i / m * len, plane, a * len, len);
    }
    planes
}

/// The terms of a sender at the sum place of gates.
pub fn terms(mu: &[u32], own: &[u32], weight: u32, leads: u32) -> Vec<u32> {
    let mut out = Vec::with_capacity(mu.len());
    for l in 0..mu.len() {
        out.push(ring::add(ring::mul(mu[l], weight), own[l] & leads));
    }
    out
}

/// a + b.
pub fn sum(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = a.to_vec();
    for l in 0..out.len() {
        out[l] = ring::add(out[l], b[l]);
    }
    out
}

/// Adds phi times the values to the points.
pub fn add_scaled(points: &mut [u32], values: &[u32], phi: u32) {
    for l in 0..points.len() {
        points[l] = ring::add(points[l], ring::mul(values[l], phi));
    }
}

/// Copies of the carried parts, in the order of the request.
struct Carried {
    known: Vec<(Origin, New)>,
    kinds: Vec<Kind>,
    held: Vec<Held>,
}

impl Carried {
    fn new(count: usize) -> Carried {
        Carried { known: Vec::with_capacity(count), kinds: Vec::new(), held: Vec::with_capacity(count) }
    }

    fn push(&mut self, part: &Part) {
        let (y, own) = (Secret::new(part.y.clone()), Secret::new(part.own.clone()));
        self.known.push((part.origin, part.new));
        self.kinds.push(part.kind);
        self.held.push(Held { y, summands: Secret::new(part.summands.clone()), own });
    }

    /// Used unless each part that the order names is there with its kind and form, and Order if more are there.
    fn serve(&self, order: &Order, leaders: usize) -> Result<(), Abort> {
        let named = order.carried();
        let mut good = named.len() <= self.held.len();
        for i in 0..named.len() {
            good &= i < self.held.len()
                && self.kinds[i] == named[i].1
                && fits(&self.held[i], named[i].1, leaders);
        }
        if !good {
            Err(Abort::Used)
        } else if named.len() != self.held.len() {
            Err(Abort::Order)
        } else {
            Ok(())
        }
    }

    fn news(&self) -> Vec<New> {
        let mut out = Vec::with_capacity(self.known.len());
        for i in 0..self.known.len() {
            out.push(self.known[i].1);
        }
        out
    }
}

/// Whether a carried part has the form that the profile gives it.
fn fits(part: &Held, kind: Kind, leaders: usize) -> bool {
    let places = kind.shape().places;
    let mut good = part.y.len() == places && part.summands.len() == leaders;
    for d in 0..part.summands.len() {
        good &= part.summands[d].len() == places;
    }
    let own = if leaders > 0 { places } else { 0 };
    good && part.own.len() == own
}

/// For each attempt the places of its two parts among the new parts K, the new parts F and the carried parts.
fn named(order: &Order) -> Vec<[(usize, usize); 2]> {
    let (mut out, mut used) = (Vec::with_capacity(order.attempts.len()), 0);
    for a in 0..order.attempts.len() {
        let mut both = [(0, 0); 2];
        for part in 0..2 {
            let here = order.attempts[a][part];
            if let Named::New(i) = here {
                both[part] = (part, i);
            } else {
                both[part] = (2, used);
                used += 1;
            }
        }
        out.push(both);
    }
    out
}

/// Room for count new parts.
pub fn empty(count: usize) -> Vec<Held> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(Held::default());
    }
    out
}

impl Batch {
    /// Builds the program, names the batch and gives the message of Join. places holds the places in parts of the
    /// carried parts in the order of the request, which the caller has tested against its memory.
    pub(crate) fn start(
        group: &Group,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        parts: &[pool::Held<Part>],
        places: &[usize],
    ) -> Result<(Batch, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let mut carried = Carried::new(places.len());
            for i in 0..places.len() {
                carried.push(&parts[places[i]].item);
            }
            Batch::begin(group, keys, salt, request, order, carried, 0)
        })
    }

    /// The same on the carried parts themselves, with some rules of the engine left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        group: &Group,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        parts: &[&Part],
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let mut carried = Carried::new(parts.len());
        parts.iter().for_each(|part| carried.push(part));
        Batch::begin(group, keys, salt, request, order, carried, rules)
    }

    fn begin(
        group: &Group,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        carried: Carried,
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let p = &group.profile;
        if !p.valid() || request.kid != group.kid || request.outsiders != 0 {
            return Err(Abort::Order);
        }
        carried.serve(order, p.code().leaders())?;
        let (layout, plan) = Layout::new(p, &keys.terms, request.preparers, order, &carried.news(), rules)?;
        #[cfg(feature = "lab")]
        let (run, out) = Run::start_without(keys, salt, request, &order.held(&carried.known), plan, rules)?;
        #[cfg(not(feature = "lab"))]
        let (run, out) = Run::start(keys, salt, request, &order.held(&carried.known), plan)?;
        let (held, named) = ([empty(order.kept.len()), empty(order.fresh.len()), carried.held], named(order));
        Ok((Batch { run, layout, me: keys.me, held, named, gates: Secret::new(Vec::new()) }, out))
    }

    /// Takes a reply, and gives the next message.
    pub fn step(&mut self, group: &Group, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.run.take(keys, reply)?;
            self.work(group);
            self.run.send(keys)
        })
    }

    /// The same, with a call after this party has computed its values.
    #[cfg(feature = "lab")]
    pub fn step_with(
        &mut self,
        group: &Group,
        keys: &Keys,
        reply: &[u8],
        hook: &mut dyn FnMut(&Layout, &mut Run),
    ) -> Result<Vec<u8>, Abort> {
        self.run.take(keys, reply)?;
        self.work(group);
        hook(&self.layout, &mut self.run);
        self.run.send(keys)
    }

    /// The layout and the run.
    #[cfg(feature = "lab")]
    pub fn parts(&self) -> (&Layout, &Run) {
        (&self.layout, &self.run)
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    /// What the next round needs.
    fn work(&mut self, group: &Group) {
        let (done, rounds) = (self.run.done(), self.layout.rounds);
        let opens = (self.layout.profile.code().leaders() == 0) as usize;
        if done == 0 {
            self.first();
        }
        if done == 1 {
            self.gate_sides();
        }
        if done == rounds[0] && done > 0 {
            self.nonces();
        }
        if done == rounds[1] && opens == 1 {
            self.differences(&group.a);
        }
        if done == rounds[1] + opens {
            self.late(&group.a);
        }
        if done == rounds[2] {
            self.picks();
        }
        if done == rounds[3] {
            self.digits();
        }
    }

    /// After Join: the fixed lists, the early numbers and the terms of gates.
    fn first(&mut self) {
        while let Some((picks, lanes)) = self.layout.lists.pop() {
            self.run.give_picks(picks, lanes);
        }
        self.layout.dealing.enter(&mut self.run, self.me, false, &[]);
        self.gate_terms();
    }

    /// The numbers of a leader or of a set in a run of gates.
    fn gate_numbers(&self, t: usize, i: usize) -> Secret<u32> {
        let g = &self.layout.gates[t];
        let mut out = Secret::new(vec![0; self.run.plan().count(g.mu)]);
        for b in 0..GATE_BITS {
            add_plane(&mut out, self.run.known_bits(g.bits[i][b]), 1 << b);
        }
        out
    }

    /// The terms of the sender with this rank in run t.
    fn gate_term(&mut self, t: usize, rank: usize) {
        let (f, preparers) = (self.layout.profile.f, self.run.plan().parties().preparers);
        let (weight, own) =
            (ring::sub(0, fq::lagrange(panel(preparers, t, f + 1), self.me)), self.gate_numbers(t, rank));
        let leads = ((rank < f) as u32).wrapping_neg();
        let out = terms(self.run.residues(self.layout.gates[t].mu), &own, weight, leads);
        self.run.hand_residues(self.layout.gates[t].sum.0, out);
    }

    fn gate_terms(&mut self) {
        let each = self.layout.profile.f + 1;
        for i in 0..self.layout.gates.len() * each {
            if self.layout.gates[i / each].senders[i % each] == self.me {
                self.gate_term(i / each, i % each);
            }
        }
    }

    /// The side of the ties of run t, and the points of its gates.
    fn gate_side(&mut self, t: usize) {
        let (set, mu, reply) =
            (self.layout.gates[t].set, self.layout.gates[t].mu, self.layout.gates[t].sum.1);
        let (side, from) = (sum(self.run.residues(mu), self.run.public_residues(reply)), self.gates.len());
        self.gates.extend_from_slice(&side);
        if (set >> self.me) & 1 == 0 {
            let values = self.gate_numbers(t, self.layout.profile.f);
            add_scaled(&mut self.gates[from..], &values, fq::phi_at(set, self.me, 0));
        }
        self.run.give_residues(self.layout.gates[t].side, side);
    }

    fn gate_sides(&mut self) {
        self.gates = Secret::new(Vec::with_capacity(self.layout.order.gates * LOW));
        for t in 0..self.layout.gates.len() {
            self.gate_side(t);
        }
    }

    /// The residues of part a of sort g in slot number i, from the lines of its places.
    fn part(&self, (i, g, a): (usize, usize, usize), from: &Lined, lines: &[u32]) -> Held {
        let (code, l) = (self.layout.profile.code(), &self.layout.slots[i].1);
        let (leaders, constant) = (code.leaders(), lines::nonce_constant(&code) + Q - GAMMA1 + 1);
        let turn = new_part(&self.layout.order, l.sorts[g].kind, l.sorts[g].first + a).turn;
        let outside = 1 - ((panel(self.run.plan().parties().preparers, turn, leaders) >> self.me) & 1);
        residues(from, lines, &shifts(&self.run, &l.top, lines, constant), leaders, outside)
    }

    /// Sort g of slot number i.
    fn sort(&self, i: usize, g: usize) -> &Sort {
        &self.layout.slots[i].1.sorts[g]
    }

    /// The sorts of slot number i.
    fn sorts(&self, i: usize) -> usize {
        self.layout.slots[i].1.sorts.len()
    }

    /// The slots of the engine.
    fn slots(&self) -> usize {
        self.layout.profile.slots
    }

    /// Keeps new part a of a sort.
    fn fill(&mut self, (i, g, a): (usize, usize, usize), from: &Lined, places: &[u32]) {
        let sort = self.sort(i, g);
        let (at, x, each) = (side(sort.kind), sort.first + a, sort.kind.shape().places);
        let held = self.part((i, g, a), from, &places[a * each..(a + 1) * each]);
        self.held[at][x] = held;
    }

    /// The new parts of a sort, if it is one of nonces.
    fn parts_of(&mut self, i: usize, g: usize, from: &Lined, places: &[u32]) {
        if let Some(by) = self.sort(i, g).places {
            for a in 0..self.sort(i, g).count {
                self.fill((i, g, a), from, places);
            }
            let list = in_lanes(self.sort(i, g), places);
            self.run.give_picks(by, list);
        }
    }

    /// The lines of the places of slot number i, and what these lines hold.
    fn lines_in(&self, i: usize) -> (Vec<Vec<u32>>, Lined) {
        let (l, leaders) = (&self.layout.slots[i].1, self.layout.profile.code().leaders());
        (l.places(&self.run), lined(&self.layout.dealing, &self.run, &l.nonces, leaders))
    }

    /// The nonces of slot number i.
    fn nonces_in(&mut self, i: usize) {
        let (places, from) = self.lines_in(i);
        for g in 0..places.len() {
            self.parts_of(i, g, &from, &places[g]);
        }
    }

    /// After the tops of the nonces: the lines that give places, and the residues of the new parts.
    fn nonces(&mut self) {
        for i in 0..self.layout.slots.len() {
            if self.layout.slots[i].1.nonces.groups > 0 {
                self.nonces_in(i);
            }
        }
    }

    /// Part K (0) or F (1) of an attempt.
    fn of(&self, a: usize, part: usize) -> &Held {
        let place = self.named[a][part];
        let (list, at) = place;
        &self.held[list][at]
    }

    /// Puts x - xi on the lanes of attempt k among the count from first on.
    fn minus(&self, a: &Matrix, (first, count, k): (usize, usize, usize), form: &mut [u32]) {
        let mut x = Secret::new(Vec::with_capacity(LOW));
        times(a, &self.of(first + k, 0).y, &self.of(first + k, 1).y, &mut x);
        subtract(&self.layout.profile, count, k, &x, form);
    }

    /// The forms x - xi of D' in one slot, from the points of xi.
    fn forms(&self, a: &Matrix, first: usize, count: usize, form: &mut [u32]) {
        for k in 0..count {
            self.minus(a, (first, count, k), form);
        }
    }

    fn difference(&mut self, a: &Matrix, i: usize) {
        let l = &self.layout.slots[i].1;
        if let Some(r) = &l.rounding {
            let (low, mut form) =
                (&l.sorts[l.sorts.len() - 1], self.layout.dealing.mixed(&self.run, &r.lines));
            self.forms(a, low.first, low.count, &mut form);
            give_pieces(&mut self.run, &r.opened, &form);
        }
    }

    /// The forms of all slots.
    fn differences(&mut self, a: &Matrix) {
        for i in 0..self.layout.slots.len() {
            self.difference(a, i);
        }
    }

    /// The points of the numbers of leader w for some attempts.
    fn led_points(&self, a: &Matrix, first: usize, count: usize, w: usize) -> Vec<u32> {
        let mut out = Vec::with_capacity(count * LOW);
        for x in first..first + count {
            times(a, &self.of(x, 0).summands[w], &self.of(x, 1).summands[w], &mut out);
        }
        out
    }

    /// The values that this party knows.
    fn led_values(&self, a: &Matrix, first: usize, count: usize) -> Secret<u32> {
        let mut out = Secret::new(Vec::with_capacity(count * LOW));
        for x in first..first + count {
            times(a, &self.of(x, 0).own, &self.of(x, 1).own, &mut out);
        }
        out
    }

    /// The side and the numbers under word w of a run of attempts with f leaders.
    fn led_word(&self, a: &Matrix, run: &(usize, usize, Vec<usize>), w: usize) -> (Vec<u32>, Secret<u32>) {
        let (mut points, mut own, f) = (Vec::new(), Secret::new(Vec::new()), run.2.len() - 1);
        if w < f {
            points = self.led_points(a, run.0, run.1, w);
        }
        if self.layout.dealing.knows(run.2[w], self.me) {
            own = self.led_values(a, run.0, run.1);
        }
        if w == f {
            last_words(&self.layout.profile.code(), &mut own);
        }
        (points, own)
    }

    /// The sides and numbers of the leaders and of their set in one run.
    fn led(
        &self,
        a: &Matrix,
        run: &(usize, usize, Vec<usize>),
        numbers: &mut [Secret<u32>],
        sides: &mut Vec<(usize, Vec<u32>)>,
    ) {
        for w in 0..run.2.len() {
            let (points, own) = self.led_word(a, run, w);
            numbers[run.2[w]] = own;
            sides.push((run.2[w], points));
        }
    }

    /// The same in all runs of a rounding.
    fn all_led(
        &self,
        a: &Matrix,
        r: &Rounding,
        numbers: &mut [Secret<u32>],
        sides: &mut Vec<(usize, Vec<u32>)>,
    ) {
        for k in 0..r.runs.len() {
            self.led(a, &r.runs[k], numbers, sides);
        }
    }

    /// The late numbers of slot number i.
    fn late_in(
        &mut self,
        a: &Matrix,
        i: usize,
        numbers: &mut [Secret<u32>],
        sides: &mut Vec<(usize, Vec<u32>)>,
    ) {
        if let Some(r) = &self.layout.slots[i].1.rounding {
            self.all_led(a, r, numbers, sides);
            let mut shift = opened(&self.run, &r.opened);
            less(&mut shift, lines::rounding_constant(&self.layout.profile.code()));
            if !shift.is_empty() {
                shift.resize(r.lines.count(), 0);
                self.layout.dealing.absorb(&mut self.run, self.me, &r.lines, &shift, numbers);
            }
        }
    }

    /// The late numbers and the sides of their ties.
    fn late(&mut self, a: &Matrix) {
        let (mut numbers, mut sides) = (self.layout.dealing.blank(), Vec::new());
        for i in 0..self.layout.slots.len() {
            self.late_in(a, i, &mut numbers, &mut sides);
        }
        while let Some((entry, points)) = sides.pop() {
            if let Some(side) = self.layout.dealing.entries[entry].side {
                self.run.give_residues(side, points);
            }
        }
        self.layout.dealing.enter(&mut self.run, self.me, true, &numbers);
    }

    /// The lines that give the digits of slot number i.
    fn picks_in(&mut self, i: usize) {
        let l = &self.layout.slots[i].1;
        let mut picked = l.picked(&self.layout.profile, &self.layout.order, &self.run);
        for g in 0..2 * l.sorts.len() {
            let (digits, list) = (&l.sorts[g / 2].digits[g % 2], core::mem::take(&mut picked[g / 2][g % 2]));
            self.run.give_public(digits.have, have(&list));
            self.run.give_picks(digits.picks, list);
        }
    }

    /// After the tops of the digits: the lines that give digits.
    fn picks(&mut self) {
        for i in 0..self.layout.slots.len() {
            self.picks_in(i);
        }
    }

    /// The place among the vectors of powers and the opened part of the fold, for the digit on a lane from a line.
    fn digit(&self, (i, g, side): (usize, usize, usize), lane: usize, line: usize) -> (usize, usize, u32) {
        let (l, sort) = (&self.layout.slots[i].1, self.sort(i, g));
        let digits = &sort.digits[side];
        let top = number(&self.run, &l.digit_top, line) << 6;
        let opened = top | number(&self.run, &digits.rest, lane) << digits.bits;
        let r = sort.short_slot(&self.layout.profile, &self.layout.order, lane);
        (3 * r + digits.bits - 4, digits.at[lane], opened)
    }

    /// k_p plus 2 p.
    fn lift(&self) -> u32 {
        lines::short_constant(&self.layout.profile.code()) + 2 * fp::MOD
    }

    /// The points of the digits for iota (0) or h (1) of a sort, from the lines in list.
    fn digits_of(&self, of: (usize, usize, usize), list: &[u32], mixed: &[u32], all: &mut [Vec<u32>]) {
        let constant = self.lift();
        for lane in 0..list.len() {
            if list[lane] != NONE {
                let (at, place, opened) = self.digit(of, lane, list[lane] as usize);
                all[at][place] = fp::add(mixed[list[lane] as usize], (constant - opened) % fp::MOD);
            }
        }
    }

    /// The lines of the digits of slot number i, and the points of their sums.
    fn digit_lines(&self, i: usize) -> (Vec<[Vec<u32>; 2]>, Secret<u32>) {
        let l = &self.layout.slots[i].1;
        let picked = l.picked(&self.layout.profile, &self.layout.order, &self.run);
        (picked, self.layout.dealing.mixed(&self.run, &l.digits))
    }

    /// Writes the points of all digits of slot number i into all.
    fn digits_in(&self, i: usize, all: &mut [Vec<u32>]) {
        let (picked, mixed) = self.digit_lines(i);
        for g in 0..2 * picked.len() {
            self.digits_of((i, g / 2, g % 2), &picked[g / 2][g % 2], &mixed, all);
        }
    }

    /// Zeros for vector number i of powers.
    fn room(&self, i: usize) -> Vec<u32> {
        vec![0; lanes_of(&self.run, &self.layout.powers[i / 3][i % 3])]
    }

    /// The points of all digits, by slot and size.
    fn all_digits(&self) -> Vec<Vec<u32>> {
        let mut all = Vec::new();
        for i in 0..3 * self.slots() {
            all.push(self.room(i));
        }
        for i in 0..self.layout.slots.len() {
            self.digits_in(i, &mut all);
        }
        all
    }

    /// After their last bits: the digits modulo p.
    fn digits(&mut self) {
        let mut all = self.all_digits();
        while let Some(points) = all.pop() {
            if !points.is_empty() {
                self.run.give_residues(self.layout.powers[all.len() / 3][all.len() % 3][0], points);
            }
        }
    }

    /// The points of [V = k] for all digits of one slot and size, at k count + lane.
    fn hot(&self, r: usize, b: usize, table: &[Vec<u32>]) -> Secret<u32> {
        let powers = &self.layout.powers[r][b];
        let count = lanes_of(&self.run, powers);
        let mut out = Secret::new(vec![0u32; table.len() * count]);
        for k in 0..table.len() {
            evaluate(&self.run, powers, &table[k], &mut out[k * count..(k + 1) * count]);
        }
        out
    }

    /// These points for all slots and sizes.
    fn all_hot(&self) -> Vec<Secret<u32>> {
        let (tables, mut out) = ([lagrange(16), lagrange(32), lagrange(64)], Vec::new());
        for i in 0..3 * self.slots() {
            out.push(self.hot(i / 3, i % 3, &tables[i % 3]));
        }
        out
    }

    /// The vectors b (0) or a (1) of part a of a sort, with size entries for each slot of the test.
    fn vectors(&self, sort: &Sort, a: usize, side: usize, size: usize, hot: &[Secret<u32>]) -> Vec<u32> {
        let (slots, digits) = (sort.kind.shape().slots, &sort.digits[side]);
        let mut out = Vec::with_capacity(slots * size);
        for j in 0..slots {
            let lane = j * sort.count + a;
            let at = 3 * sort.short_slot(&self.layout.profile, &self.layout.order, lane) + digits.bits - 4;
            let theta = number(&self.run, &digits.theta, lane) as usize;
            entries(&hot[at], theta, (digits.at[lane], hot[at].len() >> digits.bits), size, &mut out);
        }
        out
    }

    /// The masks zeta of part a of a sort.
    fn masks(&self, l: &Slot, sort: &Sort, a: usize, zeta: &[u32]) -> Vec<u32> {
        let (slots, code) = (sort.kind.shape().slots, self.layout.profile.code());
        let constant = (lines::short_constant(&code) + lines::mask_constant(sort.kind)) % fp::MOD;
        let mut out = Vec::with_capacity(slots);
        for j in 0..slots {
            let line = l.mask_of[sort.from + j * sort.count + a] as usize;
            out.push(fp::sub(0, fp::add(zeta[line], constant)));
        }
        out
    }

    /// The slots of part a of a sort.
    fn near(&self, (s, l): (usize, &Slot), sort: &Sort, a: usize, hot: &[Secret<u32>], zeta: &[u32]) -> Near {
        let (shape, m) = (sort.kind.shape(), self.run.plan().terms().small().m);
        let (j, lanes) = (shape.slots, (sort.from + a, sort.count, shape.slots));
        let mut lambda = vec![0; m * j.div_ceil(64)];
        if let Some(w) = sort.lambda {
            strided(&mut lambda, 0, self.run.bits(w), m, (a, sort.count, j));
        }
        Near {
            slot: s,
            a: self.vectors(sort, a, 1, shape.rows(), hot),
            b: self.vectors(sort, a, 0, 1 << shape.inner, hot),
            zeta: self.masks(l, sort, a, zeta),
            lambda,
            high: table(&self.run, &l.high, m, lanes),
            low: table(&self.run, &l.low, m, lanes),
        }
    }

    /// The points of w_1 of attempt a among those of a slot.
    fn top(&self, r: &Rounding, a: usize) -> Vec<Vec<u64>> {
        let (m, mut out) = (self.run.plan().terms().small().m, Vec::new());
        for s in 0..self.layout.profile.slots {
            out.push(top_in(&self.run, r, m, s, a, self.layout.profile.top(s).1));
        }
        out
    }

    /// Takes the reply to Verdict.
    pub fn finish(mut self, reply: &[u8]) -> Result<Made, Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            Ok(self.made(digest))
        })
    }

    /// What the item with this index keeps for life.
    fn origin(&self, index: usize) -> Origin {
        let (rid, preparers) = (self.run.rid(), self.run.plan().parties().preparers);
        Origin { rid, index, preparers, online: self.layout.order.online }
    }

    /// New part x of a kind, with its slots.
    fn new_item(&self, kind: Kind, x: usize, near: Near) -> Part {
        let (o, held) = (&self.layout.order, &self.held[side(kind)][x]);
        let (y, summands, own) = (held.y.to_vec(), held.summands.to_vec(), held.own.to_vec());
        Part {
            origin: self.origin(o.index(kind, x)),
            kind,
            new: new_part(o, kind, x),
            y,
            summands,
            own,
            near,
        }
    }

    /// Part a of a sort of nonces. good marks the parts of this kind that give an output.
    fn made_part(&self, (i, g, a): (usize, usize, usize), good: &[bool], read: &Read) -> Option<Part> {
        let (s, l, sort) = (self.layout.slots[i].0, &self.layout.slots[i].1, self.sort(i, g));
        if !good[sort.first + a] {
            return None;
        }
        let near = self.near((s, l), sort, a, &read.hot, &read.zeta);
        Some(self.new_item(sort.kind, sort.first + a, near))
    }

    /// All parts of such a sort.
    fn made_parts(&self, i: usize, g: usize, good: &[bool], read: &Read, out: &mut Vec<Option<Part>>) {
        for a in 0..self.sort(i, g).count {
            out.push(self.made_part((i, g, a), good, read));
        }
    }

    /// The low part of attempt a of a sort.
    fn made_low(&self, (i, g, a): (usize, usize, usize), good: &[bool], read: &Read) -> Option<Low> {
        let (s, l, sort) = (self.layout.slots[i].0, &self.layout.slots[i].1, self.sort(i, g));
        if !good[sort.first + a] {
            return None;
        }
        let origin = self.origin(self.layout.order.index(Kind::Low, sort.first + a));
        match &l.rounding {
            Some(r) => {
                let near = self.near((s, l), sort, a, &read.hot, &read.zeta);
                Some(Low { origin, w1: self.top(r, a), near })
            }
            None => None,
        }
    }

    /// The low parts of the attempts of a slot.
    fn made_lows(&self, i: usize, g: usize, good: &[bool], read: &Read, out: &mut Vec<Option<Low>>) {
        for a in 0..self.sort(i, g).count {
            out.push(self.made_low((i, g, a), good, read));
        }
    }

    /// The outputs of a sort.
    fn made_of(&self, i: usize, g: usize, whole: &[Vec<bool>; 3], read: &Read, made: &mut Made) {
        match self.sort(i, g).kind {
            Kind::Kept => self.made_parts(i, g, &whole[0], read, &mut made.kept),
            Kind::Fresh => self.made_parts(i, g, &whole[1], read, &mut made.fresh),
            Kind::Low => self.made_lows(i, g, &whole[2], read, &mut made.attempts),
        }
    }

    /// The sums of the lines of masks in slot number i.
    fn mask_lines(&self, i: usize) -> Secret<u32> {
        self.layout.dealing.mixed(&self.run, &self.layout.slots[i].1.masks)
    }

    /// The outputs of slot number i.
    fn made_in(&self, i: usize, whole: &[Vec<bool>; 3], read: &mut Read, made: &mut Made) {
        read.zeta = self.mask_lines(i);
        for g in 0..self.sorts(i) {
            self.made_of(i, g, whole, read, made);
        }
    }

    /// Gate i.
    fn gate(&self, i: usize) -> Gate {
        let origin = self.origin(self.layout.order.gate(i));
        Gate { origin, m: self.gates[i * LOW..(i + 1) * LOW].to_vec() }
    }

    /// All gates.
    fn made_gates(&self) -> Vec<Gate> {
        let mut out = Vec::new();
        for i in 0..self.layout.order.gates {
            out.push(self.gate(i));
        }
        out
    }

    /// The outputs of all slots.
    fn made_all(&self, whole: &[Vec<bool>; 3], read: &mut Read, made: &mut Made) {
        for i in 0..self.layout.slots.len() {
            self.made_in(i, whole, read, made);
        }
    }

    fn made(&self, digest: Digest) -> Made {
        let (whole, gates) = (self.layout.whole(&self.run), self.made_gates());
        let mut read = Read { hot: self.all_hot(), zeta: Secret::new(Vec::new()) };
        let mut made = Made { digest, kept: Vec::new(), fresh: Vec::new(), attempts: Vec::new(), gates };
        self.made_all(&whole, &mut read, &mut made);
        made
    }
}

/// What the slots of parts read: the points of [V = k], and the sums of the lines of masks in one slot.
struct Read {
    hot: Vec<Secret<u32>>,
    zeta: Secret<u32>,
}

/// The coordinator's state in a batch.
pub struct Watch {
    relay: Relay,
    layout: Layout,
    rid: Digest,
}

impl Watch {
    /// carried holds what all know of the carried parts, in the order of the request.
    pub fn new(
        group: &Group,
        terms: &Terms,
        request: &Request,
        order: &Order,
        carried: &[(Origin, New)],
    ) -> Result<Watch, Abort> {
        Watch::begin(group, terms, request, order, carried, 0)
    }

    /// The same, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn without(
        group: &Group,
        terms: &Terms,
        request: &Request,
        order: &Order,
        carried: &[(Origin, New)],
        rules: u64,
    ) -> Result<Watch, Abort> {
        Watch::begin(group, terms, request, order, carried, rules)
    }

    fn begin(
        group: &Group,
        terms: &Terms,
        request: &Request,
        order: &Order,
        carried: &[(Origin, New)],
        rules: u64,
    ) -> Result<Watch, Abort> {
        let mut news = Vec::with_capacity(carried.len());
        for i in 0..carried.len() {
            news.push(carried[i].1);
        }
        let (mut layout, plan) = Layout::new(&group.profile, terms, request.preparers, order, &news, rules)?;
        let rid = request.name(&order.held(carried));
        layout.lists.clear();
        Ok(Watch { relay: Relay::new(plan, &rid), layout, rid })
    }

    /// The layout and the relay.
    #[cfg(feature = "lab")]
    pub fn parts(&self) -> (&Layout, &Relay) {
        (&self.layout, &self.relay)
    }

    /// Takes the messages of all preparers, and gives the replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        self.relay.round(messages)
    }

    /// After the replies to Verdict, what the batch has shown.
    pub fn seen(&self) -> Option<Seen> {
        if !self.relay.ended() {
            return None;
        }
        let mut whole = self.layout.whole(&self.relay);
        let (kept, fresh) = (core::mem::take(&mut whole[0]), core::mem::take(&mut whole[1]));
        let attempts = core::mem::take(&mut whole[2]);
        Some(Seen { rid: self.rid, digest: self.relay.digest(), kept, fresh, attempts })
    }
}
