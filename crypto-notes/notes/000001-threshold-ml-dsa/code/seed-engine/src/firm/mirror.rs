//! A program without messages: the points of its wires less their public terms, or these terms alone.
use super::probe;
use super::probe::Lanes;
use crate::Set;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::program::Node;
use crate::program::Op;
use crate::program::Picks;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Shown;
use crate::program::Step;
use crate::program::Wire;
use crate::relay::Relay;
use crate::run::Run;
use crate::store::Data;
use crate::store::Store;
use crate::terms;

/// The linear part of a program. A holder's mirror draws from its seeds and takes all replies and constants as zero. A
/// shadow has no seeds and takes them as they are. The two add up to the points of the holder.
pub struct Mirror {
    pub(crate) plan: Plan,
    pub(crate) store: Store,
    /// The place and the mask of each shown wire.
    shown: Vec<Option<(usize, Wire)>>,
    pub(crate) shadow: bool,
    /// The provers for which words are drawn together, and those that wait, by round and prover.
    pub(crate) provers: Set,
    pub(crate) words: Vec<(Vec<u8>, usize, Vec<Data>)>,
}

/// Zeros in the form of points with m planes.
pub(crate) fn zeros(ring: Ring, count: usize, m: usize) -> Data {
    match ring {
        Ring::Bit => Data::Words(vec![0; m * count.div_ceil(64)]),
        Ring::K => Data::K(vec![Default::default(); count]),
        Ring::F => Data::F(vec![Default::default(); count]),
        Ring::P26 => Data::P(vec![Default::default(); count]),
        Ring::Z(_) => Data::Wide(vec![0; m * count]),
        Ring::L(_) => Data::L(vec![Default::default(); count]),
        Ring::Large => Data::Wide(vec![0; count]),
        Ring::Large6 => Data::Large(vec![Default::default(); count]),
        _ => Data::Residues(vec![0; count]),
    }
}

/// A copy.
pub(crate) fn copy(x: &Data) -> Data {
    match x {
        Data::Words(x) => Data::Words(x.clone()),
        Data::Residues(x) => Data::Residues(x.clone()),
        Data::K(x) => Data::K(x.clone()),
        Data::F(x) => Data::F(x.clone()),
        Data::P(x) => Data::P(x.clone()),
        Data::Wide(x) => Data::Wide(x.clone()),
        Data::L(x) => Data::L(x.clone()),
        Data::Large(x) => Data::Large(x.clone()),
        _ => Data::None,
    }
}

/// Appends a given copy of each of the first count public vectors.
fn doubled(publics: &mut Vec<Shown>, count: usize) {
    for i in 0..count {
        let copy = Shown { given: true, ..publics[i].clone() };
        publics.push(copy);
    }
}

/// The linear part of an operation on so many lanes. Factors stand after the first count public vectors.
fn linear(op: Op, lanes: usize, count: usize) -> Op {
    match op {
        Op::And(a, p) => Op::And(a, Public(count + p.0)),
        Op::Not(a) | Op::Flip(a, _) => Op::Concat(vec![(a, 0, lanes)]),
        Op::Sum(parts, _) => Op::Sum(parts, false),
        op => op,
    }
}

fn bend(node: &mut Node, shadow: bool, count: usize) {
    if !shadow {
        node.op = linear(node.op.clone(), node.count, count);
    }
    if shadow || !matches!(node.op, Op::OfSet(_)) {
        node.known = 0;
    }
}

fn bend_all(nodes: &mut [Node], shadow: bool, count: usize) {
    for i in 0..nodes.len() {
        bend(&mut nodes[i], shadow, count);
    }
}

/// Notes place i and its masks at the wires that it shows.
fn show(step: &Step, i: usize, shown: &mut [Option<(usize, Wire)>]) {
    show_one(step.mask, step.out, i, shown);
    for k in 0..step.also.len() {
        let pair = step.also[k];
        let (mask, out) = pair;
        shown[out.0] = Some((i, mask));
    }
}

fn show_one(mask: Option<Wire>, out: Option<Wire>, i: usize, shown: &mut [Option<(usize, Wire)>]) {
    if let (Some(mask), Some(out)) = (mask, out) {
        shown[out.0] = Some((i, mask));
    }
}

fn shown(plan: &Plan) -> Vec<Option<(usize, Wire)>> {
    let mut out = vec![None; plan.nodes.len()];
    for i in 0..plan.steps.len() {
        show(&plan.steps[i], i, &mut out);
    }
    out
}

fn reply(p: &Shown, shadow: bool) -> Data {
    if shadow || p.given { Data::None } else { zeros(p.ring, p.count, 1) }
}

fn replies(publics: &[Shown], shadow: bool) -> Vec<Data> {
    let mut out = Vec::new();
    for i in 0..publics.len() {
        out.push(reply(&publics[i], shadow));
    }
    out
}

fn copy_all(into: &mut [Data], from: &[Data], count: usize) {
    for i in 0..count {
        into[i] = copy(&from[i]);
    }
}

/// The low bits of m planes of values.
fn low_bits(x: &[u64], m: usize, count: usize) -> Vec<u64> {
    let each = count.div_ceil(64);
    let mut bits = vec![0u64; m * each];
    for k in 0..m * count {
        bits[k / count * each + k % count / 64] |= (x[k] & 1) << (k % count % 64);
    }
    bits
}

fn lowered(x: Data, low: bool, m: usize, count: usize) -> Data {
    if low { Data::Words(low_bits(x.wide(), m, count)) } else { x }
}

fn all_lowered(drawn: &mut [(Data, Data)], low: &[bool], m: usize, wanted: &[Lanes]) -> Vec<Data> {
    let mut out = Vec::with_capacity(wanted.len());
    for i in 0..drawn.len() {
        let x = core::mem::replace(&mut drawn[i].0, Data::None);
        out.push(lowered(x, low[i], m, wanted[i].2));
    }
    out
}

/// Writes residues from lane first on into a vector of count lanes, which is made if it is not there.
fn write(held: &mut Data, x: &[u32], first: usize, count: usize) {
    if !held.is_some() && !x.is_empty() {
        *held = Data::Residues(vec![0; count]);
    }
    if let Data::Residues(all) = held {
        all[first..first + x.len()].copy_from_slice(x);
    }
}

/// Whether entry i joins the last run.
fn joins(wanted: &[(usize, usize)], i: usize, runs: &[Lanes]) -> bool {
    let (w, lane, last) = (wanted[i].0, wanted[i].1, runs.len().wrapping_sub(1));
    i > 0 && wanted[i - 1].0 == w && lane < runs[last].1 + runs[last].2 + 16
}

fn lengthen(run: &mut Lanes, lane: usize) {
    run.2 = lane + 1 - run.1;
}

fn mark(need: &mut [bool], wires: &[Wire]) {
    for i in 0..wires.len() {
        need[wires[i].0] = true;
    }
}

/// The wires to form, and the drawn ones among them.
struct Needs {
    need: Vec<bool>,
    drawn: Vec<Wire>,
}

impl Mirror {
    fn new(mut plan: Plan, shadow: bool) -> Mirror {
        let count = plan.publics.len();
        doubled(&mut plan.publics, if shadow { 0 } else { count });
        bend_all(&mut plan.nodes, shadow, count);
        let store = Store {
            points: probe::nothing(plan.nodes.len()),
            values: probe::nothing(plan.nodes.len()),
            publics: replies(&plan.publics, shadow),
            handed: probe::nothing(plan.steps.len()),
            stars: Vec::new(),
        };
        let shown = shown(&plan);
        Mirror { plan, store, shown, shadow, provers: 0, words: Vec::new() }
    }

    /// A holder's mirror.
    pub fn holder(plan: Plan) -> Mirror {
        Mirror::new(plan, false)
    }

    fn shadow(plan: Plan, publics: &[Data]) -> Mirror {
        let mut out = Mirror::new(plan, true);
        let room = out.store.publics.len();
        copy_all(&mut out.store.publics, publics, if publics.len() < room { publics.len() } else { room });
        out
    }

    /// A shadow on the replies that a party has taken.
    pub fn of_run(run: &Run) -> Mirror {
        Mirror::shadow(run.plan.clone(), &run.store.publics)
    }

    /// A shadow on the replies of the coordinator.
    pub fn of_relay(relay: &Relay) -> Mirror {
        Mirror::shadow(relay.plan().clone(), relay.publics())
    }

    /// Names the provers whose sheets will read this mirror on the same rows, so that their words are drawn together.
    pub fn serve(&mut self, provers: Set) {
        self.provers = provers & self.plan.parties.preparers;
        self.words.clear();
    }

    /// The plan.
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    fn given(&self, w: Wire, ring: Ring) -> bool {
        self.plan.nodes[w.0].ring == ring && matches!(self.plan.nodes[w.0].op, Op::Given)
    }

    /// Gives the m planes of a given wire of bits.
    pub fn give_bits(&mut self, w: Wire, planes: Vec<u64>) {
        let len = self.plan.terms.small().m * self.plan.count(w).div_ceil(64);
        assert!(self.given(w, Ring::Bit) && planes.len() == len);
        self.store.points[w.0] = super::cleared(planes, self.plan.count(w));
    }

    /// Gives a wire of residues modulo q or p. It panics on one that is not under its modulus.
    pub fn give_residues(&mut self, w: Wire, points: Vec<u32>) {
        let given = self.given(w, Ring::Residue) || self.given(w, Ring::Short);
        assert!(given && points.len() == self.plan.count(w));
        self.store.points[w.0] = Data::Residues(points).reduced(self.plan.nodes[w.0].ring);
    }

    /// Gives the m planes of a given wire modulo 2^n.
    pub fn give_wide(&mut self, w: Wire, planes: Vec<u64>) {
        let (node, m) = (&self.plan.nodes[w.0], self.plan.terms.small().m);
        assert!(matches!((node.ring, &node.op), (Ring::Z(_), Op::Given)) && planes.len() == m * node.count);
        self.store.points[w.0] = Data::Wide(planes);
    }

    /// The planes of a wire modulo 2^n.
    pub fn wide(&self, w: Wire) -> &[u64] {
        self.store.point(w).wide()
    }

    /// A public reply modulo 2^n.
    pub fn public_wide(&self, p: Public) -> &[u64] {
        self.store.public(p).wide()
    }

    /// The mask under which a wire is shown, or the wire.
    fn mask(&self, w: Wire) -> Wire {
        if let Some((_, mask)) = self.shown[w.0] { mask } else { w }
    }

    /// The wire of which this one is the low bit, or the wire.
    fn under(&self, w: Wire) -> Wire {
        if let Op::Low(drawn) = self.plan.nodes[w.0].op { drawn } else { w }
    }

    /// The run of a drawn wire that serves this one, and whether its low bits are read.
    fn source(&self, names: usize, (w, lane, count): Lanes) -> Option<(Lanes, bool)> {
        let mask = self.mask(w);
        let under = self.under(mask);
        let (r, _) = probe::drawn_at(&self.plan, under)?;
        if self.shadow || lane + count > self.plan.count(w) || self.plan.regions[r].name.0 >= names {
            return None;
        }
        Some(((under, lane, count), under != mask))
    }

    fn sources(&self, names: usize, wanted: &[Lanes]) -> Option<(Vec<Lanes>, Vec<bool>)> {
        let (mut from, mut low) = (Vec::new(), Vec::new());
        for i in 0..wanted.len() {
            let (run, bits) = self.source(names, wanted[i])?;
            from.push(run);
            low.push(bits);
        }
        Some((from, low))
    }

    /// At a holder, the points of runs of lanes (wire, first lane, count) of wires that are drawn, low bits
    /// of a drawn wire, or shown under either. It gives these lanes alone. None if a wire is of another kind.
    /// Each count is 1 or more.
    pub fn runs(&self, keys: &Keys, names: &[Digest], wanted: &[(Wire, usize, usize)]) -> Option<Vec<Data>> {
        let (from, low) = self.sources(names.len(), wanted)?;
        let mut drawn = probe::lanes(keys, &self.plan, names, &from);
        Some(all_lowered(&mut drawn, &low, self.plan.terms.small().m, wanted))
    }

    /// Gives the values of a set, at a holder outside it.
    pub fn enter_bits(&mut self, w: Wire, bits: Vec<u64>) {
        assert!(
            matches!(self.plan.nodes[w.0].op, Op::OfSet(_)) && bits.len() == self.plan.count(w).div_ceil(64)
        );
        self.store.values[w.0] = super::cleared(bits, self.plan.count(w));
    }

    /// Gives public bits that serve as factors.
    pub fn give_public(&mut self, p: Public, bits: Vec<u64>) {
        let (ring, count) = (self.plan.publics[p.0].ring, self.plan.publics[p.0].count);
        assert!(ring == Ring::Bit && bits.len() == count.div_ceil(64));
        let at = self.apart() + p.0;
        self.store.publics[at] = super::cleared(bits, count);
    }

    /// A holder keeps factors apart from replies, which count as zero.
    fn apart(&self) -> usize {
        if self.shadow { 0 } else { self.plan.publics.len() / 2 }
    }

    /// Gives a list of lanes.
    pub fn give_picks(&mut self, p: Picks, lanes: Vec<u32>) {
        assert!(lanes.len() == self.plan.publics[p.0.0].count);
        self.store.publics[p.0.0] = Data::Residues(lanes);
    }

    /// The points of a wire.
    pub fn point(&self, w: Wire) -> &Data {
        self.store.point(w)
    }

    /// The planes of a wire of bits.
    pub fn bits(&self, w: Wire) -> &[u64] {
        self.store.point(w).words()
    }

    /// The points of a wire of residues.
    pub fn residues(&self, w: Wire) -> &[u32] {
        self.store.point(w).residues()
    }

    /// The values of a drawn wire of bits, if this holder has all its seeds.
    pub fn known_bits(&self, w: Wire) -> &[u64] {
        self.store.value(w).words()
    }

    /// The same for residues.
    pub fn known_residues(&self, w: Wire) -> &[u32] {
        self.store.value(w).residues()
    }

    /// A public reply of bits.
    pub fn public_bits(&self, p: Public) -> &[u64] {
        self.store.public(p).words()
    }

    /// A public reply of residues.
    pub fn public_residues(&self, p: Public) -> &[u32] {
        self.store.public(p).residues()
    }

    /// Forms the points of these wires and of all that they read, down to drawn, given and shown wires. A holder hands
    /// in its keys and the names of the streams (rid, or those of the attempts of a run), and a shadow none. False if a
    /// given wire, a factor, a value or a reply is missing.
    pub fn form(&mut self, keys: Option<&Keys>, names: &[Digest], wanted: &[Wire]) -> bool {
        ct::wiped!(1 << 16, { self.formed(keys, names, wanted) })
    }

    /// Whether a wire holds drawn residues.
    fn draws(&self, w: Wire) -> bool {
        let node = &self.plan.nodes[w.0];
        matches!(node.ring, Ring::Residue | Ring::Short) && matches!(node.op, Op::Drawn(..))
    }

    /// The runs that cover a sorted list of lanes, the wire of each, and whether all wires serve.
    fn cover(&self, wanted: &[(usize, usize)]) -> (Vec<Lanes>, Vec<usize>, bool) {
        let (mut runs, mut to, mut good): (Vec<Lanes>, _, _) = (Vec::new(), Vec::new(), !self.shadow);
        for i in 0..wanted.len() {
            let entry = wanted[i];
            let (w, lane) = entry;
            let from = self.mask(Wire(w));
            good &= self.draws(from);
            if joins(wanted, i, &runs) {
                let last = runs.len() - 1;
                lengthen(&mut runs[last], lane);
            } else {
                runs.push((from, lane, 1));
                to.push(w);
            }
        }
        (runs, to, good)
    }

    fn write(&mut self, w: usize, first: usize, drawn: &(Data, Data)) {
        let count = self.plan.nodes[w].count;
        write(&mut self.store.points[w], drawn.0.residues(), first, count);
        write(&mut self.store.values[w], drawn.1.residues(), first, count);
    }

    fn write_all(&mut self, runs: &[Lanes], to: &[usize], drawn: &[(Data, Data)]) {
        for i in 0..drawn.len() {
            self.write(to[i], runs[i].1, &drawn[i]);
        }
    }

    /// A holder sets points and known values at lanes (wire, lane) of drawn or shown residues, and in short
    /// gaps. Other lanes stay or are zero, so form must not read these wires. False for another kind of wire.
    /// The lanes must exist, and their streams must have names.
    pub fn probe(&mut self, keys: &Keys, names: &[Digest], wanted: &mut [(usize, usize)]) -> bool {
        wanted.sort_unstable();
        let (runs, to, good) = self.cover(wanted);
        if good {
            let drawn = probe::lanes(keys, &self.plan, names, &runs);
            self.write_all(&runs, &to, &drawn);
        }
        good
    }

    /// Marks what wire i reads. False if its stream has no name.
    fn reads(&self, i: usize, names: usize, needs: &mut Needs) -> bool {
        mark(&mut needs.need, &terms::operands(&self.plan.nodes[i].op));
        if let Some((_, mask)) = self.shown[i] {
            needs.need[mask.0] = true;
        }
        let Some((r, _)) = probe::drawn_at(&self.plan, Wire(i)) else { return true };
        needs.drawn.push(Wire(i));
        self.shadow || self.plan.regions[r].name.0 < names
    }

    fn need(&self, i: usize, names: usize, needs: &mut Needs) -> bool {
        needs.need[i] &= !self.store.points[i].is_some();
        if needs.need[i] { self.reads(i, names, needs) } else { true }
    }

    fn needs(&self, names: usize, needs: &mut Needs, mut good: bool) -> bool {
        let count = self.plan.nodes.len();
        for k in 0..count {
            good &= self.need(count - 1 - k, names, needs);
        }
        good
    }

    /// The points of a shown wire: its mask, and in a shadow the reply too.
    fn unmask(&mut self, i: usize, step: usize, mask: Wire) -> bool {
        let mut points = copy(self.store.point(mask));
        if let (Some(p), true) = (self.plan.steps[step].public, self.shadow) {
            if !self.store.public(p).is_some() {
                return false;
            }
            terms::shift(&mut points, self.store.public(p), self.plan.nodes[i].ring);
        }
        self.store.points[i] = points;
        true
    }

    /// Whether a wire is drawn, whether it is drawn or the value of a set, and whether no form gives it.
    fn kind(&self, i: usize) -> (bool, bool, bool) {
        match self.plan.nodes[i].op {
            Op::Drawn(..) => (true, true, false),
            Op::OfSet(_) => (false, true, false),
            Op::Given | Op::Shown | Op::Second(..) => (false, false, true),
            _ => (false, false, false),
        }
    }

    /// Forms wire i. me is the number of a holder.
    fn one(&mut self, i: usize, me: Option<usize>) -> bool {
        let (e, (drawn, basic, missing)) = (self.plan.terms.small(), self.kind(i));
        if let Some((step, mask)) = self.shown[i] {
            self.unmask(i, step, mask)
        } else if self.shadow && basic {
            self.store.points[i] = zeros(self.plan.nodes[i].ring, self.plan.nodes[i].count, e.m);
            true
        } else if missing {
            false
        } else if let (Some(me), false) = (me, drawn) {
            terms::form(&self.plan, &mut self.store, i, e, me)
        } else if self.shadow {
            terms::form(&self.plan, &mut self.store, i, e, 0)
        } else {
            true
        }
    }

    fn all(&mut self, need: &[bool], me: Option<usize>, mut good: bool) -> bool {
        for i in 0..need.len() {
            if need[i] && good {
                good = self.one(i, me);
            }
        }
        good
    }

    /// A holder draws, and gives its number.
    fn draw(&mut self, keys: Option<&Keys>, names: &[Digest], drawn: &[Wire], good: bool) -> Option<usize> {
        let keys = keys?;
        if good {
            probe::wires(keys, &self.plan, names, drawn, &mut self.store);
        }
        Some(keys.me)
    }

    fn formed(&mut self, keys: Option<&Keys>, names: &[Digest], wanted: &[Wire]) -> bool {
        let mut needs = Needs { need: vec![false; self.plan.nodes.len()], drawn: Vec::new() };
        mark(&mut needs.need, wanted);
        let good = self.needs(names.len(), &mut needs, keys.is_some() != self.shadow);
        let me = self.draw(keys, names, &needs.drawn, good);
        self.all(&needs.need, me, good)
    }
}
