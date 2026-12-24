//! A party's run of a batch.
use crate::Abort;
use crate::base::Base;
use crate::base::Bit;
use crate::base::Data;
use crate::base::Held;
use crate::base::Planes;
use crate::base::Ring;
use crate::base::on_any;
use crate::base::on_ring;
use crate::base::seen;
use crate::check::Prover;
use crate::hash;
use crate::hash::Digest;
use crate::keys::Keys;
use crate::keys::Request;
use crate::keys::Salt;
use crate::keys::blank;
use crate::list;
use crate::macs;
use crate::places;
use crate::places::Class;
use crate::places::Stage;
use crate::points;
use crate::points::Terms;
use crate::program::Kind;
use crate::program::Node;
use crate::program::Op;
use crate::program::Plan;
use crate::program::Shape;
use crate::program::Step;
use crate::program::Test;
use crate::program::To;
use crate::program::Wire;
use crate::program::Words;
use crate::rule;
use crate::supply;
use crate::supply::Streams;
use crate::supply::Turns;
use crate::text::Text;
use mldsa::keccak::Stream;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;

/// The state between two messages. It stops for good at any refusal.
pub struct Run {
    plan: Plan,
    me: usize,
    /// The digest of the keys on which it started, which the own key and the note also read.
    keys: Zeroizing<Vec<u8>>,
    /// The points of each node, once they stand.
    points: Vec<Data>,
    /// The drafts of each part of each pool, and of each chosen node.
    drafts: Vec<Vec<Data>>,
    turns: Turns,
    /// The digest of the chain, and the messages sent.
    view: Digest,
    round: usize,
    note: [u8; 32],
    prover: Option<Box<Prover>>,
    /// The own points in the open list, and the last sums.
    listed: Vec<Data>,
    last: Vec<Data>,
    stopped: bool,
    without: u64,
}

fn stored(keys: &Keys) -> Zeroizing<Vec<u8>> {
    Zeroizing::new(
        hash::digest(
            "large-engine/stored",
            &[&keys.terms.encode(), &[keys.me as u8], &keys.name, keys.pairs.as_flattened()],
        )
        .to_vec(),
    )
}

fn fits<B: Held>(x: &Data, planes: usize, count: usize) -> bool {
    let Some(x) = B::view(x) else { return false };
    let sizes = x.planes == planes && x.count == count && x.data.len() == planes * B::words(count);
    let mut over = 0;
    for c in 0..if sizes && B::RING == Ring::Bit && !count.is_multiple_of(64) { planes } else { 0 } {
        over |= B::word(x.plane(c), count / 64) >> (count % 64);
    }
    for i in 0..if sizes && B::RING == Ring::Q { x.data.len() } else { 0 } {
        over |= (mldsa::Q as u64 - 1).wrapping_sub(B::get(&x.data, i)) >> 63;
    }
    sizes && ct::open(over == 0)
}

/// Whether vector number at stands and fits.
fn fits_at(all: &[Data], at: usize, ring: Ring, planes: usize, count: usize) -> bool {
    at < all.len() && on_ring!(ring, B, fits::<B>(&all[at], planes, count))
}

/// The planes of values of a chosen node.
fn values(terms: &Terms, node: &Node) -> usize {
    if node.shape == Shape::Equal { 1 } else { terms.values(node.ring) }
}

/// Whether the caller's vectors are those that the plan names.
fn admits(plan: &Plan, given: &[Data], chosen: &[Data]) -> bool {
    let (mut first, mut second, mut good) = (0, 0, true);
    for i in 0..plan.nodes.len() {
        let node = &plan.nodes[i];
        if let Op::Given = node.op {
            good &= fits_at(given, first, node.ring, node.ring.planes(), node.count);
            first += 1;
        } else if let Op::Chosen(_) = node.op {
            good &= fits_at(chosen, second, node.ring, values(&plan.terms, node), node.count);
            second += 1;
        }
    }
    good && first == given.len() && second == chosen.len()
}

/// Whether the request names these keys and holds this salt at its place.
fn names(keys: &Keys, terms: &Terms, request: &Request, salt: &Salt) -> bool {
    let named = request.kid == salt.kid && request.setup == salt.setup && request.setup == keys.name;
    keys.terms == *terms && named && request.salts.len() == terms.n && request.salts[keys.me] == salt.bytes
}

/// The own key also reads the digest of the keys, so that fresh bytes that others know do not give it.
fn streams(keys: &Keys, plan: &Plan, rid: &Digest, (fresh, kept): (&[u8; 32], &[u8])) -> Streams {
    let (terms, me) = (&plan.terms, keys.me);
    let own = Zeroizing::new(hash::short(fresh, "large-engine/own", &[rid, &[terms.number(me) as u8], kept]));
    let mut out = Streams::new((terms, me), &keys.pairs, &own, rid);
    if plan.groups {
        out.groups = crate::wedge::streams(&keys.groups, terms, me, rid);
    }
    out
}

/// Deals all pools, and gives the drafts of each.
fn deal_all(
    plan: &Plan,
    (me, rid): (usize, &Digest),
    streams: &mut Streams,
    text: &mut Text,
    without: u64,
) -> Vec<Vec<Data>> {
    let mut out = Vec::with_capacity(plan.pools.len() + 1);
    for i in 0..plan.pools.len() {
        let pool = (plan.pools[i].0, (plan.pools[i].1, supply::first(&plan.terms, rid, &plan.pools, i)));
        out.push(supply::deal(&plan.terms, me, streams, pool, text, without));
    }
    out
}

/// The points of all nodes at the start.
fn placed(plan: &Plan, mut given: Vec<Data>) -> Vec<Data> {
    let (mut out, mut at) = (vec![Data::None; plan.nodes.len()], 0);
    for i in 0..plan.nodes.len() {
        if let Op::Given = plan.nodes[i].op {
            out[i] = core::mem::replace(&mut given[at], Data::None);
            at += 1;
        }
    }
    out
}

/// Deals the own runs of chosen node i, and gives the drafts.
fn choose(
    plan: &Plan,
    (i, me): (usize, usize),
    streams: &mut Streams,
    values: &Data,
    text: &mut Text,
) -> Data {
    let (node, mut runs) = (&plan.nodes[i], Vec::with_capacity(plan.terms.n));
    for j in 0..plan.terms.n {
        runs.push(places::dealt_by(plan, i, j));
    }
    let (ends, how) = ((&plan.terms, me), (node.shape, &runs[..]));
    on_ring!(node.ring, B, B::hold(supply::choose(ends, streams, how, seen::<B>(values), text)))
}

/// The same for all chosen nodes.
fn choose_all(plan: &Plan, me: usize, streams: &mut Streams, chosen: &[Data], text: &mut Text) -> Vec<Data> {
    let mut out = Vec::with_capacity(chosen.len());
    for i in 0..plan.nodes.len() {
        if let Op::Chosen(_) = plan.nodes[i].op {
            let drafts = choose(plan, (i, me), streams, &chosen[out.len()], text);
            out.push(drafts);
        }
    }
    out
}

/// The words of these drawn nodes in a part of their pool, one node after another.
pub(crate) fn gathered<B: Held>(
    plan: &Plan,
    (nodes, lanes): (&[usize], usize),
    part: &Data,
    planes: usize,
) -> Planes<B> {
    let (mut out, mut to) = (Planes::<B>::new(planes, lanes), 0);
    for i in 0..nodes.len() {
        if let Op::Drawn(words) = plan.nodes[nodes[i]].op {
            let count = plan.nodes[nodes[i]].count;
            supply::gather(&mut out, to, part, words.at, count);
            to += count;
        }
    }
    out
}

/// Appends the next planes of a ring.
fn read(
    text: &mut Text,
    (ring, planes, count): (Ring, usize, usize),
    out: &mut Vec<Data>,
) -> Result<(), Abort> {
    out.push(on_ring!(ring, B, B::hold(text.take_all::<B>(planes, count, ring.bits())?)));
    Ok(())
}

fn read_all(text: &mut Text, sizes: &[(Ring, usize, usize)], out: &mut Vec<Data>) -> Result<(), Abort> {
    for i in 0..sizes.len() {
        read(text, sizes[i], out)?;
    }
    Ok(())
}

/// The values in slot 0.
fn first_slot(ring: Ring, slots: &Data) -> Data {
    on_ring!(ring, B, B::hold(seen::<B>(slots).rows(0, ring.planes())))
}

fn pad(me: usize, pads: &mut [Stream], x: &mut Data) {
    match x {
        Data::Bit(x) => macs::add_pads(me, pads, x),
        Data::Small(x) => macs::add_pads(me, pads, x),
        Data::Wide(x) => macs::add_pads(me, pads, x),
        Data::Q(x) => macs::add_pads(me, pads, x),
        Data::Huge(x) => macs::add_pads(me, pads, x),
        Data::None => {}
    }
}

impl Run {
    /// Tests the request against keys and salt, and gives the message of Deal. It takes the points of the given wires
    /// and the values of the chosen ones, each in the order of their calls, and 32 fresh bytes for the own key. Order
    /// also if these are all zero.
    pub fn start(
        keys: &Keys,
        plan: Plan,
        request: &Request,
        salt: Salt,
        (given, chosen): (Vec<Data>, Vec<Data>),
        fresh: &[u8; 32],
    ) -> Result<(Run, Vec<u8>), Abort> {
        Run::begin(keys, plan, (request, salt), (given, chosen), fresh, 0)
    }

    /// The same with some rules left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        keys: &Keys,
        plan: Plan,
        named: (&Request, Salt),
        values: (Vec<Data>, Vec<Data>),
        fresh: &[u8; 32],
        rules: u64,
    ) -> Result<(Run, Vec<u8>), Abort> {
        Run::begin(keys, plan, named, values, fresh, rules)
    }

    fn begin(
        keys: &Keys,
        plan: Plan,
        (request, salt): (&Request, Salt),
        (given, chosen): (Vec<Data>, Vec<Data>),
        fresh: &[u8; 32],
        without: u64,
    ) -> Result<(Run, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (me, served) = (keys.me, !plan.groups || keys.has_groups());
            if !names(keys, &plan.terms, request, &salt)
                || !admits(&plan, &given, &chosen)
                || !served
                || blank(fresh)
            {
                return Err(Abort::Order);
            }
            let (rid, mut out, mut text) = (request.name(&plan), Vec::new(), Text::default());
            macs::put_macs(keys, macs::JOIN, &rid, &mut out, without);
            let kept = stored(keys);
            let mut streams = streams(keys, &plan, &rid, (fresh, &kept));
            let mut drafts = deal_all(&plan, (me, &rid), &mut streams, &mut text, without);
            drafts.push(choose_all(&plan, me, &mut streams, &chosen, &mut text));
            let points = placed(&plan, given);
            text.end(&mut out);
            let run = Run {
                plan,
                me,
                keys: kept,
                points,
                drafts,
                turns: Turns::default(),
                view: rid,
                round: 1,
                note: [0; 32],
                prover: None,
                listed: Vec::new(),
                last: Vec::new(),
                stopped: false,
                without,
            };
            Ok((run, out))
        })
    }

    /// Takes the reply to the last message, and gives the next message, or None at a pass. It reads the 32 fresh bytes
    /// for its note only, and each step stops (Order) if they are all zero.
    pub fn step(&mut self, keys: &Keys, reply: &[u8], fresh: &[u8; 32]) -> Result<Option<Vec<u8>>, Abort> {
        ct::wiped!(STACK, {
            let over = places::stage(&self.plan, self.round) == Stage::Over;
            if over && !self.stopped {
                return Err(Abort::Order);
            }
            let good = !self.stopped && hash::same(&self.keys, &stored(keys)) && !blank(fresh);
            let out = if good { self.take(keys, reply) } else { Err(Abort::Order) };
            if let Err(why) = out {
                (self.stopped, self.prover) = (true, None);
                self.points.clear();
                self.drafts.clear();
                self.listed.clear();
                self.last.clear();
                return Err(why);
            }
            self.round += 1;
            Ok(self.send(keys, fresh))
        })
    }

    fn off(&self, rule: u64) -> bool {
        rule::off(self.without, rule)
    }

    /// The public values of a round of the check.
    fn shown(&self, stage: Stage, b: &[u8]) -> Result<Vec<Data>, Abort> {
        let (sizes, mut text, mut out) = (places::shown(&self.plan, stage), Text::of(b), Vec::new());
        read_all(&mut text, &sizes, &mut out)?;
        text.done()?;
        Ok(out)
    }

    fn take(&mut self, keys: &Keys, reply: &[u8]) -> Result<(), Abort> {
        let (r, stage) = (self.round, places::stage(&self.plan, self.round));
        self.take_sum(keys, stage, reply)?;
        if stage == Stage::Last {
            let slots = self.take_list(keys, stage, reply)?.0;
            return self.end(&slots);
        }
        let (public, before) = (self.public(keys, stage, reply)?, self.view);
        self.view = macs::chain(r, &before, &public);
        self.take_check(stage, &before, reply)
    }

    /// Tests the sum of MACs, in the rounds that have one.
    fn take_sum(&self, keys: &Keys, stage: Stage, reply: &[u8]) -> Result<(), Abort> {
        let (r, echo) = (self.round, stage == Stage::Echo);
        if (r > 2) & !echo {
            return Ok(());
        }
        let at = if r <= 2 { r - 1 } else { 2 };
        let (kind, rule) =
            ([macs::JOIN, macs::FIRST, macs::SECOND][at], [rule::JOIN, rule::FIRST, rule::SECOND][at]);
        if (reply.len() < 32) | ((r > 2) & (reply.len() > 32)) {
            return Err(Abort::Malformed);
        }
        if !macs::holds(keys, kind, &self.view, &reply[..32], self.without) && !self.off(rule) {
            return Err(Abort::Test);
        }
        Ok(())
    }

    /// Takes what comes before the chain moves, and gives the public part of the reply.
    fn public(&mut self, keys: &Keys, stage: Stage, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        match stage {
            Stage::Deal | Stage::Places => self.take_slices(reply),
            Stage::Notes => self.take_notes(reply),
            Stage::Form => self.take_form(keys, reply),
            Stage::Echo => Ok(Vec::new()),
            _ => Ok(reply.to_vec()),
        }
    }

    fn take_slices(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut text = Text::of(&reply[32 * (self.round <= 2) as usize..]);
        self.take_points(&mut text)?;
        text.done()?;
        places::derive(&self.plan, &mut self.points, self.round);
        Ok(Vec::new())
    }

    fn take_points(&mut self, text: &mut Text) -> Result<(), Abort> {
        if self.round == 1 {
            self.take_pools(text)?;
            self.take_chosen(text)
        } else {
            self.take_places(text)
        }
    }

    fn take_notes(&self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        if reply.len() != 32 * self.plan.terms.n {
            return Err(Abort::Malformed);
        }
        if reply[32 * self.me..32 * (self.me + 1)] != self.note {
            return Err(Abort::Test);
        }
        Ok(if self.off(rule::NOTES) { Vec::new() } else { reply.to_vec() })
    }

    /// The slots of the list at the start of the reply, and its length.
    fn take_list(&self, keys: &Keys, stage: Stage, reply: &[u8]) -> Result<(Vec<Data>, usize), Abort> {
        let parts = places::listed(&self.plan, stage);
        let len = list::bytes(&self.plan.terms, &parts).1;
        if (reply.len() < len) | ((stage == Stage::Last) & (reply.len() > len)) {
            return Err(Abort::Malformed);
        }
        let name = self.list_name(stage);
        match list::take(keys, &name, (&parts, &self.listed), &reply[..len], self.without) {
            Ok(slots) => Ok((slots, len)),
            Err(Abort::Test) if stage == Stage::Form && self.off(rule::FORM) => Ok((Vec::new(), len)),
            Err(why) => Err(why),
        }
    }

    fn take_form(&mut self, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let len = self.take_list(keys, Stage::Form, reply)?.1;
        self.last = self.shown(Stage::Form, &reply[len..])?;
        let mut out = Vec::with_capacity(reply.len());
        out.extend_from_slice(&reply[..len - 32]);
        out.extend_from_slice(&reply[len..]);
        Ok(out)
    }

    /// Takes what comes after the chain has moved from the digest before.
    fn take_check(&mut self, stage: Stage, before: &Digest, reply: &[u8]) -> Result<(), Abort> {
        if stage == Stage::Notes {
            let prover = Prover::new(&self.plan, &self.points, self.me, &self.view, self.without);
            self.prover = Some(Box::new(prover));
        } else if stage == Stage::Blind {
            self.last = self.shown(stage, reply)?;
            self.note.copy_from_slice(&before[..32]);
        } else if let Stage::Level(l) = stage {
            let sums = self.shown(stage, reply)?;
            if let Some(prover) = &mut self.prover {
                prover.take_level(&self.plan, &self.points, l, &sums, &self.view)?;
            }
        }
        Ok(())
    }

    fn list_name(&self, stage: Stage) -> Digest {
        let mut view = self.view;
        if stage == Stage::Last && self.off(rule::LAST_SUM) {
            view = hash::digest("large-engine/lab", &[&self.note]);
        }
        macs::list_name((stage == Stage::Last) as u8, &view)
    }

    fn end(&mut self, slots: &[Data]) -> Result<(), Abort> {
        let (parts, mut values) = (places::listed(&self.plan, Stage::Last), Vec::new());
        for i in 0..parts.len() {
            values.push(first_slot(parts[i].ring, &slots[i]));
        }
        let good = matches!(&self.prover, Some(prover) if prover.passes(&self.plan, &values, &self.last));
        self.prover = None;
        self.drafts.clear();
        for i in 0..self.points.len() {
            self.points[i].cut();
        }
        if good { Ok(()) } else { Err(Abort::Test) }
    }

    fn take_pools(&mut self, text: &mut Text) -> Result<(), Abort> {
        for pool in 0..self.plan.pools.len() {
            self.take_pool(pool, text)?;
        }
        Ok(())
    }

    fn take_pool(&mut self, pool: usize, text: &mut Text) -> Result<(), Abort> {
        let ((nodes, lanes), part) =
            (places::drawn(&self.plan, pool), supply::parts(self.plan.pools[pool].0)[0]);
        if let (ring, Some(kind), true) = (part.0, part.1, lanes > 0) {
            on_any!(ring, B, self.take_drawn::<B>((kind, pool), (&nodes, lanes), text))
        } else {
            Ok(())
        }
    }

    fn take_drawn<B: Held>(
        &mut self,
        (kind, pool): (supply::Kind, usize),
        (nodes, lanes): (&[usize], usize),
        text: &mut Text,
    ) -> Result<(), Abort> {
        let mut x = gathered::<B>(&self.plan, (nodes, lanes), &self.drafts[pool][0], B::RING.planes());
        self.turns.take((&self.plan.terms, self.me), (kind, pool), text, &mut x)?;
        self.keep(nodes, &x);
        Ok(())
    }

    fn take_chosen(&mut self, text: &mut Text) -> Result<(), Abort> {
        let mut at = 0;
        for i in 0..self.plan.nodes.len() {
            at += self.take_node(i, at, text)?;
        }
        Ok(())
    }

    /// The slices of node i, if it is chosen node number at. It gives the count of nodes that took slices.
    fn take_node(&mut self, i: usize, at: usize, text: &mut Text) -> Result<usize, Abort> {
        if let Op::Chosen(_) = self.plan.nodes[i].op {
            on_ring!(self.plan.nodes[i].ring, B, self.take_sums::<B>(i, at, text))
        } else {
            Ok(0)
        }
    }

    fn take_sums<B: Held>(&mut self, i: usize, at: usize, text: &mut Text) -> Result<usize, Abort> {
        let kind = supply::Kind::Aimed(self.plan.nodes[i].shape);
        let mut x = seen::<B>(&self.drafts[self.plan.pools.len()][at]).clone();
        self.turns.take((&self.plan.terms, self.me), (kind, i), text, &mut x)?;
        self.points[i] = B::hold(x);
        Ok(1)
    }

    /// Cuts a vector into the points of these nodes.
    fn keep<B: Held>(&mut self, nodes: &[usize], x: &Planes<B>) {
        let mut at = 0;
        for i in 0..nodes.len() {
            self.points[nodes[i]] = B::hold(x.part(at, self.plan.nodes[nodes[i]].count));
            at += self.plan.nodes[nodes[i]].count;
        }
    }

    fn draft<B: Held>(&self, words: Words, part: usize, count: usize) -> Planes<B> {
        seen::<B>(&self.drafts[words.pool][part]).part(words.at, count)
    }

    /// Adds the drafts of a class to x, and gives the nodes that take the slices and their shape.
    fn drafts_of<B: Held>(&self, class: &Class, x: &mut Planes<B>) -> (Vec<usize>, Shape) {
        let (mut nodes, mut more, mut shape, mut at) = (Vec::new(), Vec::new(), Shape::Lanes, 0);
        for i in 0..class.steps.len() {
            let step = &self.plan.steps[class.steps[i]];
            let node = &self.plan.nodes[step.out.0];
            nodes.push(step.out.0);
            match step.kind {
                Kind::Gate(words) | Kind::Values(_, words) => x.add_at(at, &self.draft(words, 0, node.count)),
                Kind::Lift { iota, .. } => more.push(iota.0),
            }
            (at, shape) = (at + node.count, node.shape);
        }
        nodes.extend_from_slice(&more);
        (nodes, shape)
    }

    fn take_class<B: Held>(&mut self, class: &Class, shift: usize, text: &mut Text) -> Result<(), Abort> {
        let out = self.plan.steps[class.steps[0]].out;
        let lanes = [class.lanes, 2 * class.lanes, self.plan.nodes[out.0].count][class.kind];
        let mut x = Planes::<B>::new(B::RING.planes(), lanes);
        let (nodes, shape) = self.drafts_of(class, &mut x);
        self.turns.take((&self.plan.terms, self.me), (supply::Kind::Aimed(shape), shift), text, &mut x)?;
        self.keep(&nodes, &x);
        Ok(())
    }

    fn take_places(&mut self, text: &mut Text) -> Result<(), Abort> {
        let classes = places::classes(&self.plan, self.round);
        for k in 0..classes.len() {
            self.take_any(&classes[k], self.round + k, text)?;
        }
        Ok(())
    }

    fn take_any(&mut self, class: &Class, shift: usize, text: &mut Text) -> Result<(), Abort> {
        let ring = self.plan.nodes[self.plan.steps[class.steps[0]].out.0].ring;
        on_any!(ring, B, self.take_class::<B>(class, shift, text))
    }

    fn send_class<B: Held>(&self, class: &Class, pads: &mut [Stream], text: &mut Text) {
        for i in 0..class.steps.len() {
            self.send_step::<B>(&self.plan.steps[class.steps[i]], pads, text);
        }
    }

    fn send_step<B: Held>(&self, step: &Step, pads: &mut [Stream], text: &mut Text) {
        match step.kind {
            Kind::Gate(words) => self.send_gate::<B>(step, words, pads, text),
            Kind::Lift { m, rho, formed, words, zero, .. } => {
                let rho = seen::<B>(&self.points[rho.0]);
                self.send_form(step, rho, (formed, words, zero.is_some()), pads, text);
                self.send_square(rho, (m, step.count, zero), pads, text);
            }
            Kind::Values(to, words) if to == To::Packed || to.wide() => {
                self.send_seated::<B>(step, (to, words), pads, text)
            }
            Kind::Values(to, words) => self.send_values::<B>(step, (to, words), pads, text),
        }
    }

    fn send_gate<B: Held>(&self, step: &Step, words: Words, pads: &mut [Stream], text: &mut Text) {
        let mut x = places::form::<B>(&self.points, &step.form, step.count);
        x.add_scaled(&self.draft(words, !self.plan.values as usize, step.count), B::neg(1));
        if self.plan.values {
            self.values(&x, B::RING.bits(), pads, text);
        } else {
            text.put_all(&x, B::RING.bits());
        }
    }

    /// The form of a lift, if it has one, under its cover or by values.
    fn send_form<B: Held>(
        &self,
        step: &Step,
        rho: &Planes<B>,
        (formed, words, covered): (bool, Words, bool),
        pads: &mut [Stream],
        text: &mut Text,
    ) {
        if !formed {
            return;
        }
        let mut x = places::form::<Bit>(&self.points, &step.form, step.count);
        if covered {
            x.add_scaled(&self.draft(words, 1, step.count), 1);
            text.put_all(&x, 1);
        } else {
            x.add_scaled(&supply::parity(rho), 1);
            self.values(&x, 1, pads, text);
        }
    }

    fn send_square<B: Held>(
        &self,
        rho: &Planes<B>,
        (m, count, zero): (usize, usize, Option<Words>),
        pads: &mut [Stream],
        text: &mut Text,
    ) {
        let mut x = rho.clone();
        points::add_product(&mut x, rho, rho);
        if let Some(zero) = zero {
            x.add_scaled(&self.draft(zero, 0, count), B::neg(1));
            text.put_all(&x, m);
        } else {
            self.values(&x, m, pads, text);
        }
    }

    /// The masks of a place that keeps values in their slots, in the ring of the place.
    fn masks(&self, step: &Step, (to, words): (To, Words)) -> Data {
        let node = &self.plan.nodes[step.out.0];
        let drafts = on_any!(node.ring, W, W::hold(self.draft::<W>(words, 0, node.count)));
        if to.wide() { places::image(&drafts) } else { drafts }
    }

    fn send_seated<B: Held>(
        &self,
        step: &Step,
        (to, words): (To, Words),
        pads: &mut [Stream],
        text: &mut Text,
    ) {
        let (terms, weights) = (&self.plan.terms, supply::weights::<B>(&self.plan.terms, self.me));
        let mut read = supply::reader::<B>(terms, &weights);
        read.keep(places::sent(&self.plan, step));
        let mut x = read.times(&places::form::<B>(&self.points, &step.form, step.count));
        let masks = self.masks(step, (to, words));
        let masks = places::seats::<B>(terms, to, &weights).times(seen::<B>(&masks));
        for i in 0..x.planes * x.count {
            let (v, t) = (i / x.count, i % x.count);
            let (plane, wire) = places::seat(to, x.count, v, t);
            B::put(x.plane_mut(v), t, B::neg(B::get(masks.plane(plane), wire)));
        }
        macs::add_pads(self.me, pads, &mut x);
        text.put_all(&x, B::RING.bits());
    }

    fn send_values<B: Held>(
        &self,
        step: &Step,
        (to, words): (To, Words),
        pads: &mut [Stream],
        text: &mut Text,
    ) {
        let terms = &self.plan.terms;
        let mut read = supply::reader::<B>(terms, &supply::weights::<B>(terms, self.me));
        read.keep(places::sent(&self.plan, step));
        let mut x = read.times(&places::form::<B>(&self.points, &step.form, step.count));
        read = supply::reader::<B>(terms, &supply::weights::<B>(terms, self.me));
        read.keep(places::held(step));
        let mut masks = read.times(&self.draft::<B>(words, 0, self.plan.nodes[step.out.0].count));
        places::carry(to, &mut x, &mut masks, false, B::neg(1));
        macs::add_pads(self.me, pads, &mut x);
        text.put_all(&x, B::RING.bits());
    }

    /// Appends the own terms of all values of these points, under pads.
    fn values<B: Base>(&self, x: &Planes<B>, bits: usize, pads: &mut [Stream], text: &mut Text) {
        let terms = &self.plan.terms;
        let mut x = supply::reader::<B>(terms, &supply::weights::<B>(terms, self.me)).times(x);
        macs::add_pads(self.me, pads, &mut x);
        text.put_all(&x, bits);
    }

    /// Appends values of the check under pads.
    fn padded(&self, keys: &Keys, mut x: Vec<Data>, text: &mut Text) {
        let mut pads = macs::pads(keys, self.round, &self.view);
        for i in 0..x.len() {
            pad(self.me, &mut pads, &mut x[i]);
        }
        macs::put(text, &x);
    }

    fn send(&mut self, keys: &Keys, fresh: &[u8; 32]) -> Option<Vec<u8>> {
        let (stage, mut out, mut text) = (places::stage(&self.plan, self.round), Vec::new(), Text::default());
        if stage == Stage::Over {
            return None;
        }
        self.send_macs(keys, stage, &mut out);
        self.send_places(keys, stage, &mut text);
        self.send_note(stage, fresh, &mut out);
        self.send_check(keys, stage, &mut out, &mut text);
        text.end(&mut out);
        Some(out)
    }

    fn send_macs(&self, keys: &Keys, stage: Stage, out: &mut Vec<u8>) {
        if self.round == 2 || stage == Stage::Echo {
            let kind = if self.round == 2 { macs::FIRST } else { macs::SECOND };
            macs::put_macs(keys, kind, &self.view, out, self.without);
        }
    }

    /// The pads of a round with places by values, or none.
    fn pads(&self, keys: &Keys, classes: &[Class]) -> Vec<Stream> {
        if self.plan.values || (!classes.is_empty() && classes[classes.len() - 1].kind == 2) {
            macs::pads(keys, self.round, &self.view)
        } else {
            Vec::new()
        }
    }

    fn send_places(&self, keys: &Keys, stage: Stage, text: &mut Text) {
        if stage == Stage::Places {
            let classes = places::classes(&self.plan, self.round);
            let mut pads = self.pads(keys, &classes);
            for k in 0..classes.len() {
                self.send_any(&classes[k], &mut pads, text);
            }
        }
    }

    fn send_any(&self, class: &Class, pads: &mut [Stream], text: &mut Text) {
        on_ring!(class.ring, B, self.send_class::<B>(class, pads, text))
    }

    fn send_note(&mut self, stage: Stage, fresh: &[u8; 32], out: &mut Vec<u8>) {
        if stage == Stage::Notes {
            let number = self.plan.terms.number(self.me) as u8;
            self.note =
                ct::open(hash::short(fresh, "large-engine/note", &[&self.view, &[number], &self.keys]));
            out.extend_from_slice(&self.note);
        }
    }

    fn send_check(&mut self, keys: &Keys, stage: Stage, out: &mut Vec<u8>, text: &mut Text) {
        if let Some(mut prover) = self.prover.take() {
            self.prove(keys, stage, &mut prover, out, text);
            self.prover = Some(prover);
        }
    }

    fn prove(&mut self, keys: &Keys, stage: Stage, prover: &mut Prover, out: &mut Vec<u8>, text: &mut Text) {
        match stage {
            Stage::Level(l) => self.padded(keys, prover.level(&self.plan, &self.points, l), text),
            Stage::Blind => self.padded(keys, prover.blind(&self.plan, &self.points, &self.last), text),
            Stage::Form => {
                self.listed = prover.form(&self.plan, &self.points, &self.view);
                *out = list::send(keys, &self.list_name(stage), &self.listed, self.without);
                self.open(&self.plan.tests, &prover.open(&self.plan), text);
            }
            Stage::Last => {
                self.listed.clear();
                for i in 0..self.plan.tests.len() {
                    if let Some(rows) = &self.plan.tests[i].rows {
                        self.listed.push(self.points[rows.last.0].clone());
                    }
                }
                *out = list::send(keys, &self.list_name(stage), &self.listed, self.without);
            }
            _ => {}
        }
    }

    /// Appends each Y less its cover.
    fn open(&self, tests: &[Test], y: &[Data], text: &mut Text) {
        let mut at = 0;
        for i in 0..tests.len() {
            if let Some(rows) = &tests[i].rows {
                self.open_any(tests[i].ring, &y[at], rows.cover, text);
                at += 1;
            }
        }
    }

    fn open_any(&self, ring: Ring, y: &Data, cover: Words, text: &mut Text) {
        on_ring!(ring, B, {
            let mut x = seen::<B>(y).clone();
            x.add_scaled(&self.draft(cover, 0, ring.degree()), B::neg(1));
            text.put_all(&x, ring.bits());
        })
    }

    /// The points of a wire, after a pass. Words hold the 17 or 104 digits of their ring, and zeros above them. Order
    /// for a number that names no vector, rho or rho_1 of a lift, or a wire of the check.
    pub fn output(&self, w: Wire) -> Result<&Data, Abort> {
        if self.passed() && self.plan.open(w) { Ok(&self.points[w.0]) } else { Err(Abort::Order) }
    }

    /// The points of a wire at any time, as a cheater reads its own.
    #[cfg(feature = "lab")]
    pub fn peek(&self, w: Wire) -> &Data {
        &self.points[w.0]
    }

    /// The last digest. Order before a pass.
    pub fn digest(&self) -> Result<Digest, Abort> {
        if self.passed() { Ok(self.view) } else { Err(Abort::Order) }
    }

    fn passed(&self) -> bool {
        !self.stopped && places::stage(&self.plan, self.round) == Stage::Over
    }
}

#[cfg(all(test, feature = "lab"))]
mod tests {
    use super::*;
    use crate::program::{Form, Program};

    /// One changed pair key changes the own stream, on the same fresh bytes.
    #[test]
    fn the_own_stream_reads_all_pair_keys() {
        let t = Terms::new(5, 1, 2);
        let (mut p, keys) = (Program::new(&t), crate::keys::deal(&t, &[1; 64]).swap_remove(2));
        let x = p.source(Ring::Bit, Shape::Lanes, 1);
        p.keep(Form { products: vec![(x, x)], ..Form::default() });
        let plan = p.finish().unwrap();
        let own = |at: usize| {
            let (mut other, mut out) = (keys.clone(), [0; 16]);
            other.pairs[at][31] ^= (at != 2) as u8;
            streams(&other, &plan, &[5; 64], (&[3; 32], &stored(&other))).to[2].squeeze(&mut out);
            out
        };
        assert!([0, 1, 3, 4].iter().all(|at| own(*at) != own(2)));
    }
}
