//! The coordinator's side of a batch.
use crate::Abort;
use crate::base;
use crate::base::Base;
use crate::base::Bit;
use crate::base::Data;
use crate::base::Held;
use crate::base::Matrix;
use crate::base::Planes;
use crate::base::Ring;
use crate::base::on_any;
use crate::base::on_ring;
use crate::base::seen;
use crate::hash::Digest;
use crate::huge;
use crate::keys::Request;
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
use crate::program::To;
use crate::program::Words;
use crate::rule;
use crate::run::gathered;
use crate::supply;
use crate::supply::Fits;
use crate::supply::Merge;
use crate::text::Text;

/// The state between two rounds. A refusal stops it, unless it has ended or the count of messages is wrong.
pub struct Relay {
    plan: Plan,
    view: Digest,
    /// The rounds that it has taken, a refused one too.
    round: usize,
    /// The corrections of each part of each pool.
    held: Vec<Vec<Data>>,
    fits: Fits,
    /// For each ring the map from all points to the values in the slots.
    readers: Vec<Matrix>,
    stopped: bool,
    without: u64,
    /// What a lying coordinator does to values before it hands them on.
    #[cfg(feature = "lab")]
    pub lie: Option<Lie>,
}

/// A change of the values that the places of a class give, by round and number of the class. A lift gives its roots and
/// then each iota. In round 1 it gives the shift of a chosen vector.
#[cfg(feature = "lab")]
pub type Lie = Box<dyn FnMut(usize, usize, &mut Data) + Send>;

/// The root of y^2 + y = theta modulo 2^m with this parity.
fn root(theta: u64, parity: u64, m: usize) -> u64 {
    let mut y = parity;
    for i in 1..m {
        y |= y.wrapping_mul(y).wrapping_add(y).wrapping_sub(theta) & 1 << i;
    }
    y
}

fn reader(terms: &Terms, ring: Ring) -> Matrix {
    on_ring!(ring, B, supply::reader::<B>(terms, &supply::all_weights::<B>(terms)))
}

/// What follows the first head bytes of each message, to read.
fn tails(messages: &[Vec<u8>], head: usize) -> Result<Vec<Text>, Abort> {
    let mut out = Vec::with_capacity(messages.len());
    for j in 0..messages.len() {
        if messages[j].len() < head {
            return Err(Abort::Malformed);
        }
        out.push(Text::of(&messages[j][head..]));
    }
    Ok(out)
}

fn all_done(texts: &[Text]) -> Result<(), Abort> {
    for j in 0..texts.len() {
        texts[j].done()?;
    }
    Ok(())
}

/// Reads the lists of all dealers.
fn take_lists<B: Held>(terms: &Terms, merge: &mut Merge<B>, texts: &mut [Text]) -> Result<(), Abort> {
    for p in 0..terms.n {
        merge.take(terms, p, &mut texts[p])?;
    }
    Ok(())
}

/// Adds the lists of all dealers for chosen node i.
fn take_chosen<B: Base>(plan: &Plan, i: usize, texts: &mut [Text], x: &mut Planes<B>) -> Result<(), Abort> {
    for p in 0..plan.terms.n {
        supply::chosen(&plan.terms, (p, &places::dealt_by(plan, i, p)), &mut texts[p], x)?;
    }
    Ok(())
}

fn add_parity<B: Base>(cover: &mut Data, shifts: &Planes<B>) {
    if let Data::Bit(cover) = cover {
        cover.add_scaled(&supply::parity(shifts), 1);
    }
}

/// Adds the parities of shifts to the cover of a lift, and drops the first part if it is spent.
fn settle<B: Base>(held: &mut [Data], shifts: &Planes<B>, spent: bool) {
    for k in 1..held.len() {
        add_parity(&mut held[k], shifts);
    }
    if spent {
        held[0] = Data::None;
    }
}

/// The roots and then each iota, from squares and parities, with the digits of each lane.
fn roots<B: Base>(theta: &Planes<B>, e: &Planes<Bit>, sizes: &[usize]) -> Planes<B> {
    let lanes = theta.count;
    let mut out = Planes::<B>::new(theta.planes, 2 * lanes);
    for v in 0..theta.planes {
        for i in 0..lanes {
            let y = root(B::get(theta.plane(v), i), Bit::get(e.plane(v), i), sizes[i]);
            B::put(out.plane_mut(v), i, y);
            B::put(out.plane_mut(v), lanes + i, base::odd_inverse(!y.wrapping_mul(2)));
        }
    }
    out
}

/// The map from all points to what a place keeps in the slots: whole elements under wide masks, or else plain values.
fn seat_reader<W: Base>(terms: &Terms, to: To) -> Matrix {
    if !to.wide() {
        return places::seats::<W>(terms, to, &supply::all_weights::<W>(terms));
    }
    let (mut nodes, mut slots) = (Vec::with_capacity(terms.n), Vec::new());
    for j in 0..terms.n {
        nodes.push(terms.point::<W>(j));
    }
    for s in 0..if to == To::Level { 1 } else { terms.slots } {
        slots.push(terms.slot::<W>(s));
    }
    points::map::<W>(&nodes, &slots)
}

/// From the traces in each slot to the elements, under wide masks.
fn from_traces<W: Base>(x: &mut Planes<W>, wide: bool) {
    for s in 0..x.planes / 8 * wide as usize {
        let (elements, len) = (huge::duals().times(&x.rows(8 * s, 8)), 8 * x.words());
        x.data[s * len..(s + 1) * len].copy_from_slice(&elements.data);
    }
}

/// What the lifts of a class have sent: points by elements, and values.
struct Sent<B: Base> {
    bits: Planes<Bit>,
    squares: Planes<B>,
    e: Planes<Bit>,
    theta: Planes<B>,
    sizes: Vec<usize>,
}

impl Relay {
    /// On a plan and the request that names the batch.
    pub fn new(plan: Plan, request: &Request) -> Result<Relay, Abort> {
        if request.salts.len() != plan.terms.n {
            return Err(Abort::Order);
        }
        let mut readers = Vec::with_capacity(base::RINGS.len());
        for r in 0..base::RINGS.len() {
            readers.push(reader(&plan.terms, base::RINGS[r]));
        }
        Ok(Relay {
            view: request.name(&plan),
            plan,
            round: 0,
            held: Vec::new(),
            fits: Fits::default(),
            readers,
            stopped: false,
            without: 0,
            #[cfg(feature = "lab")]
            lie: None,
        })
    }

    /// Leaves out the rules that the parties leave out.
    #[cfg(feature = "lab")]
    pub fn without(mut self, rules: u64) -> Relay {
        self.without = rules;
        self
    }

    /// The replies to the messages of all holders, one for each.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if self.stopped || self.ended() || messages.len() != self.plan.terms.n {
            return Err(Abort::Order);
        }
        self.round += 1;
        let out = self.answer(messages);
        self.stopped = out.is_err();
        if self.stopped || self.ended() {
            self.held.clear();
        }
        out
    }

    /// The starts of the replies, and the bytes of a message that they answer.
    fn heads(&self, stage: Stage, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, usize), Abort> {
        let n = self.plan.terms.n;
        if self.round <= 2 || stage == Stage::Echo {
            Ok((macs::sums(messages)?, 32 * (n - 1)))
        } else if stage == Stage::Form || stage == Stage::Last {
            let (parts, mut lists) = (places::listed(&self.plan, stage), Vec::with_capacity(n));
            let head = list::bytes(&self.plan.terms, &parts).0;
            for j in 0..n {
                lists.push(messages[j][..head.min(messages[j].len())].to_vec());
            }
            Ok((list::relay(&self.plan.terms, &parts, &lists)?.0, head))
        } else {
            Ok((vec![Vec::new(); n], 32 * (stage == Stage::Notes) as usize))
        }
    }

    /// Reads the texts, and writes the slices for each holder and what all are shown.
    fn read(
        &mut self,
        stage: Stage,
        texts: &mut [Text],
        replies: &mut [Text],
        shown: &mut Text,
    ) -> Result<(), Abort> {
        if stage == Stage::Deal {
            self.pools(texts, replies)?;
            self.chosen(texts, replies)
        } else if stage == Stage::Places {
            self.places(texts, replies)
        } else {
            self.check(stage, texts, shown)
        }
    }

    fn answer(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (r, n, stage) = (self.round, self.plan.terms.n, places::stage(&self.plan, self.round));
        let ((mut out, head), mut public) = (self.heads(stage, messages)?, Vec::new());
        if stage == Stage::Form || stage == Stage::Last {
            public.extend_from_slice(&out[0][..out[0].len() - 32]);
        }
        let (mut texts, mut replies, mut shown) =
            (tails(messages, head)?, Vec::with_capacity(n), Text::default());
        for _ in 0..n {
            replies.push(Text::default());
        }
        self.read(stage, &mut texts, &mut replies, &mut shown)?;
        let mut tail = Vec::new();
        shown.end(&mut tail);
        all_done(&texts)?;
        for j in 0..if stage == Stage::Notes { n } else { 0 } {
            tail.extend_from_slice(&messages[j]);
        }
        for j in 0..n {
            core::mem::take(&mut replies[j]).end(&mut out[j]);
            out[j].extend_from_slice(&tail);
        }
        if stage != Stage::Notes || !rule::off(self.without, rule::NOTES) {
            public.extend_from_slice(&tail);
        }
        if stage != Stage::Last {
            self.view = macs::chain(r, &self.view, &public);
        }
        Ok(out)
    }

    fn pools(&mut self, texts: &mut [Text], replies: &mut [Text]) -> Result<(), Abort> {
        for pool in 0..self.plan.pools.len() {
            self.pool(pool, texts, replies)?;
        }
        Ok(())
    }

    fn pool(&mut self, pool: usize, texts: &mut [Text], replies: &mut [Text]) -> Result<(), Abort> {
        let ((code, count), mut held) = (self.plan.pools[pool], Vec::new());
        let (parts, first) =
            (supply::parts(code), supply::first(&self.plan.terms, &self.view, &self.plan.pools, pool));
        self.merge_all((count, first), &parts, texts, &mut held)?;
        self.hand_pool(pool, parts[0], &mut held, replies);
        self.held.push(held);
        Ok(())
    }

    fn merge_all(
        &self,
        pool: (usize, usize),
        parts: &[(Ring, Option<supply::Kind>)],
        texts: &mut [Text],
        held: &mut Vec<Data>,
    ) -> Result<(), Abort> {
        for k in 0..parts.len() {
            held.push(self.merge_any(parts[k], pool, texts)?);
        }
        Ok(())
    }

    fn merge_any(
        &self,
        part: (Ring, Option<supply::Kind>),
        pool: (usize, usize),
        texts: &mut [Text],
    ) -> Result<Data, Abort> {
        if let (ring, Some(kind)) = part {
            on_any!(ring, B, self.merge::<B>(kind, pool, texts))
        } else {
            Ok(Data::None)
        }
    }

    /// The corrections of one part of a pool with this count and first dealer.
    fn merge<B: Held>(
        &self,
        kind: supply::Kind,
        pool: (usize, usize),
        texts: &mut [Text],
    ) -> Result<Data, Abort> {
        let mut merge = Merge::<B>::new(&self.plan.terms, kind, pool, self.plan.groups);
        take_lists(&self.plan.terms, &mut merge, texts)?;
        Ok(merge.end(&self.plan.terms, self.without))
    }

    fn hand_pool(
        &mut self,
        pool: usize,
        part: (Ring, Option<supply::Kind>),
        held: &mut [Data],
        replies: &mut [Text],
    ) {
        let (nodes, lanes) = places::drawn(&self.plan, pool);
        if let ((ring, Some(kind)), true) = (part, lanes > 0) {
            on_any!(ring, B, self.hand_drawn::<B>((kind, pool), (&nodes, lanes), held, replies))
        }
    }

    /// The slices of the drawn wires of a pool.
    fn hand_drawn<B: Held>(
        &mut self,
        (kind, pool): (supply::Kind, usize),
        (nodes, lanes): (&[usize], usize),
        held: &mut [Data],
        replies: &mut [Text],
    ) {
        let terms = &self.plan.terms;
        let x = gathered::<B>(&self.plan, (nodes, lanes), &held[0], terms.n * B::RING.planes());
        let shifts = supply::hand(terms, &mut self.fits, (kind, lanes, pool), (Some(&x), None), replies);
        settle(held, &shifts, lanes == self.plan.pools[pool].1);
    }

    fn chosen(&mut self, texts: &mut [Text], replies: &mut [Text]) -> Result<(), Abort> {
        for i in 0..self.plan.nodes.len() {
            self.chosen_any(i, texts, replies)?;
        }
        Ok(())
    }

    fn chosen_any(&mut self, i: usize, texts: &mut [Text], replies: &mut [Text]) -> Result<(), Abort> {
        if let Op::Chosen(_) = self.plan.nodes[i].op {
            on_ring!(self.plan.nodes[i].ring, B, self.hand_chosen::<B>(i, texts, replies))
        } else {
            Ok(())
        }
    }

    /// The slices of chosen node i.
    fn hand_chosen<B: Held>(
        &mut self,
        i: usize,
        texts: &mut [Text],
        replies: &mut [Text],
    ) -> Result<(), Abort> {
        let (terms, shape, count) = (&self.plan.terms, self.plan.nodes[i].shape, self.plan.nodes[i].count);
        let mut x = Planes::<B>::new(terms.n * B::RING.planes(), count);
        take_chosen(&self.plan, i, texts, &mut x)?;
        let what = (supply::Kind::Aimed(shape), count, i);
        #[cfg(feature = "lab")]
        if let Some(lie) = &mut self.lie {
            let values = if shape == Shape::Equal { 1 } else { terms.values(B::RING) };
            let mut shift = B::hold(Planes::new(values, count));
            lie(1, i, &mut shift);
            supply::hand(terms, &mut self.fits, what, (Some(&x), Some(seen::<B>(&shift))), replies);
            return Ok(());
        }
        supply::hand(terms, &mut self.fits, what, (Some(&x), None), replies);
        Ok(())
    }

    fn places(&mut self, texts: &mut [Text], replies: &mut [Text]) -> Result<(), Abort> {
        let classes = places::classes(&self.plan, self.round);
        for k in 0..classes.len() {
            self.class_any(&classes[k], k, texts, replies)?;
        }
        Ok(())
    }

    fn class_any(
        &mut self,
        class: &Class,
        k: usize,
        texts: &mut [Text],
        replies: &mut [Text],
    ) -> Result<(), Abort> {
        on_ring!(class.ring, B, self.class::<B>(class, k, texts, replies))
    }

    fn part<B: Held>(&self, words: Words, part: usize, count: usize) -> Planes<B> {
        seen::<B>(&self.held[words.pool][part]).part(words.at, count)
    }

    /// Adds the points of all senders for count lanes to those of x from lane at on.
    fn points<B: Base>(
        texts: &mut [Text],
        x: &mut Planes<B>,
        (at, count): (usize, usize),
        bits: usize,
    ) -> Result<(), Abort> {
        let w = B::RING.planes();
        for k in 0..x.planes {
            texts[k / w].take::<B>(x.plane_mut(k), at, count, bits)?;
        }
        Ok(())
    }

    /// Adds the terms of all holders for count lanes from lane at on.
    fn values<B: Base>(
        texts: &mut [Text],
        sum: &mut Planes<B>,
        (at, count): (usize, usize),
        bits: usize,
    ) -> Result<(), Abort> {
        for i in 0..texts.len() * sum.planes {
            let v = i % sum.planes;
            texts[i / sum.planes].take::<B>(sum.plane_mut(v), at, count, bits)?;
        }
        Ok(())
    }

    /// The roots and then each iota.
    fn lifts<B: Held>(&self, class: &Class, texts: &mut [Text]) -> Result<Planes<B>, Abort> {
        let (lanes, values) = (class.lanes, self.plan.terms.values(B::RING));
        let columns = 8 * self.plan.terms.n * !self.plan.values as usize;
        let (bits, squares) = (Planes::new(columns, lanes), Planes::new(columns, lanes));
        let (e, theta) = (Planes::new(values, lanes), Planes::new(values, lanes));
        let mut sent = Sent::<B> { bits, squares, e, theta, sizes: Vec::with_capacity(lanes) };
        self.take_lifts(class, texts, &mut sent)?;
        if !self.plan.values {
            self.readers[Ring::Bit as usize].apply(&sent.bits, &mut sent.e);
            self.readers[B::RING as usize].apply(&sent.squares, &mut sent.theta);
        }
        Ok(roots(&sent.theta, &sent.e, &sent.sizes))
    }

    fn take_lifts<B: Held>(
        &self,
        class: &Class,
        texts: &mut [Text],
        sent: &mut Sent<B>,
    ) -> Result<(), Abort> {
        for i in 0..class.steps.len() {
            self.take_lift(&self.plan.steps[class.steps[i]], texts, sent)?;
        }
        Ok(())
    }

    fn take_lift<B: Held>(&self, step: &Step, texts: &mut [Text], sent: &mut Sent<B>) -> Result<(), Abort> {
        if let Kind::Lift { m, formed, words, zero, .. } = step.kind {
            let lanes = (sent.sizes.len(), step.count);
            self.take_form((formed, words, zero.is_some()), lanes, texts, sent)?;
            self.take_square((m, zero), lanes, texts, sent)?;
            sent.sizes.resize(lanes.0 + lanes.1, m);
        }
        Ok(())
    }

    /// The form of a lift, if it has one, under its cover or by values.
    fn take_form<B: Held>(
        &self,
        (formed, words, covered): (bool, Words, bool),
        lanes: (usize, usize),
        texts: &mut [Text],
        sent: &mut Sent<B>,
    ) -> Result<(), Abort> {
        if !formed {
            Ok(())
        } else if covered {
            Relay::points(texts, &mut sent.bits, lanes, 1)?;
            sent.e.add_at(lanes.0, &self.part(words, 1, lanes.1));
            Ok(())
        } else {
            Relay::values(texts, &mut sent.e, lanes, 1)
        }
    }

    fn take_square<B: Held>(
        &self,
        (m, zero): (usize, Option<Words>),
        lanes: (usize, usize),
        texts: &mut [Text],
        sent: &mut Sent<B>,
    ) -> Result<(), Abort> {
        if let Some(zero) = zero {
            Relay::points(texts, &mut sent.squares, lanes, m)?;
            sent.theta.add_at(lanes.0, &self.part(zero, 0, lanes.1));
            Ok(())
        } else {
            Relay::values(texts, &mut sent.theta, lanes, m)
        }
    }

    fn seated_any<B: Held>(
        &mut self,
        (to, words, out): (To, Words, usize),
        sum: &Planes<B>,
        k: usize,
        replies: &mut [Text],
    ) {
        let node = self.plan.nodes[out].clone();
        on_any!(node.ring, W, self.seated::<B, W>((to, words, &node), sum, k, replies))
    }

    /// The slices of a place that keeps values in their slots, on wires over W.
    fn seated<B: Held, W: Held>(
        &mut self,
        (to, words, node): (To, Words, &Node),
        sum: &Planes<B>,
        k: usize,
        replies: &mut [Text],
    ) {
        let (x, read) = (self.part::<W>(words, 0, node.count), seat_reader::<W>(&self.plan.terms, to));
        let (mut out, mut more) = (read.times(&x), Planes::<W>::new(read.rows, node.count));
        for i in 0..sum.planes * sum.count {
            let (v, t) = (i / sum.count, i % sum.count);
            let (plane, wire) = places::seat(to, sum.count, v, t);
            W::put(more.plane_mut(plane), wire, B::get(sum.plane(v), t) & base::mask(B::RING.bits()));
        }
        from_traces(&mut more, to.wide());
        out.add_scaled(&more, 1);
        self.hand((node.shape, k), Some(&x), out, replies);
    }

    /// The slices of the new wires of class number k, from their corrections and values.
    fn hand<B: Held>(
        &mut self,
        (shape, k): (Shape, usize),
        held: Option<&Planes<B>>,
        values: Planes<B>,
        replies: &mut [Text],
    ) {
        #[allow(unused_mut)]
        let mut values = B::hold(values);
        #[cfg(feature = "lab")]
        if let Some(lie) = &mut self.lie {
            lie(self.round, k, &mut values);
        }
        let values = seen::<B>(&values);
        let what = (supply::Kind::Aimed(shape), values.count, self.round + k);
        supply::hand(&self.plan.terms, &mut self.fits, what, (held, Some(values)), replies);
    }

    fn class<B: Held>(
        &mut self,
        class: &Class,
        k: usize,
        texts: &mut [Text],
        replies: &mut [Text],
    ) -> Result<(), Abort> {
        if let Kind::Values(to, words) = self.plan.steps[class.steps[0]].kind {
            self.by_values::<B>((class.steps[0], to, words), k, texts, replies)
        } else if class.kind == 1 {
            let values = self.lifts::<B>(class, texts)?;
            self.hand((Shape::Lanes, k), None, values, replies);
            Ok(())
        } else {
            self.gates::<B>(class, k, texts, replies)
        }
    }

    fn by_values<B: Held>(
        &mut self,
        (i, to, words): (usize, To, Words),
        k: usize,
        texts: &mut [Text],
        replies: &mut [Text],
    ) -> Result<(), Abort> {
        let step = &self.plan.steps[i];
        let mut sum = Planes::<B>::new(places::sent(&self.plan, step), step.count);
        Relay::values(texts, &mut sum, (0, step.count), B::RING.bits())?;
        if to == To::Packed || to.wide() {
            let out = step.out.0;
            self.seated_any((to, words, out), &sum, k, replies);
            return Ok(());
        }
        let (node, mut first) = (&self.plan.nodes[step.out.0], self.readers[B::RING as usize].clone());
        let (x, shape) = (self.part::<B>(words, 0, node.count), node.shape);
        first.keep(places::held(step));
        let mut out = first.times(&x);
        places::carry(to, &mut sum, &mut out, true, 1);
        self.hand((shape, k), Some(&x), out, replies);
        Ok(())
    }

    fn gates<B: Held>(
        &mut self,
        class: &Class,
        k: usize,
        texts: &mut [Text],
        replies: &mut [Text],
    ) -> Result<(), Abort> {
        let read = &self.readers[B::RING as usize];
        let (mut x, mut sum) =
            (Planes::<B>::new(read.cols, class.lanes), Planes::new(read.rows, class.lanes));
        if self.plan.values {
            self.take_gates(class, texts, &mut sum, &mut x)?;
            read.apply(&x, &mut sum);
        } else {
            let mut sent = x.clone();
            self.take_gates(class, texts, &mut sent, &mut x)?;
            read.apply(&sent, &mut sum);
        }
        self.hand((Shape::Lanes, k), Some(&x), sum, replies);
        Ok(())
    }

    /// Adds what the gates of a class have sent, values or points, and gathers their corrections in x.
    fn take_gates<B: Held>(
        &self,
        class: &Class,
        texts: &mut [Text],
        sent: &mut Planes<B>,
        x: &mut Planes<B>,
    ) -> Result<(), Abort> {
        let mut at = 0;
        for i in 0..class.steps.len() {
            let step = &self.plan.steps[class.steps[i]];
            self.take_gate(step, at, texts, sent, x)?;
            at += step.count;
        }
        Ok(())
    }

    fn take_gate<B: Held>(
        &self,
        step: &Step,
        at: usize,
        texts: &mut [Text],
        sent: &mut Planes<B>,
        x: &mut Planes<B>,
    ) -> Result<(), Abort> {
        if let Kind::Gate(words) = step.kind {
            if self.plan.values {
                Relay::values(texts, sent, (at, step.count), B::RING.bits())?;
            } else {
                Relay::points(texts, sent, (at, step.count), B::RING.bits())?;
            }
            supply::gather(x, at, &self.held[words.pool][0], words.at, step.count);
        }
        Ok(())
    }

    /// The sums of a level or of Blind, or the slots of Open.
    fn check(&self, stage: Stage, texts: &mut [Text], out: &mut Text) -> Result<(), Abort> {
        let (sizes, mut covers) = (places::shown(&self.plan, stage), Vec::new());
        for i in 0..self.plan.tests.len() {
            if let Some(rows) = &self.plan.tests[i].rows {
                covers.push(rows.cover);
            }
        }
        self.show_all(stage, (&sizes, &covers), texts, out)
    }

    fn show_all(
        &self,
        stage: Stage,
        (sizes, covers): (&[(Ring, usize, usize)], &[Words]),
        texts: &mut [Text],
        out: &mut Text,
    ) -> Result<(), Abort> {
        for i in 0..sizes.len() {
            self.show_any(stage, (sizes[i], covers[i]), texts, out)?;
        }
        Ok(())
    }

    fn show_any(
        &self,
        stage: Stage,
        ((ring, planes, count), cover): ((Ring, usize, usize), Words),
        texts: &mut [Text],
        out: &mut Text,
    ) -> Result<(), Abort> {
        on_ring!(ring, B, self.show::<B>(stage, (planes, count), cover, texts, out))
    }

    fn show<B: Held>(
        &self,
        stage: Stage,
        (planes, count): (usize, usize),
        cover: Words,
        texts: &mut [Text],
        out: &mut Text,
    ) -> Result<(), Abort> {
        let (terms, bits) = (&self.plan.terms, B::RING.bits());
        if stage == Stage::Form {
            let mut sent = Planes::<B>::new(terms.n * B::RING.planes(), count);
            Relay::points(texts, &mut sent, (0, count), bits)?;
            let mut sum = self.part(cover, 0, count);
            points::expand::<B>(&supply::all_weights::<B>(terms), terms.n).apply(&sent, &mut sum);
            out.put_all(&sum, bits);
        } else {
            let mut sum = Planes::<B>::new(planes, count);
            Relay::values(texts, &mut sum, (0, count), bits)?;
            out.put_all(&sum, bits);
        }
        Ok(())
    }

    /// Whether the last reply has gone out.
    pub fn ended(&self) -> bool {
        !self.stopped && self.round == self.plan.rounds()
    }

    /// The last digest, once it has ended.
    pub fn digest(&self) -> Digest {
        self.view
    }
}
