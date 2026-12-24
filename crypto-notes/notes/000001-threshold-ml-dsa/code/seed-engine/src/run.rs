//! A target's part of a batch. After start it takes the reply to its last message and sends the next one, in turn.
//! Between take and send the caller reads what stands, and gives what the next round needs. Each error stops the run
//! for good, except in a firm batch or run, where some change nothing or keep the points (see run/firm.rs).
use crate::Abort;
use crate::Set;
use crate::bundle;
use crate::check::Claim;
use crate::draw::draw;
use crate::fp;
use crate::fp::P;
use crate::fq;
use crate::fq::F;
use crate::gr;
use crate::hash;
use crate::hash::Digest;
use crate::k::K;
use crate::keys::Keys;
use crate::lam::Lam;
use crate::lanes::LANES;
use crate::large;
use crate::link;
use crate::name::Request;
use crate::name::Salt;
use crate::pads::Pads;
use crate::prime;
use crate::prime::Six;
use crate::program::Cut;
use crate::program::Factors;
use crate::program::Folds;
use crate::program::Kind;
use crate::program::Op;
use crate::program::Picks;
use crate::program::Place;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::SUMS;
use crate::program::Step;
use crate::program::Tie;
use crate::program::Use;
use crate::program::Wire;
use crate::program::members;
use crate::rule;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use crate::terms;
use crate::terms::Part;
use crate::terms::Weight;
use crate::wire;
use mldsa::Q;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use mldsa::ring;
use zeroize::Zeroize;

mod after;
#[cfg(feature = "firm")]
mod dead;
#[cfg(feature = "firm")]
pub mod firm;
mod parts;
#[cfg(feature = "sealed")]
mod sealed;
mod spread;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 256 << 10;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Stage {
    /// Join was sent.
    Joined,
    /// A reply was taken, or a run after the message was opened.
    Ready,
    /// The engine's own values for the next message stand.
    Prepared,
    /// A round was sent.
    Sent,
    /// The Verdict of a batch was sent.
    Verdict,
    Passed,
    Stopped,
}

/// The state of a party in a batch, or in a run after the message (section 11).
pub struct Run {
    pub(crate) plan: Plan,
    pub(crate) me: usize,
    /// The name of the set-up, which the keys of each later step must bear.
    pub(crate) setup: Digest,
    small: Small,
    rid: Digest,
    pub(crate) g: Digest,
    stage: Stage,
    done: usize,
    pub(crate) store: Store,
    pub(crate) link: Option<link::State>,
    claims: Vec<Claim>,
    /// The coins of the last round, while the weights of the rows wait for them.
    coins: Option<Stream>,
    /// The sum that Join expects, and later the message of Verdict that is kept.
    pub(crate) kept: Vec<u8>,
    /// The own lists of the round that was sent.
    lists: Vec<u8>,
    /// By round, the sums of bits that wait, and the points that are dropped once the next message is sent.
    waiting: Vec<Vec<usize>>,
    dropped: Vec<Vec<usize>>,
    /// The wires that the caller gives.
    given: Vec<usize>,
    /// This party's weights over the panels so far.
    panels: Vec<Weight>,
    /// The images of the powers of z in the check ring over 2^n, if the plan has one.
    z: Vec<Lam>,
    /// In a run, the names of the streams, and the claims of checks whose Verdict is due.
    names: Vec<Digest>,
    active: Vec<after::Active>,
    without: u64,
    #[cfg(feature = "firm")]
    pub(crate) firm: Option<Box<firm::State>>,
    #[cfg(feature = "firm")]
    dead: Option<Box<dead::Dead>>,
    /// The print of the keys, and the sum of tags that the next reply must hold.
    #[cfg(feature = "sealed")]
    print: Option<Box<zeroize::Zeroizing<Digest>>>,
    #[cfg(feature = "sealed")]
    sum: Box<zeroize::Zeroizing<hash::Key>>,
    #[cfg(feature = "lab")]
    pub(crate) tested: Vec<Data>,
}

impl Drop for Run {
    fn drop(&mut self) {
        self.kept.zeroize();
        #[cfg(feature = "sealed")]
        self.lists.zeroize();
    }
}

fn nothing(count: usize) -> Vec<Data> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(Data::None);
    }
    out
}

fn raise(last: &mut [usize], w: Wire, to: usize) {
    if last[w.0] < to {
        last[w.0] = to;
    }
}

/// The last round after which the engine reads the points of each wire.
fn last_reads(plan: &Plan) -> Vec<usize> {
    let mut last = vec![0; plan.nodes.len()];
    for i in 0..plan.nodes.len() {
        let reads = terms::operands(&plan.nodes[i].op);
        for k in 0..reads.len() {
            raise(&mut last, reads[k], plan.nodes[i].ready);
        }
        let own = if plan.nodes[i].ring == Ring::Bit && !plan.nodes[i].output {
            plan.nodes[i].ready
        } else {
            usize::MAX
        };
        raise(&mut last, Wire(i), own);
    }
    let folded = plan.weighed + !plan.folds[0].blocks.is_empty() as usize + plan.folds[0].split as usize;
    for i in 0..plan.lines.len() {
        let line = &plan.lines[i];
        for t in 0..line.form.products.len() {
            raise(&mut last, line.form.products[t].0, folded);
            raise(&mut last, line.form.products[t].1, folded);
        }
        if let Some(w) = line.form.linear {
            raise(&mut last, w, plan.weighed);
        }
        if let Some(w) = line.wire {
            raise(&mut last, w, plan.weighed);
        }
        for k in 0..line.parts.len() {
            raise(&mut last, line.parts[k], plan.weighed);
        }
        if let Some(dot) = line.dot {
            raise(&mut last, dot.left.wire, plan.weighed);
            raise(&mut last, dot.right.wire, plan.weighed);
        }
    }
    for i in 0..plan.steps.len() {
        if let Some(w) = plan.steps[i].mask {
            raise(&mut last, w, usize::MAX);
        }
        for k in 0..plan.steps[i].also.len() {
            raise(&mut last, plan.steps[i].also[k].0, usize::MAX);
        }
    }
    if let Some(link) = &plan.link {
        for i in 0..plan.numbers.len() {
            for b in 0..plan.numbers[i].bits.len() {
                raise(&mut last, plan.numbers[i].bits[b].0, link.after + 4);
            }
        }
        for i in 0..link.dealers.len() {
            for k in 0..link.dealers[i].sums.len() {
                raise(&mut last, link.dealers[i].sums[k].nu_bits, link.after + 4);
                raise(&mut last, link.dealers[i].sums[k].quotients, link.after + 4);
            }
        }
    }
    last
}

/// Clears the bits past the last of count lanes in each plane.
fn clear_fill(planes: &mut [u64], count: usize) {
    let words = count.div_ceil(64);
    for c in 0..if count.is_multiple_of(64) { 0 } else { planes.len() / words } {
        planes[(c + 1) * words - 1] &= (1 << (count % 64)) - 1;
    }
}

/// Adds the next pad of a stream to a part, with the sign of the pair.
fn pad(part: &mut Part, s: &mut Stream, add: bool) {
    match part {
        Part::Bytes(x) => {
            let mut pad = vec![0u8; x.len()];
            s.squeeze(&mut pad);
            for i in 0..x.len() {
                x[i] ^= pad[i];
            }
            pad.zeroize();
        }
        Part::Wide(x, n) => {
            let mut pad = vec![0u8; wire::bytes(x.len(), *n)];
            s.squeeze(&mut pad);
            wire::add_wide(x, &pad, *n, add);
            pad.zeroize();
        }
        Part::Primes(x) => {
            for i in 0..x.len() {
                let pad = prime::draw(s);
                x[i] = if add { prime::add(x[i], pad) } else { prime::sub(x[i], pad) };
            }
        }
        Part::Values(x) => {
            let mut pad = vec![0u32; x.len()];
            hash::residues(s, &mut pad);
            for i in 0..x.len() {
                x[i] = if add { ring::add(x[i], pad[i]) } else { ring::sub(x[i], pad[i]) };
            }
            pad.zeroize();
        }
        Part::Large(x) => {
            for i in 0..x.len() {
                let pad = large::draw(s);
                x[i] = if add { large::add(x[i], pad) } else { large::sub(x[i], pad) };
            }
        }
        Part::Short(x) => {
            let mut pad = vec![0u32; x.len()];
            fp::residues(s, &mut pad);
            for i in 0..x.len() {
                x[i] = if add { fp::add(x[i], pad[i]) } else { fp::sub(x[i], pad[i]) };
            }
            pad.zeroize();
        }
    }
}

/// Appends a part in its byte form.
fn put(out: &mut Vec<u8>, part: &Part, ring: Ring, count: usize) {
    match part {
        Part::Bytes(x) => {
            out.extend_from_slice(x);
            if ring == Ring::Bit && !count.is_multiple_of(8) {
                let last = out.len() - 1;
                out[last] &= (1 << (count % 8)) - 1;
            }
        }
        Part::Values(x) => wire::put_ring(out, x, ring == Ring::F),
        Part::Wide(x, n) => wire::put_wide(out, x, *n),
        Part::Primes(x) => prime::put_ring(out, x, ring == Ring::Six),
        Part::Short(x) => wire::put_values(out, x, 10),
        Part::Large(x) => wire::put_wide(out, x, 49),
    }
}

/// Adds the pads of Verdict toward the target with this name.
fn cover(keys: &Keys, parts: &mut [Part], ends: &[usize], name: u8, view: &Digest) {
    for k in 0..ends.len() {
        let mut s = keys.stream(ends[k], "seed-engine/verdict", &[&[name], view]);
        for i in 0..parts.len() {
            pad(&mut parts[i], &mut s, keys.me < ends[k]);
        }
    }
}

/// Appends minus a public element of a ring.
fn negate(ring: Ring, part: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
    match ring {
        Ring::L(n) => {
            let mut minus = [0; 256];
            wire::add_wide(&mut minus, part, n, false);
            wire::put_wide(out, &minus, n);
        }
        Ring::Six => Six::default().minus(&Six::decode(part)?).encode(out),
        Ring::K => out.extend_from_slice(part),
        Ring::Large6 => large::Six::default().minus(&large::Six::decode(part)?).encode(out),
        Ring::P26 => {
            wire::put_values(out, &P::ZERO.minus(&fp::elements(&fp::take(part, fp::DEGREE)?)[0]).0, 10)
        }
        _ => wire::put_f(out, &F::ZERO.minus(&wire::take_f(part)?)),
    }
    Ok(())
}

/// Minus a public list of one element of each ring, whose length was tested.
fn negated(rings: &[Ring], reply: &[u8]) -> Result<Vec<u8>, Abort> {
    let mut out = Vec::with_capacity(reply.len());
    for i in 0..rings.len() {
        let at = out.len();
        negate(rings[i], &reply[at..at + rings[i].bytes(1)], &mut out)?;
    }
    Ok(out)
}

/// The bits for void groups and the cells of padded terms. A cell is the term over 1023 2^(13 - bits), and the product
/// with 2^40 / 1023, rounded up, divides numbers under 2^23 by 1023. A mask clears the cells of a void group, since
/// its bit is secret while a seal is shut.
fn cells(terms: &[u32], cut: Cut) -> (Vec<u64>, Vec<u32>) {
    let groups = terms.len() / cut.group;
    let (mut voids, mut out) = (vec![0u64; groups.div_ceil(64)], vec![0u32; terms.len()]);
    for i in 0..groups {
        let mut top = 0u32;
        for k in cut.group * i..cut.group * (i + 1) {
            top |= (Q - 2).wrapping_sub(terms[k]);
        }
        voids[i / 64] |= ((top >> 31) as u64) << (i % 64);
        let mut keep = (top >> 31).wrapping_sub(1);
        core::hint::black_box(&mut keep);
        for k in cut.group * i..cut.group * (i + 1) {
            out[k] = (((terms[k] >> (13 - cut.bits)) as u64).wrapping_mul(1074791426) >> 40) as u32 & keep;
        }
    }
    (voids, out)
}

/// For each slot the points of the rows, count of them, and then that of the gap, or zero if there is none.
fn beside<T: Copy + Default>(rows: &[T], gaps: &[T], count: usize, slots: usize) -> Vec<T> {
    let mut out = Vec::with_capacity((count + 1) * slots);
    for s in 0..slots {
        out.extend_from_slice(&rows[count * s..count * (s + 1)]);
        out.push(if s < gaps.len() { gaps[s] } else { T::default() });
    }
    out
}

/// The places of a round for which this party sends a part, with the parts, the other senders and the bytes of pads.
struct Mine {
    places: Vec<usize>,
    parts: Vec<Part>,
    others: Set,
    room: usize,
}

/// The mask and the wire of an input.
fn input(step: &Step) -> Option<(Wire, Wire)> {
    if let (Kind::Input(_), Some(mask), Some(out)) = (step.kind, step.mask, step.out) {
        Some((mask, out))
    } else {
        None
    }
}

/// The list of an input.
fn list(store: &Store, mask: Wire, out: Wire, count: usize) -> Result<Part, Abort> {
    if !store.value(out).is_some() || !store.value(mask).is_some() {
        return Err(Abort::Order);
    }
    Ok(terms::list(store.value(out), store.value(mask), count))
}

/// Whether the mask of a place is there, if it has one.
fn masked(store: &Store, step: &Step) -> bool {
    if let Some(mask) = step.mask { store.point(mask).is_some() } else { true }
}

/// The part of a place that is no input, in a ring whose points are not modulo 2^n or large::P.
fn plain_part(store: &Store, step: &Step, handed: &Data, weight: &Weight) -> Part {
    match step.kind {
        Kind::Note(_) if step.ring == Ring::Short => Part::Short(handed.residues().to_vec()),
        Kind::Note(_) | Kind::Sum | Kind::Cut(_) => Part::Values(handed.residues().to_vec()),
        _ => terms::term(store, step, handed, weight),
    }
}

/// Adds the pads toward these other senders to a part, where they send it too.
fn pad_part(pads: &mut Pads, these: &[usize], senders: Set, me: usize, part: &mut Part) {
    for k in 0..these.len() {
        if (senders >> these[k]) & 1 == 1 {
            pads.add(k, part, me < these[k]);
        }
    }
}

/// The same for all parts.
fn pad_parts(keys: &Keys, steps: &[Step], these: &[usize], r: usize, view: &Digest, mine: &mut Mine) {
    let mut pads = Pads::new(keys, these, r, view, mine.room);
    for i in 0..mine.places.len() {
        pad_part(&mut pads, these, steps[mine.places[i]].senders, keys.me, &mut mine.parts[i]);
    }
}

/// Adds the pads of round r, for some other senders at a time.
fn pad_round(keys: &Keys, steps: &[Step], r: usize, view: &Digest, mine: &mut Mine) {
    let others = members(mine.others);
    for first in 0..others.len().div_ceil(LANES) {
        let rest = &others[LANES * first..];
        let these = if rest.len() < LANES { rest } else { &rest[..LANES] };
        pad_parts(keys, steps, these, r, view, mine);
    }
}

/// Appends the list of void bits and the cells of a cut place.
fn write_cut(step: &Step, cut: Cut, part: &Part, out: &mut Vec<u8>, lists: &mut Vec<u8>) {
    if let Part::Values(terms) = part {
        let (from, (voids, cells)) = (out.len(), cells(terms, cut));
        wire::put_bits(out, &voids, step.count / cut.group);
        lists.extend_from_slice(&out[from..]);
        wire::put_values(out, &cells, cut.bits);
        #[cfg(feature = "sealed")]
        drop((zeroize::Zeroizing::new(voids), zeroize::Zeroizing::new(cells)));
    } else {
        put(out, part, step.ring, step.count);
    }
}

/// Appends a padded part to the message, and its list to the own lists.
fn write(step: &Step, part: &Part, out: &mut Vec<u8>, lists: &mut Vec<u8>) {
    match step.kind {
        Kind::Cut(cut) => write_cut(step, cut, part, out, lists),
        Kind::Input(_) | Kind::Note(_) => {
            let from = out.len();
            put(out, part, step.ring, step.count);
            lists.extend_from_slice(&out[from..]);
        }
        _ => put(out, part, step.ring, step.count),
    }
}

/// The element zero of a check ring.
fn zero(ring: Ring) -> Part {
    match ring {
        Ring::L(n) => Part::Wide(vec![0; 256], n),
        Ring::Six => Part::Primes(vec![0; 6]),
        Ring::K => Part::Bytes(vec![0; 32]),
        Ring::Large6 => Part::Large(vec![0; 6]),
        Ring::P26 => Part::Short(vec![0; fp::DEGREE]),
        _ => Part::Values(vec![0; fq::DEGREE]),
    }
}

/// Appends one element of each ring.
fn put_all(out: &mut Vec<u8>, parts: &[Part], rings: &[Ring]) {
    for i in 0..rings.len() {
        put(out, &parts[i], rings[i], 1);
    }
}

/// The blinds of a check ring in slot s.
fn blinds(folds: &Folds, s: usize) -> Wire {
    if s == 0 { folds.blinds } else { folds.further[s - 1] }
}

impl Run {
    /// Tests the request (Request::admits, and the plan's terms, family and parties), forms rid, forgets the salt and
    /// gives the message of Join.
    pub fn start(
        keys: &Keys,
        salt: Salt,
        request: &Request,
        held: &[u8],
        plan: Plan,
    ) -> Result<(Run, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Run::begin(keys, salt, request, held, plan, 0) })
    }

    /// The same, with some rules left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        keys: &Keys,
        salt: Salt,
        request: &Request,
        held: &[u8],
        plan: Plan,
        rules: u64,
    ) -> Result<(Run, Vec<u8>), Abort> {
        Run::begin(keys, salt, request, held, plan, rules)
    }

    fn begin(
        keys: &Keys,
        salt: Salt,
        request: &Request,
        held: &[u8],
        plan: Plan,
        without: u64,
    ) -> Result<(Run, Vec<u8>), Abort> {
        if !rule::off(without, rule::OWN_SALT) {
            request.admits(keys, &salt)?;
        } else {
            request.fits(keys, &salt)?;
        }
        let p = plan.parties;
        let same = p.preparers == request.preparers && p.outsiders == request.outsiders;
        #[cfg(feature = "firm")]
        let same = same && !plan.is_firm();
        #[cfg(feature = "sealed")]
        let same = same && keys.prints(&salt.print);
        if plan.run || !plan.serves(keys) || !same {
            return Err(Abort::Order);
        }
        let (rid, targets, me) = (request.name(held), plan.targets(), keys.me);
        let (mut out, mut kept) =
            (Vec::with_capacity(32 * targets.len()), vec![0u8; 32 + plan.verdict_bytes()]);
        kept.truncate(32);
        for i in 0..targets.len() {
            let v = targets[i];
            if v != me {
                let ends = if rule::off(without, rule::JOIN_ENDS) { [0, 0] } else { [me as u8, v as u8] };
                let mut mac = [0u8; 32];
                keys.stream(v, "seed-engine/join", &[&rid, &ends]).squeeze(&mut mac);
                out.extend_from_slice(&mac);
                keys.stream(v, "seed-engine/join", &[&rid, &[ends[1], ends[0]]]).squeeze(&mut mac);
                for b in 0..32 {
                    kept[b] ^= mac[b];
                }
            }
        }
        ct::open_slice(&out);
        let (last, rounds) = (last_reads(&plan), plan.rounds());
        let (mut waiting, mut dropped) = (vec![Vec::new(); rounds + 1], vec![Vec::new(); rounds + 1]);
        let mut given = Vec::new();
        for i in 0..plan.nodes.len() {
            if matches!(plan.nodes[i].op, Op::Given) {
                given.push(i);
            }
            let ready = plan.nodes[i].ready;
            if ready <= rounds
                && !matches!(plan.nodes[i].op, Op::Drawn(..) | Op::Second(..) | Op::Given | Op::Shown)
            {
                waiting[ready].push(i);
            }
            if last[i] <= rounds {
                dropped[last[i]].push(i);
            }
        }
        let (nodes, publics, steps) = (plan.nodes.len(), plan.publics.len(), plan.steps.len());
        let store = Store {
            points: nothing(nodes),
            values: nothing(nodes),
            publics: nothing(publics),
            handed: nothing(steps),
            stars: Vec::new(),
        };
        let mut run = Run::empty(keys, &rid, plan, store, kept, without);
        (run.waiting, run.dropped, run.given) = (waiting, dropped, given);
        Ok((run, out))
    }

    fn empty(keys: &Keys, rid: &Digest, plan: Plan, store: Store, kept: Vec<u8>, without: u64) -> Run {
        let mut z = Vec::new();
        for i in 0..plan.folds.len() {
            if let Ring::L(n) = plan.folds[i].ring {
                z = Lam::powers(plan.terms.small(), n);
            }
        }
        Run {
            small: plan.terms.small(),
            plan,
            me: keys.me,
            setup: keys.name,
            rid: *rid,
            g: *rid,
            stage: Stage::Joined,
            done: 0,
            store,
            link: None,
            claims: Vec::new(),
            coins: None,
            kept,
            lists: Vec::new(),
            waiting: Vec::new(),
            dropped: Vec::new(),
            given: Vec::new(),
            panels: Vec::new(),
            z,
            names: Vec::new(),
            active: Vec::new(),
            without,
            #[cfg(feature = "firm")]
            firm: None,
            #[cfg(feature = "firm")]
            dead: None,
            #[cfg(feature = "sealed")]
            print: keys.print(),
            #[cfg(feature = "sealed")]
            sum: Box::new(zeroize::Zeroizing::new([0; 32])),
            #[cfg(feature = "lab")]
            tested: Vec::new(),
        }
    }

    fn holds(&self, rule: u64) -> bool {
        !rule::off(self.without, rule)
    }

    /// Whether name, number, terms and, under sealed, the print are those of the keys that started the run.
    pub fn fits(&self, keys: &Keys) -> bool {
        #[cfg(feature = "sealed")]
        if !keys.prints(&self.print) {
            return false;
        }
        keys.me == self.me && keys.name == self.setup && keys.terms == self.plan.terms
    }

    fn prepares(&self) -> bool {
        (self.plan.parties.preparers >> self.me) & 1 == 1
    }

    /// The name of the batch, or g_0 in a run.
    pub fn rid(&self) -> Digest {
        self.rid
    }

    /// The plan.
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    /// The last round whose reply was taken: 0 after Join.
    pub fn done(&self) -> usize {
        self.done
    }

    /// Stops the run on an error.
    fn ends<T>(&mut self, result: Result<T, Abort>) -> Result<T, Abort> {
        if result.is_err() {
            self.stop();
        }
        result
    }

    /// Takes the reply to Join, which draws the sources and masks, or to a round. Order on other keys than those of start.
    pub fn take(&mut self, keys: &Keys, reply: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "firm")]
            if self.firm.is_some() {
                return self.take_firm(keys, reply);
            }
            let result = match self.stage {
                _ if !self.fits(keys) => Err(Abort::Order),
                Stage::Joined => self.joined(keys, reply),
                Stage::Sent => self.taken(reply),
                _ => Err(Abort::Order),
            };
            self.stage = Stage::Ready;
            self.ends(result)
        })
    }

    fn joined(&mut self, keys: &Keys, reply: &[u8]) -> Result<(), Abort> {
        if reply.len() != 32 {
            return Err(Abort::Malformed);
        }
        if !hash::same(reply, &self.kept) {
            return Err(Abort::Test);
        }
        draw(keys, &self.plan, Use::Source, &self.rid, &mut self.store);
        draw(keys, &self.plan, Use::Mask, &self.rid, &mut self.store);
        #[cfg(feature = "lab")]
        crate::lab::spoil_masks(&self.plan, &mut self.store, self.without);
        if self.plan.link.is_some() {
            self.link = Some(link::State::start(&self.plan, self.me, &mut self.store, self.without));
        }
        Ok(())
    }

    /// The bytes of a list of party p: the next ones of the own lists, or of the reply. The own lists are public by now,
    /// since they went in the clear or the sum of tags has held.
    fn listed<'a>(&'a self, reply: &'a [u8], at: &mut [usize; 2], p: usize, len: usize) -> &'a [u8] {
        let (source, side) = if p == self.me { (&self.lists[..], 1) } else { (reply, 0) };
        at[side] += len;
        let list = &source[at[side] - len..at[side]];
        ct::open_slice(list);
        list
    }

    /// Reads one place of the reply into the chain, and gives its public vector and its bits for void groups.
    fn read(
        &self,
        step: &Step,
        reply: &[u8],
        at: &mut [usize; 2],
        chain: &mut Xof,
    ) -> Result<(Data, Data), Abort> {
        let (mut sender, mut len) = (usize::MAX, step.size());
        match step.kind {
            Kind::Input(p) | Kind::Note(p) => sender = p,
            Kind::Loose(_) => len = step.replied(self.me),
            _ => {}
        }
        if let Kind::Cut(cut) = step.kind {
            let (senders, groups) = (members(step.senders), step.count / cut.group);
            let mut voids = vec![0; (groups * senders.len()).div_ceil(64)];
            for s in 0..senders.len() {
                let list = self.listed(reply, at, senders[s], wire::bytes(groups, 1));
                wire::copy_bits(&mut voids, s * groups, &wire::take_bits(list, groups)?, 0, groups);
                chain.absorb(list);
            }
            let bytes = self.listed(reply, at, sender, wire::bytes(step.count, cut.kept));
            chain.absorb(bytes);
            return Ok((Data::Residues(wire::take_values(bytes, step.count, cut.kept)?), Data::Words(voids)));
        }
        let bytes = self.listed(reply, at, sender, len);
        if !matches!(step.kind, Kind::Loose(_)) {
            chain.absorb(bytes);
        }
        if len == 0 {
            Ok((Data::None, Data::None))
        } else {
            Ok((Data::decode(step.ring, step.count, bytes)?, Data::None))
        }
    }

    /// Takes one place of a reply.
    fn take_place(
        &mut self,
        place: usize,
        reply: &[u8],
        at: &mut [usize; 2],
        chain: &mut Xof,
    ) -> Result<(), Abort> {
        let step = &self.plan.steps[place];
        let (shown, voids) = self.read(step, reply, at, chain)?;
        if let (Some(mask), Some(out)) = (step.mask, step.out) {
            let mut points = core::mem::replace(&mut self.store.points[mask.0], Data::None);
            let held = if let Ring::Z(n) = step.ring { Ring::Z(self.plan.held(n)) } else { step.ring };
            terms::shift(&mut points, &shown, held);
            self.store.points[out.0] = points;
            self.store.values[mask.0] = Data::None;
        }
        for k in 0..step.also.len() {
            let (mask, out) = step.also[k];
            let mut points = core::mem::replace(&mut self.store.points[mask.0], Data::None);
            terms::shift(&mut points, &shown, step.ring);
            self.store.points[out.0] = points;
        }
        if let Some(p) = step.voids {
            self.store.publics[p.0] = voids;
        }
        match step.public {
            Some(_) if step.ring == Ring::Bit && step.mask.is_some() && !step.read => {}
            Some(p) => self.store.publics[p.0] = shown,
            None => self.store.handed[place] = shown,
        }
        Ok(())
    }

    fn take_places(&mut self, reply: &[u8], chain: &mut Xof) -> Result<(), Abort> {
        let (mut at, unseen, mut parts) = ([0; 2], self.plan.parts_in(self.done + 1), Vec::new());
        for i in 0..unseen.len() {
            parts.push(hash::part(self.done + 1, &self.g, i));
        }
        for i in 0..self.plan.rounds[self.done].len() {
            let place = self.plan.rounds[self.done][i];
            if self.plan.steps[place].unseen == 0 {
                self.take_place(place, reply, &mut at, chain)?;
            } else {
                self.take_part(place, reply, &mut at[0], &mut parts)?;
            }
        }
        self.close_parts(&unseen, parts, &reply[at[0]..], chain);
        Ok(())
    }

    fn taken(&mut self, reply: &[u8]) -> Result<(), Abort> {
        let r = self.done + 1;
        if reply.len() != self.plan.replied(r, self.me) {
            return Err(Abort::Malformed);
        }
        #[cfg(feature = "sealed")]
        let reply = self.unsealed(reply)?;
        let mut chain = hash::chain(r, &self.g);
        self.take_places(reply, &mut chain)?;
        let (g, mut coins) = hash::close(chain);
        let weighs = r == self.plan.weighed || self.plan.run;
        if !self.holds(if weighs { rule::WEIGHTS } else { rule::LEVEL_COINS }) {
            coins = hash::close(hash::chain(r, &self.g)).1;
        }
        (self.g, self.done) = (g, r);
        if let (Some(link), Some(state)) = (&self.plan.link, &mut self.link)
            && r == link.after + 1
        {
            state.weigh(&self.plan, &self.rid, &self.store);
        }
        self.judged(r, reply)?;
        let mut good = self.fold_active(r, &mut coins);
        for i in 0..self.claims.len() {
            let (folds, level) = (&self.plan.folds[i], r - self.plan.weighed - 1);
            if good && level < folds.levels.len() {
                good = self.claims[i].fold(&self.plan, folds, &self.store, level, &mut coins);
            }
        }
        self.coins = Some(coins);
        if good { Ok(()) } else { Err(Abort::Test) }
    }

    /// Forms all sums of bits that stand by now and whose operands are there. send does this itself.
    pub fn settle(&mut self) -> Result<(), Abort> {
        ct::wiped!(1 << 13, {
            let result = self.form();
            self.ends(result)
        })
    }

    fn form(&mut self) -> Result<(), Abort> {
        if self.stage != Stage::Ready {
            return Err(Abort::Order);
        }
        let (all, mut left) = (core::mem::take(&mut self.waiting[self.done]), Vec::new());
        for i in 0..all.len() {
            if !terms::form(&self.plan, &mut self.store, all[i], self.small, self.me) {
                left.push(all[i]);
            }
        }
        self.waiting[self.done] = left;
        Ok(())
    }

    /// Whether all that the places, the link and the check read at this point is there.
    fn complete(&self) -> bool {
        let (mut there, prepares) = (self.waiting[self.done].is_empty(), self.prepares());
        for k in 0..self.given.len() {
            let (i, node) = (self.given[k], &self.plan.nodes[self.given[k]]);
            if node.ready == self.done {
                there &= self.store.points[i].is_some() | !prepares;
                there &= self.store.values[i].is_some() | ((node.known >> self.me) & 1 == 0);
            }
        }
        there
    }

    /// A preparer's step of the link before the next message, if there is one.
    fn step_link(&mut self) -> Result<(), Abort> {
        let prepares = self.prepares();
        if let (true, Some(link), Some(state)) = (prepares, &self.plan.link, &mut self.link) {
            if self.done == link.after + 1 {
                state.sums(&self.plan, self.me, &mut self.store)?;
            } else if self.done == link.after + 3 {
                state.prove(&self.plan, self.me, &self.rid, &self.g, &mut self.store);
            } else if self.done == link.after + 4 {
                state.rows(&self.plan, &mut self.store);
            }
        }
        Ok(())
    }

    /// A preparer forms the claims of all check rings, once their weights stand.
    fn batch(&mut self) {
        let due = self.prepares() && self.done == self.plan.weighed;
        if let (true, Some(coins)) = (due, &mut self.coins) {
            for i in 0..self.plan.folds.len() {
                let folds = &self.plan.folds[i];
                self.claims.push(Claim::batch(&self.plan, folds, &self.store, coins, self.without));
            }
        }
    }

    /// Hands in the points that the next level takes from a claim.
    fn hand_level(&mut self, i: usize) {
        let (folds, level) = (&self.plan.folds[i], self.done - self.plan.weighed);
        if level < folds.levels.len() && (self.plan.parties.wide >> self.me) & 1 == 1 {
            let values = self.claims[i].values(&self.plan, folds, &self.store, level);
            self.store.handed[folds.levels[level].0] = values;
        }
    }

    /// Hands in the point of X before Open.
    fn hand_left(&mut self, i: usize) {
        if let Some((_, place)) = self.plan.folds[i].last
            && self.plan.round(place) == self.done + 1
            && (self.plan.steps[place.0].senders >> self.me) & 1 == 1
        {
            self.store.handed[place.0] = self.claims[i].left();
        }
    }

    /// The engine's own steps before a message.
    pub(crate) fn prepare(&mut self) -> Result<(), Abort> {
        self.form()?;
        if !self.waiting[self.done].is_empty() {
            return Err(Abort::Order);
        }
        self.step_link()?;
        if !self.complete() {
            return Err(Abort::Order);
        }
        self.batch();
        for i in 0..self.claims.len() {
            if self.plan.folds[i].by_slot.is_empty() {
                self.hand_level(i);
                self.hand_left(i);
            } else {
                self.hand_slots(i);
            }
        }
        self.prepare_active();
        #[cfg(feature = "firm")]
        self.prepare_firm();
        self.stage = Stage::Prepared;
        Ok(())
    }

    /// The message of the next round, or in a batch of Verdict after the last. It may be empty. Order if the
    /// caller owes a value or a run has no next round. This stops the party (if firm, in Joining or Working).
    pub fn send(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "firm")]
            if self.firm.is_some() {
                return self.send_firm(keys);
            }
            let result = self.message(keys);
            self.ends(result)
        })
    }

    fn message(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        self.prepared(keys)?;
        let out = self.next(keys)?;
        for i in 0..self.dropped[self.done].len() {
            self.store.points[self.dropped[self.done][i]] = Data::None;
        }
        ct::open_slice(&out);
        Ok(out)
    }

    fn prepared(&mut self, keys: &Keys) -> Result<(), Abort> {
        if !self.fits(keys) || (self.plan.run && self.done == self.plan.rounds()) {
            Err(Abort::Order)
        } else if self.stage != Stage::Prepared {
            self.prepare()
        } else {
            Ok(())
        }
    }

    fn next(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        if self.done == self.plan.rounds() {
            let out = self.verdict(keys);
            self.stage = Stage::Verdict;
            return Ok(out);
        }
        let out = self.round(keys)?;
        self.stage = Stage::Sent;
        Ok(out)
    }

    fn weight(&mut self, panel: Set, slot: usize) -> Weight {
        for i in 0..self.panels.len() {
            if self.panels[i].panel == panel && self.panels[i].slot == slot {
                return self.panels[i];
            }
        }
        let weight = Weight::new(&self.plan.terms, panel, self.me, slot);
        self.panels.push(weight);
        weight
    }

    /// This party's part of a place, before its pads.
    fn part(&mut self, place: usize) -> Result<Part, Abort> {
        let mut out = self.first_part(place)?;
        for k in 0..self.plan.steps[place].parts.len() {
            self.add_further(place, k, &mut out);
        }
        Ok(out)
    }

    /// Adds the part in a further slot with the number k.
    fn add_further(&mut self, place: usize, k: usize, out: &mut Part) {
        let w = self.plan.steps[place].parts[k];
        let weight = self.weight(self.plan.steps[place].senders, self.plan.nodes[w.0].slot);
        out.join(&terms::further(&self.store, &self.plan.steps[place], w, &weight));
    }

    /// This party's part of a place before its pads, without the parts in further slots.
    fn first_part(&mut self, place: usize) -> Result<Part, Abort> {
        let weight = self.weight(self.plan.steps[place].senders, self.plan.steps[place].slot);
        let handed = core::mem::replace(&mut self.store.handed[place], Data::None);
        match input(&self.plan.steps[place]) {
            Some((mask, out)) => list(&self.store, mask, out, self.plan.steps[place].count),
            None => self.term(place, &handed, &weight),
        }
    }

    /// The part of a place that is no input.
    fn term(&mut self, place: usize, handed: &Data, weight: &Weight) -> Result<Part, Abort> {
        let step = &self.plan.steps[place];
        let there = masked(&self.store, step) & (step.form.is_some() | handed.is_some());
        if !there {
            return Err(Abort::Order);
        }
        match step.ring {
            Ring::Z(n) => {
                let mut points = terms::ring_form(self.small, &mut self.store, step, n);
                let out = gr::first(self.small, &points, &weight.ring);
                points.zeroize();
                Ok(Part::Wide(out, n))
            }
            Ring::L(n) => {
                let mask = if let Some(mask) = step.mask { self.store.point(mask).l() } else { &[] };
                Ok(terms::weigh_l(handed.l(), mask, &Lam::embed(&self.z, &weight.ring, n), n))
            }
            Ring::Large | Ring::Large6 => {
                Ok(terms::large::term(&self.store, step, handed, large::lagrange(step.senders, self.me)))
            }
            _ => Ok(plain_part(&self.store, step, handed, weight)),
        }
    }

    /// Tests the mask of a packed place, or notes the part of a place that this party sends.
    fn gather(&mut self, place: usize, mine: &mut Mine) -> Result<(), Abort> {
        let (senders, me) = (self.plan.steps[place].senders, self.me);
        if self.plan.steps[place].packed.is_some() {
            return if masked(&self.store, &self.plan.steps[place]) { Ok(()) } else { Err(Abort::Order) };
        }
        if (senders >> me) & 1 == 1 {
            let part = self.part(place)?;
            if senders != 1 << me {
                mine.room += part.pad_bytes();
            }
            mine.parts.push(part);
            mine.places.push(place);
            mine.others |= senders & !(1 << me);
        }
        Ok(())
    }

    fn gather_all(&mut self, mine: &mut Mine) -> Result<(), Abort> {
        for i in 0..self.plan.rounds[self.done].len() {
            self.gather(self.plan.rounds[self.done][i], mine)?;
        }
        Ok(())
    }

    fn places(&mut self, keys: &Keys) -> Result<Vec<u8>, Abort> {
        let (r, me) = (self.done + 1, self.me);
        let mut mine = Mine { places: Vec::new(), parts: Vec::new(), others: 0, room: 0 };
        self.gather_all(&mut mine)?;
        let view = if self.holds(rule::ROUND_VIEW) { self.g } else { self.rid };
        pad_round(keys, &self.plan.steps, r, &view, &mut mine);
        let mut out = Vec::with_capacity(self.plan.sent(r, me));
        let covered = if self.holds(rule::COVERS) { Some(&view) } else { None };
        bundle::send(keys, &self.plan, &self.store, r, covered, &mut out);
        bundle::send_rings(keys, &self.plan, &mut self.store, r, covered, &mut out);
        #[cfg(feature = "sealed")]
        self.room_for_lists();
        self.lists.clear();
        for i in 0..mine.places.len() {
            write(&self.plan.steps[mine.places[i]], &mine.parts[i], &mut out, &mut self.lists);
        }
        Ok(out)
    }

    /// The points of all tested wires of a ring, slot by slot. The gap of the ties is the last wire.
    fn tested(&self, i: usize) -> Data {
        let folds = &self.plan.folds[i];
        let rows = self.claims[i].tested(&self.plan, folds, &self.store);
        let (slots, short) = (1 + folds.further.len(), folds.ring == Ring::P26);
        let held = self.holds([rule::LINK_SUMS, rule::SHORT_SUMS][short as usize]) as usize * slots;
        match &self.link {
            Some(link) if self.plan.linked(folds.ring).0 => {
                let gaps = link.gap(&self.plan, &self.store, short as usize, held);
                if short {
                    Data::P(beside(rows.p(), gaps.p(), folds.tested - 1, slots))
                } else {
                    Data::F(beside(rows.f(), gaps.f(), folds.tested - 1, slots))
                }
            }
            _ => rows,
        }
    }

    /// The weighted sum of blinds times tested wires toward a target, by rank, or in a run by holder number.
    fn blinded(&self, folds: &Folds, tested: &Data, rank: usize, w: &Weight) -> Part {
        let at = folds.tested * rank;
        match folds.ring {
            _ if !folds.by_slot.is_empty() => self.blinded_slots(folds, tested, rank),
            Ring::Six => self.blinded_six(folds, tested.six(), at, w),
            Ring::L(bits) => self.blinded_l(folds, tested.l(), (at, bits), w),
            Ring::K => self.blinded_k(folds, tested.k(), at, w),
            Ring::F => self.blinded_f(folds, tested.f(), at, w),
            Ring::Large6 => self.blinded_large(folds, tested.large(), at, w),
            _ => self.blinded_p(folds, tested.p(), at, w),
        }
    }

    fn blinded_six(&self, folds: &Folds, tested: &[Six], at: usize, w: &Weight) -> Part {
        let (blinds, mut sum) = (self.store.point(folds.blinds), Six::default());
        for i in 0..folds.tested {
            sum = sum.plus(&blinds.six()[at + i].times(&tested[i]));
        }
        let out = Part::Primes(sum.scale(w.prime).0.to_vec());
        sum.zeroize();
        out
    }

    fn blinded_large(&self, folds: &Folds, tested: &[large::Six], at: usize, w: &Weight) -> Part {
        let (blinds, mut sum) = (self.store.point(folds.blinds), large::Six::default());
        for i in 0..folds.tested {
            sum = sum.plus(&blinds.large()[at + i].times(&tested[i]));
        }
        let out = Part::Large(sum.scale(large::lagrange(w.panel, self.me)).0.to_vec());
        sum.zeroize();
        out
    }

    fn blinded_l(&self, folds: &Folds, tested: &[Lam], (at, bits): (usize, usize), w: &Weight) -> Part {
        let (blinds, mut sum) = (self.store.point(folds.blinds), Lam::ZERO);
        for i in 0..folds.tested {
            sum = sum.plus(&blinds.l()[at + i].times(&tested[i], bits), bits);
        }
        sum = sum.times(&Lam::embed(&self.z, &w.ring, bits), bits);
        for s in 0..folds.further.len() {
            let part = self.store.point(folds.further[s]).l()[at].times(&tested[1 + s], bits);
            sum = sum.plus(&part, bits);
        }
        let out = sum.0.to_vec();
        sum.zeroize();
        Part::Wide(out, bits)
    }

    fn blinded_k(&self, folds: &Folds, tested: &[K], at: usize, w: &Weight) -> Part {
        let (n, mut sum, mut out) = (folds.tested, K::ZERO, Vec::with_capacity(32));
        for s in 0..1 + folds.further.len() {
            let weight = if s == 0 { w.k } else { self.slot_weight(w.panel, s) };
            let blinds = &self.store.point(blinds(folds, s)).k()[at..];
            sum = sum.plus(&terms::blinded_k(blinds, &tested[n * s..n * (s + 1)]).times(&weight));
        }
        sum.encode(&mut out);
        sum.zeroize();
        Part::Bytes(out)
    }

    fn blinded_f(&self, folds: &Folds, tested: &[F], at: usize, w: &Weight) -> Part {
        let (n, mut sum) = (folds.tested, F::ZERO);
        for s in 0..1 + folds.further.len() {
            let weight = if s == 0 { w.residue } else { fq::lagrange_at(w.panel, self.me, s) };
            let blinds = &self.store.point(blinds(folds, s)).f()[at..];
            sum = sum.plus(&terms::blinded_f(blinds, &tested[n * s..n * (s + 1)]).scale(weight));
        }
        let out = Part::Values(sum.0.to_vec());
        sum.zeroize();
        out
    }

    fn blinded_p(&self, folds: &Folds, tested: &[P], at: usize, w: &Weight) -> Part {
        let (n, mut sum) = (folds.tested, P::ZERO);
        for s in 0..1 + folds.further.len() {
            let blinds = &self.store.point(blinds(folds, s)).p()[at..at + n];
            let part = P::dot(blinds, &tested[n * s..n * (s + 1)]);
            sum = sum.plus(&part.scale(fp::lagrange_at(w.panel, self.me, s)));
        }
        let out = Part::Short(sum.0.to_vec());
        sum.zeroize();
        out
    }

    /// Multiplies the parts of a tested wire of the check ring in the slots from 1 on by this party's weights.
    fn weigh_slots(&self, ring: Ring, tested: &mut Data) {
        if let (Ring::L(n), Data::L(x)) = (ring, tested) {
            for s in 1..self.plan.terms.slots {
                let slot = self.plan.terms.slot(s);
                let weight = gr::lagrange(self.small, self.plan.parties.preparers, self.me, slot);
                x[s] = x[s].times(&Lam::embed(&self.z, &weight, n), n);
            }
        }
    }

    /// This party's weight over a panel at a slot.
    fn slot_weight(&self, panel: Set, s: usize) -> K {
        K::embed(self.small, self.small.lagrange_at(panel, self.me, self.plan.terms.slot(s)))
    }

    /// The factor of a point in slot s within the form of a loose place over K, whose mask lies in slot 0.
    pub fn slot_factor(&self, p: Place, s: usize) -> K {
        let panel = self.plan.steps[p.0].senders;
        self.slot_weight(panel, s).times(&self.slot_weight(panel, 0).inverse())
    }

    /// A preparer draws its blinds and gives its points of the tested wires, ring by ring.
    fn all_tested(&mut self, keys: &Keys) -> Vec<Data> {
        let mut tested = Vec::with_capacity(2);
        if self.prepares() {
            draw(keys, &self.plan, Use::Blind, &self.rid, &mut self.store);
            #[cfg(feature = "lab")]
            crate::lab::spoil_blinds(&self.plan, &mut self.store, self.without);
            for i in 0..self.plan.folds.len() {
                tested.push(self.weighed(i));
            }
        }
        tested
    }

    fn weighed(&self, i: usize) -> Data {
        let mut wires = self.tested(i);
        if !self.plan.folds[i].further.is_empty() {
            self.weigh_slots(self.plan.folds[i].ring, &mut wires);
        }
        wires
    }

    /// The term in ring number i toward the target with this rank, which is zero at an outsider.
    fn verdict_term(&self, i: usize, tested: &[Data], rank: usize, w: &Weight) -> Part {
        let folds = &self.plan.folds[i];
        if self.prepares() { self.blinded(folds, &tested[i], rank, w) } else { zero(folds.ring) }
    }

    /// The holders whose pads cover the message toward v.
    fn ends_of(&self, v: usize) -> Vec<usize> {
        let mut ends = self.plan.parties.preparers | (self.holds(rule::OUTSIDER_PADS) as u32) << v;
        if !self.prepares() && !self.holds(rule::OUTSIDER_PADS) {
            ends = 0;
        }
        members(ends & !(1 << self.me))
    }

    /// The message toward target v, which has this rank.
    fn toward(&self, keys: &Keys, tested: &[Data], (rank, v): (usize, usize), w: &Weight) -> Vec<Part> {
        let mut parts = Vec::with_capacity(2);
        for i in 0..self.plan.folds.len() {
            parts.push(self.verdict_term(i, tested, rank, w));
        }
        let view = if self.holds(rule::VERDICT_VIEW) { self.g } else { self.rid };
        let name = if self.holds(rule::VERDICT_TARGET) { v } else { 0 };
        cover(keys, &mut parts, &self.ends_of(v), name as u8, &view);
        parts
    }

    /// Appends the message that is kept to kept, and at a preparer those toward all other targets to out.
    fn toward_all(&self, keys: &Keys, tested: &[Data], w: &Weight, out: &mut Vec<u8>, kept: &mut Vec<u8>) {
        let (targets, rings) = (self.plan.targets(), self.plan.rings());
        for rank in 0..targets.len() {
            if targets[rank] == self.me {
                put_all(kept, &self.toward(keys, tested, (rank, self.me), w), &rings);
            } else if self.prepares() {
                put_all(out, &self.toward(keys, tested, (rank, targets[rank]), w), &rings);
            }
        }
    }

    fn verdict(&mut self, keys: &Keys) -> Vec<u8> {
        #[cfg_attr(not(feature = "lab"), allow(unused_mut))]
        let mut tested = self.all_tested(keys);
        let weight = self.weight(self.plan.parties.preparers, 0);
        let mut out = Vec::with_capacity(self.plan.verdict_bytes() * self.plan.targets().len());
        let mut kept = core::mem::take(&mut self.kept);
        kept.zeroize();
        self.toward_all(keys, &tested, &weight, &mut out, &mut kept);
        self.kept = kept;
        self.claims.clear();
        self.store.stars.clear();
        self.link = None;
        #[cfg(feature = "lab")]
        core::mem::swap(&mut self.tested, &mut tested);
        out
    }

    /// Whether a batch has sent Verdict and waits for the reply. Never so in a run after the message.
    pub fn waits_for_verdict(&self) -> bool {
        self.stage == Stage::Verdict
    }

    /// Tests the reply to a batch's Verdict. A pass gives the last digest and erases the wires of link and
    /// check, not those of the program. Order in a run after the message, where take tests each Verdict.
    pub fn finish(&mut self, reply: &[u8]) -> Result<Digest, Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "firm")]
            if self.firm.is_some() {
                return self.finish_firm(reply);
            }
            let result = self.passes(reply);
            self.stage = Stage::Passed;
            for i in self.plan.own_wires..self.plan.nodes.len() {
                self.store.points[i] = Data::None;
                self.store.values[i] = Data::None;
            }
            self.kept.zeroize();
            self.ends(result)
        })
    }

    /// The test compares minus the reply, which is public, with the kept message.
    fn passes(&self, reply: &[u8]) -> Result<Digest, Abort> {
        if self.stage != Stage::Verdict {
            return Err(Abort::Order);
        }
        if reply.len() != self.kept.len() {
            return Err(Abort::Malformed);
        }
        if hash::same(&negated(&self.plan.rings(), reply)?, &self.kept) {
            Ok(self.g)
        } else {
            Err(Abort::Test)
        }
    }

    /// Stops the run, as at a timeout. Erases wires, claims and, under sealed, own lists, but not print and sum.
    pub fn stop(&mut self) {
        self.stage = Stage::Stopped;
        self.store.points = nothing(self.plan.nodes.len());
        self.store.values = nothing(self.plan.nodes.len());
        self.store.handed = nothing(self.plan.steps.len());
        self.store.stars.clear();
        self.active.clear();
        self.claims.clear();
        self.link = None;
        self.kept.zeroize();
        #[cfg(feature = "sealed")]
        self.lists.zeroize();
        #[cfg(feature = "firm")]
        self.stop_firm();
    }

    /// The planes of points of a vector of bits.
    pub fn bits(&self, w: Wire) -> &[u64] {
        self.store.point(w).words()
    }

    /// The points of a vector of residues modulo q or p.
    pub fn residues(&self, w: Wire) -> &[u32] {
        self.store.point(w).residues()
    }

    /// The planes of points of a vector modulo 2^n, or the points of residues modulo P.
    pub fn wide(&self, w: Wire) -> &[u64] {
        self.store.point(w).wide()
    }

    /// A public vector of values modulo 2^n or P.
    pub fn public_wide(&self, p: Public) -> &[u64] {
        self.store.public(p).wide()
    }

    /// Gives the points of a given wire modulo 2^n.
    pub fn give_wide(&mut self, w: Wire, mut planes: Vec<u64>) {
        let node = &self.plan.nodes[w.0];
        let Ring::Z(n) = node.ring else { panic!("another ring") };
        assert!(self.given(w, node.ring) && planes.len() == self.small.m * node.count);
        crate::lifts::cut(&mut planes, self.plan.held(n));
        self.store.points[w.0] = Data::Wide(planes);
    }

    /// Gives the points of a given wire modulo P.
    pub fn give_primes(&mut self, w: Wire, points: Vec<u64>) {
        assert!(self.given(w, Ring::P) && points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::Wide(points).reduced(Ring::P);
    }

    /// The points of a vector over K.
    pub fn k(&self, w: Wire) -> &[K] {
        self.store.point(w).k()
    }

    /// The points of a vector over F.
    pub fn f(&self, w: Wire) -> &[F] {
        self.store.point(w).f()
    }

    /// The points of a vector over the field of p^26 elements.
    pub fn p(&self, w: Wire) -> &[P] {
        self.store.point(w).p()
    }

    /// The values of bits that this party knows, or nothing.
    pub fn known_bits(&self, w: Wire) -> &[u64] {
        self.store.value(w).words()
    }

    /// The values of residues that this party knows, or nothing.
    pub fn known_residues(&self, w: Wire) -> &[u32] {
        self.store.value(w).residues()
    }

    /// The values over K that this party knows, or nothing.
    pub fn known_k(&self, w: Wire) -> &[K] {
        self.store.value(w).k()
    }

    /// The values over F that this party knows, or nothing.
    pub fn known_f(&self, w: Wire) -> &[F] {
        self.store.value(w).f()
    }

    /// A public vector of bits.
    pub fn public_bits(&self, p: Public) -> &[u64] {
        self.store.public(p).words()
    }

    /// A public vector of residues, or the values of a cut reply.
    pub fn public_residues(&self, p: Public) -> &[u32] {
        self.store.public(p).residues()
    }

    /// The private reply of a loose place over K toward this party.
    pub fn private_k(&self, p: Place) -> &[K] {
        let all = self.store.handed[p.0].k();
        &all[..self.gets(p) as usize * all.len()]
    }

    /// The private reply of a loose place over F toward this party.
    pub fn private_f(&self, p: Place) -> &[F] {
        let all = self.store.handed[p.0].f();
        &all[..self.gets(p) as usize * all.len()]
    }

    /// The weights of a vector of ties, one vector for each sum.
    pub fn weights(&self, t: Tie) -> &[Vec<u32>] {
        match &self.link {
            Some(link) if t.0 < link.weights.len() => &link.weights[t.0],
            _ => Default::default(),
        }
    }

    /// Gives the points of a given wire of bits. Each give, enter and hand call panics on a vector of another kind or
    /// length, on a residue that is not under its modulus, out of turn or after its round, which is a fault of the
    /// caller's code and never of a message. Bits past the last lane are cleared.
    pub fn give_bits(&mut self, w: Wire, mut planes: Vec<u64>) {
        let words = self.small.m * self.plan.nodes[w.0].count.div_ceil(64);
        assert!(self.given(w, Ring::Bit) && planes.len() == words);
        clear_fill(&mut planes, self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::Words(planes);
    }

    /// Gives the points of a given wire of residues modulo q or p.
    pub fn give_residues(&mut self, w: Wire, points: Vec<u32>) {
        assert!(self.given(w, Ring::Residue) || self.given(w, Ring::Short));
        assert!(points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::Residues(points).reduced(self.plan.nodes[w.0].ring);
    }

    /// Gives the points of a given wire modulo the large prime.
    pub fn give_large(&mut self, w: Wire, points: Vec<u64>) {
        assert!(self.given(w, Ring::Large) && points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::Wide(points).reduced(Ring::Large);
    }

    /// Gives the points of a given wire over K.
    pub fn give_k(&mut self, w: Wire, points: Vec<K>) {
        assert!(self.given(w, Ring::K) && points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::K(points);
    }

    /// Gives the points of a given wire over F.
    pub fn give_f(&mut self, w: Wire, points: Vec<F>) {
        assert!(self.given(w, Ring::F) && points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::F(points).reduced(Ring::F);
    }

    /// Gives the points of a given wire over the field of p^26 elements.
    pub fn give_p(&mut self, w: Wire, points: Vec<P>) {
        assert!(self.given(w, Ring::P26) && points.len() == self.plan.nodes[w.0].count);
        self.store.points[w.0] = Data::P(points).reduced(Ring::P26);
    }

    /// Gives a public vector of bits.
    pub fn give_public(&mut self, p: Public, mut bits: Vec<u64>) {
        assert!(self.open_until(self.plan.publics[p.0].ready));
        assert!(self.plan.publics[p.0].given && bits.len() == self.plan.publics[p.0].count.div_ceil(64));
        clear_fill(&mut bits, self.plan.publics[p.0].count);
        self.store.publics[p.0] = Data::Words(bits);
    }

    /// Gives a public list of lane numbers.
    pub fn give_picks(&mut self, p: Picks, lanes: Vec<u32>) {
        let shown = &self.plan.publics[p.0.0];
        assert!(self.open_until(shown.ready) && shown.given && lanes.len() == shown.count);
        self.store.publics[p.0.0] = Data::Residues(lanes);
    }

    /// Gives public factors, a vector for each sum. It panics on one of q or more. A Direct slot takes none.
    pub fn give_factors(&mut self, slot: Factors, factors: Vec<Vec<u32>>) {
        assert!(self.open_until(self.done) && Some(self.done) == self.plan.weights_ready());
        if let (Factors::Given(at), Some(link)) = (slot, &mut self.link) {
            assert!(factors.len() == SUMS);
            for t in 0..SUMS {
                let mut over = factors[t].len() != self.plan.factors[at];
                for i in 0..factors[t].len() {
                    over |= factors[t][i] >= Q;
                }
                assert!(!over);
            }
            link.factors[at] = factors;
        }
    }

    /// Enters the values of bits that this party knows: an input, a value of a set or a given wire.
    pub fn enter_bits(&mut self, w: Wire, mut values: Vec<u64>) {
        assert!(self.entered(w, Ring::Bit) && values.len() == self.plan.nodes[w.0].count.div_ceil(64));
        clear_fill(&mut values, self.plan.nodes[w.0].count);
        self.store.values[w.0] = Data::Words(values);
    }

    /// Enters the values of an input of residues.
    pub fn enter_residues(&mut self, w: Wire, values: Vec<u32>) {
        assert!(self.entered(w, Ring::Residue) && values.len() == self.plan.nodes[w.0].count);
        self.store.values[w.0] = Data::Residues(values).reduced(Ring::Residue);
    }

    /// Hands in a note, or the terms of a sum place.
    pub fn hand_residues(&mut self, p: Place, values: Vec<u32>) {
        assert!(self.handed(p, Ring::Residue, values.len()));
        self.store.handed[p.0] = Data::Residues(values).reduced(Ring::Residue);
    }

    /// Hands in the points of the form of a loose place over K.
    pub fn hand_k(&mut self, p: Place, points: Vec<K>) {
        assert!(self.handed(p, Ring::K, points.len()));
        self.store.handed[p.0] = Data::K(points);
    }

    /// Hands in the points of the form of a loose place over F.
    pub fn hand_f(&mut self, p: Place, points: Vec<F>) {
        assert!(self.handed(p, Ring::F, points.len()));
        self.store.handed[p.0] = Data::F(points).reduced(Ring::F);
    }

    fn given(&self, w: Wire, ring: Ring) -> bool {
        let node = &self.plan.nodes[w.0];
        node.ring == ring && matches!(node.op, Op::Given) && self.open_until(node.ready)
    }

    /// Whether the run has neither sent nor stopped since open or a reply of this round or an earlier one.
    pub(crate) fn open_until(&self, round: usize) -> bool {
        (self.stage == Stage::Ready || self.stage == Stage::Prepared) && self.done <= round
    }

    fn entered(&self, w: Wire, ring: Ring) -> bool {
        let node = &self.plan.nodes[w.0];
        let kind = match node.op {
            Op::Given | Op::OfSet(_) => self.open_until(node.ready),
            Op::Shown => self.open_until(node.ready - 1),
            _ => false,
        };
        node.ring == ring && (node.known >> self.me) & 1 == 1 && kind
    }

    fn handed(&self, p: Place, ring: Ring, count: usize) -> bool {
        let step = &self.plan.steps[p.0];
        let kind = matches!(step.kind, Kind::Note(_) | Kind::Sum | Kind::Cut(_) | Kind::Loose(_));
        kind && step.ring == ring && step.count == count && self.open_until(step.round - 1)
    }

    fn gets(&self, p: Place) -> bool {
        self.plan.steps[p.0].kind == Kind::Loose(self.me) && self.plan.steps[p.0].round <= self.done
    }
}
