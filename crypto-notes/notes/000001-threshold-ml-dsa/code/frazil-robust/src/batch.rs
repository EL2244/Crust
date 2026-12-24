//! The programs of a batch and of its run for u, and the descriptions of nonces.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::audit;
use crate::items::Source;
use crate::items::Told;
use frazil::batch::Builder;
use frazil::batch::Kits;
use frazil::batch::Lift;
use frazil::items::in_slot;
use frazil::profile::BOTH;
use frazil::profile::CIRCLE;
use frazil::profile::PLACES;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::keys::Terms;
use seed_engine::lifts;
use seed_engine::program::Check;
use seed_engine::program::Form;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::wire;
use zeroize::Zeroizing;

/// The bits below the sign of a place of each part.
const WIDTHS: [usize; 2] = [4, 5];
/// Bytes of the description of a nonce, and of its first part.
pub const DESCRIBED: usize = FIRST + 192 * (86 + 5);
const FIRST: usize = 160 * (79 + 4);

/// The replies that a party or the coordinator has.
pub trait Replies {
    /// A reply modulo a power of two.
    fn wide(&self, p: Public) -> &[u64];
    /// A reply of bits.
    fn bits(&self, p: Public) -> &[u64];
}

impl Replies for Run {
    fn wide(&self, p: Public) -> &[u64] {
        self.public_wide(p)
    }

    fn bits(&self, p: Public) -> &[u64] {
        self.public_bits(p)
    }
}

impl Replies for Relay {
    fn wide(&self, p: Public) -> &[u64] {
        self.public_wide(p)
    }

    fn bits(&self, p: Public) -> &[u64] {
        self.public(p).words()
    }
}

/// The names of all that is read or given in a batch.
pub struct Layout {
    /// By slot the lifts of both parts of its nonces.
    pub nonces: Vec<[Vec<Lift>; 2]>,
    /// By slot the wires of its kits.
    pub kits: Vec<Kits>,
    /// By slot the replies under the masks of the verdict bits.
    pub kept: Vec<Vec<Public>>,
}

/// The lowest count members of a set.
fn lowest(mut set: Set, count: usize) -> Set {
    while set.count_ones() as usize > count {
        set &= !(1 << set.ilog2());
    }
    set
}

/// The replies under the masks of these bits, if all have one.
fn replies(plan: &Plan, verdicts: &[Wire]) -> Option<Vec<Public>> {
    let (mut out, mut good) = (Vec::new(), true);
    for j in 0..verdicts.len() {
        match plan.reply(verdicts[j]) {
            Some(reply) => out.push(reply),
            None => good = false,
        }
    }
    if good { Some(out) } else { None }
}

/// Appends the squares of lift i of a part and the replies of the places that it keeps, for nonce number at.
fn tell<R: Replies>(lift: &Lift, from: &R, (part, i, at): (usize, usize, usize), out: &mut Vec<u8>) {
    let len = PLACES[part];
    if let Some(square) = lift.square {
        wire::put_wide(out, &from.wide(square)[len * at..][..len], bits(part, i));
    }
    if let Some(kept) = lift.kept {
        wire::put_bits(out, &from.bits(kept)[len / 64 * at..][..len / 64], len);
    }
}

/// The same for all lifts of a part.
fn tell_part<R: Replies>(lifts: &[Lift], from: &R, (part, at): (usize, usize), out: &mut Vec<u8>) {
    for i in 0..WIDTHS[part] + 1 {
        tell(&lifts[i], from, (part, i, at), out);
    }
}

/// Appends the drawn wires of a part.
fn read_part(lifts: &[Lift], (part, at): (usize, usize), out: &mut Vec<(Wire, usize, usize)>) {
    for i in 0..lifts.len() {
        out.push((lifts[i].drawn, PLACES[part] * at, PLACES[part]));
    }
}

/// Lift number i among the bits of o and those of the low part of the coin, with its weight.
pub fn weighed(l: &Kits, i: usize) -> (Lift, u64) {
    if i < CIRCLE {
        (l.circle[i], 1 << i)
    } else {
        (l.low[i - CIRCLE], (1u64 << (i - CIRCLE)).wrapping_neg())
    }
}

impl Layout {
    /// Adds the wires of slot s. by sends the terms of e_o.
    fn slot(&mut self, c: &mut Builder, (p, source): (&Profile, &Source), s: usize, by: Set) {
        let (order, slots) = (source.order, source.slots);
        c.program.turn_to(s);
        if s < order.attempts {
            self.nonces.push(c.lifted(p, order.short, in_slot(order.attempts, slots, s)));
        }
        if s < order.kits {
            self.kits.push(c.kits(p, in_slot(order.kits, slots, s), by));
        }
    }

    /// Finds the replies under the masks of all verdict bits.
    fn keep(&mut self, plan: &Plan) -> bool {
        let mut good = true;
        for s in 0..self.kits.len() {
            match replies(plan, &self.kits[s].verdicts) {
                Some(all) => self.kept.push(all),
                None => good = false,
            }
        }
        good
    }

    /// The layout and the plan.
    pub fn new(p: &Profile, terms: &Terms, source: &Source) -> Result<(Layout, Plan), Abort> {
        let all = source.preparers();
        let mut c = Builder { program: Program::firm(terms, all), all, fixed: false, opened: Vec::new() };
        let mut out = Layout { nonces: Vec::new(), kits: Vec::new(), kept: Vec::new() };
        let by = if source.slots > 1 { all } else { lowest(all, p.f + 1) };
        c.program.check_ring(CIRCLE);
        for s in 0..source.slots {
            out.slot(&mut c, (p, source), s, by);
        }
        let plan = c.program.finish()?;
        if out.keep(&plan) { Ok((out, plan)) } else { Err(Abort::Order) }
    }

    /// The description of a nonce: lift by lift the squares, and then the replies of the places that it keeps.
    pub fn describe<R: Replies>(&self, source: &Source, from: &R, attempt: usize) -> Vec<u8> {
        let (lifts, at) = (&self.nonces[source.slot(attempt)], attempt / source.slots);
        let mut out = Vec::with_capacity(DESCRIBED);
        tell_part(&lifts[0], from, (0, at), &mut out);
        tell_part(&lifts[1], from, (1, at), &mut out);
        out
    }

    /// The drawn wires that a nonce reads, with the first lane and the count, in the order of nonce.
    pub fn reads(&self, source: &Source, attempt: usize) -> Vec<(Wire, usize, usize)> {
        let (lifts, at, mut out) = (&self.nonces[source.slot(attempt)], attempt / source.slots, Vec::new());
        read_part(&lifts[0], (0, at), &mut out);
        read_part(&lifts[1], (1, at), &mut out);
        out
    }

    /// The public terms of a kit.
    pub fn told<R: Replies>(&self, source: &Source, from: &R, kit: usize) -> Told {
        let (slot, at, mut kept) = (source.slot(kit), kit / source.slots, 0);
        for j in 0..self.kept[slot].len() {
            kept |= (((from.bits(self.kept[slot][j])[at / 64] >> (at % 64)) & 1) as u128) << j;
        }
        Told { shown: from.wide(self.kits[slot].shown)[at] as u32, kept }
    }
}

/// The bits of the ring of lift i of a part.
fn bits(part: usize, i: usize) -> usize {
    17 - part - if i < WIDTHS[part] { i } else { 0 }
}

/// Adds lift i of a part, whose description starts these bytes, and gives its length.
fn add_lift(x: &mut [u64], (part, i): (usize, usize), b: &[u8], rho: &[u64]) -> Result<usize, Abort> {
    let (len, width) = (PLACES[part], WIDTHS[part]);
    let (first, second) = (len / 8 * bits(part, i), if i < width { len / 8 } else { 0 });
    let squares = wire::take_wide(&b[..first], len, bits(part, i))?;
    let kept = wire::take_bits(&b[first..first + second], 8 * second)?;
    let weight = if i < width { 2 << i } else { 2u64.wrapping_sub(2 << width) };
    let weight = if part == 0 { (weight as i64 >> 1) as u64 } else { weight };
    if i < width {
        lifts::add_even(x, rho, &squares, Some(&kept), weight);
    } else {
        lifts::add_even(x, rho, &squares, None, weight);
    }
    Ok(first + second)
}

/// The m planes of a part, whose description starts these bytes.
fn lifted(m: usize, part: usize, b: &[u8], rho: &[Vec<u64>]) -> Result<Zeroizing<Vec<u64>>, Abort> {
    let (mut x, mut at, mut fault) = (Zeroizing::new(vec![0; m * PLACES[part]]), 0, None);
    for i in 0..WIDTHS[part] + 1 {
        if fault.is_none() {
            match add_lift(&mut x, (part, i), &b[at..], &rho[i]) {
                Ok(len) => at += len,
                Err(why) => fault = Some(why),
            }
        }
    }
    match fault {
        Some(why) => Err(why),
        None => Ok(x),
    }
}

/// Writes the m planes of a part into those of both.
fn lay(out: &mut [u64], x: &[u64], m: usize, part: usize) {
    let len = PLACES[part];
    for c in 0..m {
        out[BOTH * c + PLACES[0] * part..][..len].copy_from_slice(&x[len * c..len * (c + 1)]);
    }
}

/// The m planes of (x_1, 2 x_2) modulo 2^17, from a description and the planes of the lanes that Layout::reads names.
/// Zeros for these give the public part.
pub fn nonce(m: usize, described: &[u8], rho: &[Vec<u64>]) -> Result<Zeroizing<Vec<u64>>, Abort> {
    let mut out = Zeroizing::new(vec![0; m * BOTH]);
    if described.len() != DESCRIBED || rho.len() != WIDTHS[0] + WIDTHS[1] + 2 {
        return Err(Abort::Malformed);
    }
    let first = lifted(m, 0, described, rho)?;
    lay(&mut out, &first, m, 0);
    let second = lifted(m, 1, &described[FIRST..], &rho[WIDTHS[0] + 1..])?;
    lay(&mut out, &second, m, 1);
    lifts::cut(&mut out, 17);
    Ok(out)
}

/// The wires of the run for u in one slot.
#[derive(Clone, Copy)]
pub struct Row {
    /// x_1 and 2 x_2, nonce by nonce.
    pub x: Wire,
    /// The key.
    pub key: Wire,
    /// Minus r.
    pub minus: Wire,
    /// u - r.
    pub shown: Public,
}

/// The run for u.
pub struct Opening {
    /// By slot.
    pub rows: Vec<Row>,
    /// Its check.
    pub check: Check,
}

impl Opening {
    /// The wires and the plan.
    pub fn new(terms: &Terms, source: &Source) -> Result<(Opening, Plan), Abort> {
        let (all, count, ring) = (source.preparers(), source.order.attempts, Ring::Z(17));
        let (mut c, mut rows) = (Program::firm_run(terms, all), Vec::new());
        c.check_ring(17);
        c.named(0, 0);
        c.pack(true);
        for s in 0..source.slots.min(count) {
            let here = in_slot(count, source.slots, s);
            c.turn_to(s);
            let (x, key) = (c.given(ring, BOTH * here, 0, 0), c.given(ring, BOTH, 0, 0));
            let minus = c.given(ring, 256 * here, 0, 0);
            let form = Form { products: Vec::new(), linear: Some(minus), star: Some((x, key)) };
            rows.push(Row { x, key, minus, shown: c.open(form, all, 0) });
        }
        c.append(1, audit::set_bytes(count));
        let check = c.tally(1, 1);
        Ok((Opening { rows, check }, c.grow()?))
    }

    /// e_u of an attempt.
    pub fn shown<R: Replies>(&self, source: &Source, from: &R, attempt: usize) -> Vec<u32> {
        let (all, mut out) = (from.wide(self.rows[source.slot(attempt)].shown), vec![0; 256]);
        for i in 0..256 {
            out[i] = all[256 * (attempt / source.slots) + i] as u32;
        }
        out
    }
}

/// g_0 of the run for u, from the last digest of its batch.
pub fn name(group: &Group, source: &Source, digest: &Digest) -> Digest {
    let mut b = group.kid.to_vec();
    b.extend_from_slice(&group.setup);
    b.extend_from_slice(&source.preparers().to_le_bytes());
    b.extend_from_slice(digest);
    seed_engine::name::run(&b)
}
