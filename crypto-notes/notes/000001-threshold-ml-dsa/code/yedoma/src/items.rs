//! What a batch leaves in memory, and the body of its request.
use crate::Abort;
use crate::profile::Kind;
use crate::profile::MOST;
use crate::profile::Profile;
use seed_engine::Set;
use seed_engine::hash::Digest;
use zeroize::Zeroize;

/// The name of an item: the last digest of the batch that made it, and its index there. New parts K come first, then
/// new parts F, attempts and gates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name {
    /// The last digest.
    pub batch: Digest,
    /// The index.
    pub index: usize,
}

/// What an item keeps for life.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Origin {
    /// The name of its batch.
    pub rid: Digest,
    /// Its index there.
    pub index: usize,
    /// The preparers.
    pub preparers: Set,
    /// The online set that the batch has named, or 0.
    pub online: Set,
}

/// A preparer's points of the J slots of a part. Vectors of bits hold m planes, as in the engine. The residues of slot j
/// lie in the engine's slot Profile::short_slot(index, j).
pub struct Near {
    /// The engine's slot of the bits.
    pub slot: usize,
    /// a_j[h] at rows j + h.
    pub a: Vec<u32>,
    /// b_j[iota] at 2^inner j + iota.
    pub b: Vec<u32>,
    /// zeta_j.
    pub zeta: Vec<u32>,
    /// lambda_j.
    pub lambda: Vec<u64>,
    /// A_j[h] at lane J h + j.
    pub high: Vec<u64>,
    /// B_j[l] at lane J l + j.
    pub low: Vec<u64>,
}

impl Drop for Near {
    fn drop(&mut self) {
        self.a.zeroize();
        self.b.zeroize();
        self.zeta.zeroize();
        self.lambda.zeroize();
        self.high.zeroize();
        self.low.zeroize();
    }
}

/// What all know of a part of a nonce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct New {
    /// With leaders, the rank of the first leader among the preparers. Else 0.
    pub turn: usize,
    /// The engine's slot of its residues modulo q.
    pub slot: usize,
}

/// A part of a nonce.
pub struct Part {
    /// Its origin.
    pub origin: Origin,
    /// K or F.
    pub kind: Kind,
    /// Its turn and slot.
    pub new: New,
    /// The points of y.
    pub y: Vec<u32>,
    /// With leaders, the points of xi_d for each leader.
    pub summands: Vec<Vec<u32>>,
    /// With leaders, the values of the summand that this party knows: its own xi_d, or y less all xi_d.
    pub own: Vec<u32>,
    /// Its slots.
    pub near: Near,
}

impl Drop for Part {
    fn drop(&mut self) {
        self.y.zeroize();
        self.summands.zeroize();
        self.own.zeroize();
    }
}

/// The low part of an attempt.
pub struct Low {
    /// Its origin.
    pub origin: Origin,
    /// For each slot s of the engine, the points of the bits of w_1 on the places Profile::top(s), digit by digit.
    pub w1: Vec<Vec<u64>>,
    /// Its slots.
    pub near: Near,
}

impl Drop for Low {
    fn drop(&mut self) {
        self.w1.zeroize();
    }
}

/// A gate, in slot 0.
pub struct Gate {
    /// Its origin.
    pub origin: Origin,
    /// The points of m'.
    pub m: Vec<u32>,
}

impl Drop for Gate {
    fn drop(&mut self) {
        self.m.zeroize();
    }
}

/// A part that an attempt names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Named {
    /// A new part, by its number among those of its kind.
    New(usize),
    /// A carried part.
    Carried(Name),
}

/// The body of a request for a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Order {
    /// The online set, or 0 if the batch names none.
    pub online: Set,
    /// The new parts K.
    pub kept: Vec<New>,
    /// The new parts F.
    pub fresh: Vec<New>,
    /// For each attempt its parts K and F.
    pub attempts: Vec<[Named; 2]>,
    /// The new gates.
    pub gates: usize,
}

/// The kinds of the two parts of an attempt.
const SIDES: [Kind; 2] = [Kind::Kept, Kind::Fresh];

/// The first place of a digest in a list, or its length.
fn place(list: &[Digest], x: &Digest) -> usize {
    let mut out = list.len();
    for i in 0..list.len() {
        if out == list.len() && list[i] == *x {
            out = i;
        }
    }
    out
}

fn put_digests(out: &mut Vec<u8>, list: &[Digest]) {
    for i in 0..list.len() {
        out.extend_from_slice(&list[i]);
    }
}

fn put_new(out: &mut Vec<u8>, list: &[New]) {
    for i in 0..list.len() {
        out.extend_from_slice(&[list[i].turn as u8, list[i].slot as u8]);
    }
}

/// The three bytes of a named part.
fn entry(named: Named, batches: &[Digest]) -> [u8; 3] {
    let (from, index) = match named {
        Named::New(x) => (0, x),
        Named::Carried(name) => (place(batches, &name.batch) + 1, name.index),
    };
    [from as u8, index as u8, (index >> 8) as u8]
}

/// count new parts from byte at on.
fn take_new(body: &[u8], at: usize, count: usize) -> Vec<New> {
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        out.push(New { turn: body[at + 2 * i] as usize, slot: body[at + 2 * i + 1] as usize });
    }
    out
}

/// The part that the three bytes from at on name, among this many new parts, and whether its numbers lie in range.
fn take_named(body: &[u8], at: usize, new: usize) -> (Named, bool) {
    let (b, index, listed) =
        (body[at] as usize, body[at + 1] as usize + 256 * body[at + 2] as usize, body[8] as usize);
    if b == 0 || b > listed {
        return (Named::New(index), b == 0 && index < new);
    }
    let mut name = Name { batch: [0; 64], index };
    name.batch.copy_from_slice(&body[9 + 64 * (b - 1)..9 + 64 * b]);
    (Named::Carried(name), index < 4 * MOST)
}

/// count attempts from byte at on, and whether all numbers lie in range.
fn take_attempts(body: &[u8], at: usize, count: usize, new: [usize; 2]) -> (Vec<[Named; 2]>, bool) {
    let (mut out, mut good) = (Vec::with_capacity(count), true);
    for k in 0..count {
        let (kept, fresh) = (take_named(body, at + 6 * k, new[0]), take_named(body, at + 6 * k + 3, new[1]));
        good &= kept.1 && fresh.1;
        out.push([kept.0, fresh.0]);
    }
    (out, good)
}

/// Whether there are M preparers, and T of them are named as online if the profile asks for it, and else none.
fn sets(profile: &Profile, preparers: Set, online: Set) -> bool {
    let size = if profile.fixed & (profile.t < profile.m) { profile.t } else { 0 };
    (preparers.count_ones() as usize == profile.m)
        & (online & !preparers == 0)
        & (online.count_ones() as usize == size)
}

/// Whether both parts of attempt k among count have one turn and, unless there are leaders, the slot of its bits.
fn pair(profile: &Profile, all: &[New], k: usize, count: usize) -> bool {
    let (slot, a, b) = (profile.bit_slot(k, count), all[2 * k], all[2 * k + 1]);
    (a.turn == b.turn) & ((profile.code().leaders() > 0) | ((a.slot == slot) & (b.slot == slot)))
}

fn pairs(profile: &Profile, all: &[New], count: usize) -> bool {
    let mut good = true;
    for k in 0..count {
        good &= pair(profile, all, k, count);
    }
    good
}

fn nth(list: &[New], at: usize) -> Option<New> {
    if at < list.len() { Some(list[at]) } else { None }
}

/// Whether all turns and slots lie under these numbers.
fn within(list: &[New], turns: usize, slots: usize) -> bool {
    let mut good = true;
    for i in 0..list.len() {
        good &= list[i].turn < turns && list[i].slot < slots;
    }
    good
}

impl Order {
    /// The index of new part i of a kind, or of attempt i.
    pub fn index(&self, kind: Kind, i: usize) -> usize {
        match kind {
            Kind::Kept => i,
            Kind::Fresh => self.kept.len() + i,
            Kind::Low => self.kept.len() + self.fresh.len() + i,
        }
    }

    /// The index of gate i.
    pub fn gate(&self, i: usize) -> usize {
        self.index(Kind::Low, self.attempts.len() + i)
    }

    /// The name of part K (side 0) or F (side 1) of attempt k, in the batch with this last digest.
    pub fn name(&self, batch: &Digest, k: usize, side: usize) -> Name {
        let named = self.attempts[k][side];
        match named {
            Named::New(x) => Name { batch: *batch, index: self.index(SIDES[side], x) },
            Named::Carried(name) => name,
        }
    }

    /// The carried parts with their kinds, in the order of the request.
    pub fn carried(&self) -> Vec<(Name, Kind)> {
        let mut out = Vec::new();
        for i in 0..2 * self.attempts.len() {
            let named = self.attempts[i / 2][i % 2];
            if let Named::Carried(name) = named {
                out.push((name, SIDES[i % 2]));
            }
        }
        out
    }

    /// The batches of the carried parts, in the order in which they are first named.
    pub fn batches(&self) -> Vec<Digest> {
        let (carried, mut out) = (self.carried(), Vec::new());
        for i in 0..carried.len() {
            if place(&out, &carried[i].0.batch) == out.len() {
                out.push(carried[i].0.batch);
            }
        }
        out
    }

    /// The bytes.
    pub fn encode(&self) -> Vec<u8> {
        let (batches, mut out) = (self.batches(), self.online.to_le_bytes().to_vec());
        let (kept, fresh, count) = (self.kept.len() as u8, self.fresh.len() as u8, self.attempts.len() as u8);
        out.extend_from_slice(&[kept, fresh, count, self.gates as u8, batches.len() as u8]);
        put_digests(&mut out, &batches);
        put_new(&mut out, &self.kept);
        put_new(&mut out, &self.fresh);
        for i in 0..2 * self.attempts.len() {
            out.extend_from_slice(&entry(self.attempts[i / 2][i % 2], &batches));
        }
        out
    }

    /// Whether a part is named twice. A new part is known by its kind and number, and a carried part by its name alone.
    fn twice(&self) -> bool {
        let mut out = false;
        for i in 0..2 * self.attempts.len() {
            for k in 0..i {
                let (a, b) = (self.attempts[i / 2][i % 2], self.attempts[k / 2][k % 2]);
                out |= a == b && (i % 2 == k % 2 || matches!(a, Named::Carried(_)));
            }
        }
        out
    }

    /// From the body of a request, with all tests on its form.
    pub fn decode(profile: &Profile, preparers: Set, body: &[u8]) -> Result<Order, Abort> {
        if body.len() < 9 {
            return Err(Abort::Malformed);
        }
        let (kept, fresh, count) = (body[4] as usize, body[5] as usize, body[6] as usize);
        let (gates, listed) = (body[7] as usize, body[8] as usize);
        let (parts, named) = (9 + 64 * listed, 9 + 64 * listed + 2 * (kept + fresh));
        let sizes = (kept <= MOST) & (fresh <= MOST) & (count <= MOST) & (gates <= MOST);
        if !sizes | (kept + fresh + count + gates == 0) | (body.len() != named + 6 * count) {
            return Err(Abort::Malformed);
        }
        let online = Set::from_le_bytes([body[0], body[1], body[2], body[3]]);
        let (attempts, good) = take_attempts(body, named, count, [kept, fresh]);
        let (fresh, kept) = (take_new(body, parts + 2 * kept, fresh), take_new(body, parts, kept));
        let order = Order { online, kept, fresh, attempts, gates };
        // Only the one form of an order encodes to these bytes again.
        if !good | order.twice() | (order.encode() != body) {
            return Err(Abort::Malformed);
        }
        if sets(profile, preparers, online) { Ok(order) } else { Err(Abort::Order) }
    }

    /// What all know of a part on this side of an attempt, where next counts the carried parts before it.
    fn look(&self, named: Named, side: usize, carried: &[New], next: usize) -> Option<New> {
        match named {
            Named::New(x) if side == 0 => nth(&self.kept, x),
            Named::New(x) => nth(&self.fresh, x),
            Named::Carried(_) => nth(carried, next),
        }
    }

    /// What all know of the parts of all attempts, K before F, and whether these are there and use up carried.
    fn known(&self, carried: &[New]) -> (Vec<New>, bool) {
        let (mut out, mut good, mut next) = (Vec::new(), true, 0);
        for i in 0..2 * self.attempts.len() {
            let named = self.attempts[i / 2][i % 2];
            let found = self.look(named, i % 2, carried, next);
            good &= found.is_some();
            next += matches!(named, Named::Carried(_)) as usize;
            out.push(found.unwrap_or(New { turn: 0, slot: 0 }));
        }
        (out, good && next == carried.len())
    }

    /// Order unless the turns and slots of the parts fit their attempts. carried holds what all know of the carried
    /// parts, in the order of the request.
    pub fn fits(&self, profile: &Profile, carried: &[New]) -> Result<(), Abort> {
        let leaders = profile.code().leaders() > 0;
        let (turns, slots) = if leaders { (profile.m, 1) } else { (1, profile.slots) };
        let (all, found) = self.known(carried);
        let new = within(&self.kept, turns, slots) & within(&self.fresh, turns, slots);
        let good = found & new & pairs(profile, &all, self.attempts.len());
        if good { Ok(()) } else { Err(Abort::Order) }
    }

    /// What the parties take from memory for the name of the batch, from the origins of the carried parts.
    pub fn held(&self, carried: &[(Origin, New)]) -> Vec<u8> {
        let mut out = Vec::with_capacity(66 * carried.len());
        for i in 0..carried.len() {
            out.extend_from_slice(&carried[i].0.rid);
            out.extend_from_slice(&[carried[i].1.turn as u8, carried[i].1.slot as u8]);
        }
        out
    }
}

/// What a preparer holds when a batch passes. None stands for a part or attempt that gives no output.
pub struct Made {
    /// The last digest of the batch.
    pub digest: Digest,
    /// The new parts K.
    pub kept: Vec<Option<Part>>,
    /// The new parts F.
    pub fresh: Vec<Option<Part>>,
    /// The low parts of the attempts.
    pub attempts: Vec<Option<Low>>,
    /// The gates.
    pub gates: Vec<Gate>,
}

/// What the coordinator holds when a batch ends: which parts and attempts give an output.
pub struct Seen {
    /// The name of the batch.
    pub rid: Digest,
    /// Its last digest.
    pub digest: Digest,
    /// The new parts K.
    pub kept: Vec<bool>,
    /// The new parts F.
    pub fresh: Vec<bool>,
    /// The attempts.
    pub attempts: Vec<bool>,
}
