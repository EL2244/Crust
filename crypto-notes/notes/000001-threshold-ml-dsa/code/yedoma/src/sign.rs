//! The program after the message. Parties and coordinator grow it alike, round by round, from public values.
use crate::Abort;
use crate::count;
use crate::count::Count;
use crate::items::Name;
use crate::key::Group;
use crate::party::HEAD;
use crate::party::START;
use crate::pool::put_short;
use crate::profile::Kind;
use crate::profile::LOW;
use crate::profile::MOST_AT_ONCE;
use crate::profile::Profile;
use crate::profile::panel;
use crate::rule;
use crate::rule::Limits;
use mldsa::Poly;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::keys::Terms;
use seed_engine::program::Check;
use seed_engine::program::Dot;
use seed_engine::program::Early;
use seed_engine::program::Form;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::View;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::run::Run;

/// The kinds of parts, by their numbers.
pub const PARTS: [Kind; 3] = [Kind::Low, Kind::Kept, Kind::Fresh];
/// Coefficients of a nonce.
pub const NONCE: usize = 1280;

/// The positions in the streams of an attempt. Fetch takes one for each part, and the checks one each. Open places
/// draw nothing.
const FETCH: usize = 0;
const CHECK: usize = 3;
const OPEN: usize = 6;

/// The request of a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The online parties.
    pub online: Set,
    /// The approvers.
    pub approvers: Set,
    /// mu.
    pub mu: [u8; 64],
    /// The digest of the formatted message.
    pub message: Digest,
    /// The name of an earlier run whose round of approval serves.
    pub approved: Option<Digest>,
    /// The attempts.
    pub attempts: Vec<Name>,
    /// The gates.
    pub gates: Vec<Name>,
}

/// The part of a Start before its names.
pub struct Head {
    /// The request, with no names yet.
    pub request: Request,
    /// Whether it names a kept approval.
    pub kept: bool,
    /// The counts of attempts and gates.
    pub counts: (usize, usize),
}

impl Head {
    /// Malformed on another length, and on a flag or counts out of range.
    pub fn of(b: &[u8]) -> Result<Head, Abort> {
        if b.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let (count, gates) = (b[HEAD - 2] as usize, b[HEAD - 1] as usize);
        let sizes = (0 < gates) & (gates <= count) & (count <= MOST_AT_ONCE);
        if !sizes | (b[9] > 1) | (b.len() != HEAD + 10 * (count + gates)) {
            return Err(Abort::Malformed);
        }
        let online = Set::from_le_bytes([b[1], b[2], b[3], b[4]]);
        let approvers = Set::from_le_bytes([b[5], b[6], b[7], b[8]]);
        let (mut mu, mut message, approved) = ([0; 64], [0; 64], None);
        mu.copy_from_slice(&b[10..74]);
        message.copy_from_slice(&b[74..138]);
        let request =
            Request { online, approvers, mu, message, approved, attempts: Vec::new(), gates: Vec::new() };
        Ok(Head { request, kept: b[9] == 1, counts: (count, gates) })
    }
}

/// Appends ten bytes for each name.
fn put_shorts(out: &mut Vec<u8>, names: &[Name]) {
    for i in 0..names.len() {
        put_short(out, &names[i]);
    }
}

/// Appends the whole digest and the index of each name.
fn put_names(out: &mut Vec<u8>, names: &[Name]) {
    for i in 0..names.len() {
        out.extend_from_slice(&names[i].batch);
        out.extend_from_slice(&(names[i].index as u16).to_le_bytes());
    }
}

impl Request {
    /// The bytes of its Start.
    pub fn start(&self) -> Vec<u8> {
        let mut out = vec![START];
        out.extend_from_slice(&self.online.to_le_bytes());
        out.extend_from_slice(&self.approvers.to_le_bytes());
        out.push(self.approved.is_some() as u8);
        out.extend_from_slice(&self.mu);
        out.extend_from_slice(&self.message);
        out.extend_from_slice(&[self.attempts.len() as u8, self.gates.len() as u8]);
        put_shorts(&mut out, &self.attempts);
        put_shorts(&mut out, &self.gates);
        out
    }

    /// g_0.
    pub fn name(&self, kid: &Digest, setup: &Digest) -> Digest {
        let mut b = Vec::with_capacity(336 + 66 * (self.attempts.len() + self.gates.len()));
        b.extend_from_slice(kid);
        b.extend_from_slice(setup);
        b.extend_from_slice(&self.online.to_le_bytes());
        b.extend_from_slice(&self.approvers.to_le_bytes());
        b.extend_from_slice(&self.mu);
        b.extend_from_slice(&self.message);
        b.extend_from_slice(&[
            self.approved.is_some() as u8,
            self.attempts.len() as u8,
            self.gates.len() as u8,
        ]);
        b.extend_from_slice(&self.approved.unwrap_or([0; 64]));
        put_names(&mut b, &self.attempts);
        put_names(&mut b, &self.gates);
        seed_engine::name::run(&b)
    }
}

/// What all know of an attempt. The lists go by the kinds of parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    /// The name of its batch.
    pub rid: Digest,
    /// The indexes of its parts in their batches.
    pub index: [usize; 3],
    /// The slots of their bits.
    pub bits: [usize; 3],
    /// The slots of the residues of K and of F.
    pub long: [usize; 2],
}

impl Facts {
    /// The slots of the test of a part whose residues lie in slot s of the engine.
    pub fn held_in(&self, p: &Profile, part: usize, s: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for j in 0..PARTS[part].shape().slots {
            if p.short_slot(self.index[part], j) == s {
                out.push(j);
            }
        }
        out
    }

    /// The slots in which Low and Release have parts, rising.
    pub fn slots(&self) -> Vec<usize> {
        let [a, b] = self.long;
        let (low, high, mut out) = (if a < b { a } else { b }, if a < b { b } else { a }, vec![0]);
        if low > 0 {
            out.push(low);
        }
        if high > low {
            out.push(high);
        }
        out
    }
}

/// What a party gives for a wire. The first number is the attempt, except in Band, which names none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Want {
    /// Lanes of w_1 in a slot: slot, first lane, count.
    Top(usize, usize, usize, usize),
    /// The shifts e of a part in a slot.
    Shifts(usize, usize, usize),
    /// The vectors b of a part in a slot.
    Inner(usize, usize, usize),
    /// The vectors a.
    Outer(usize, usize, usize),
    /// The masks zeta.
    Masks(usize, usize, usize),
    /// The left factors (0), the right factors (1) or the linear part (2) of Mark on a part.
    Mark(usize, usize, usize),
    /// The part of V in a slot: slot, first place, count.
    Low(usize, usize, usize, usize),
    /// The gate on a run of the places in doubt: first, count.
    Band(usize, usize),
    /// The part of z in a slot: slot, first place, count.
    Release(usize, usize, usize, usize),
}

/// The public replies that a party or the coordinator holds.
pub trait Shown {
    /// Bits.
    fn bits(&self, p: Public) -> &[u64];
    /// Residues.
    fn residues(&self, p: Public) -> &[u32];
}

impl Shown for Run {
    fn bits(&self, p: Public) -> &[u64] {
        self.public_bits(p)
    }

    fn residues(&self, p: Public) -> &[u32] {
        self.public_residues(p)
    }
}

impl Shown for Relay {
    fn bits(&self, p: Public) -> &[u64] {
        self.public_bits(p)
    }

    fn residues(&self, p: Public) -> &[u32] {
        self.public_residues(p)
    }
}

/// The places of one part, slot by slot of the engine.
#[derive(Default)]
pub struct Places {
    fetch: Vec<Dot>,
    /// The wires of Fetch.
    pub fetched: Vec<Wire>,
    early: Vec<Early>,
    /// The replies of Shift.
    pub shift: Vec<Public>,
    /// v, by slot of the test.
    pub v: Vec<u32>,
    /// The reply of Mark.
    pub mark: Option<Public>,
}

/// The public state of an attempt in a run.
pub struct Try {
    /// What all know of it.
    pub facts: Facts,
    /// The replies of Top.
    pub top: Vec<Public>,
    /// w_1.
    pub w1: [Poly; 6],
    /// The commitment hash.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: Poly,
    /// The places of its parts.
    pub parts: [Places; 3],
    /// Whether it has no mark so far and has not closed at the count.
    pub alive: bool,
}

/// Writes count lanes of a reply, from lane number lane on, into the digits of places from first on.
pub fn put_lanes(w1: &mut [Poly; 6], bits: &[u64], lane: usize, count: usize, first: usize, places: usize) {
    for l in 0..count {
        let n = first + (lane + l) % places;
        w1[n / 256][n % 256] |= (((bits[l / 64] >> (l % 64)) & 1) as u32) << ((lane + l) / places);
    }
}

/// Writes the replies of Shift in one slot of the engine to these slots of the test.
pub fn put_held(v: &mut [u32], held: &[usize], values: &[u32]) {
    for i in 0..held.len() {
        v[held[i]] = values[i];
    }
}

/// Writes reply number i of Top into w_1.
fn read_piece<S: Shown>(p: &Profile, top: &[Public], i: usize, shown: &S, w1: &mut [Poly; 6]) {
    let (pieces, (first, places)) = (top.len() / p.slots, p.top(i % p.slots));
    let (from, to) = (cut(4 * places, i % pieces, pieces), cut(4 * places, i % pieces + 1, pieces));
    put_lanes(w1, shown.bits(top[i]), from, to - from, first, places);
}

fn read_top<S: Shown>(p: &Profile, top: &[Public], shown: &S, w1: &mut [Poly; 6]) {
    for i in 0..top.len() {
        read_piece(p, top, i, shown, w1);
    }
}

/// v of a part, by slot of the test, from the replies of Shift in the slots of the engine.
fn shifted<S: Shown>(p: &Profile, facts: &Facts, part: usize, shift: &[Public], shown: &S) -> Vec<u32> {
    let mut v = vec![0; PARTS[part].shape().slots];
    for s in 0..shift.len() {
        put_held(&mut v, &facts.held_in(p, part, s), shown.residues(shift[s]));
    }
    v
}

impl Try {
    /// Reads w_1 and forms the challenge. False if SampleInBall runs out of bytes.
    fn hash<S: Shown>(&mut self, p: &Profile, mu: &[u8; 64], shown: &S) -> bool {
        read_top(p, &self.top, shown, &mut self.w1);
        self.c_tilde = mldsa::hash::commitment_hash(MlDsa65, mu, &self.w1);
        let (c, good) = mldsa::sample::try_challenge(MlDsa65, &self.c_tilde);
        self.c = c;
        good
    }

    /// Whether a part has no mark.
    fn clear<S: Shown>(&self, part: usize, shown: &S) -> bool {
        let mark = self.parts[part].mark;
        match mark {
            Some(mark) => shown.bits(mark)[0] == 0,
            None => true,
        }
    }
}

/// The step that was sent last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// Top.
    Top,
    /// Fetch on w (0) or on K and F (1).
    Fetch(usize),
    /// Shift.
    Shift(usize),
    /// Mark.
    Mark(usize),
    /// A round of check 1, 2 or 3 with no other place.
    Check(usize),
    /// Low.
    Low,
    /// Band.
    Band,
    /// Release.
    Release,
}

/// What follows a reply.
pub enum Flow {
    /// The next round, on a longer plan if there is one.
    Send(Option<Box<Plan>>),
    /// The run closes.
    Close,
    /// The reply to Release is in.
    Released,
}

/// A run's program and public state.
pub struct Script {
    program: Program,
    p: Profile,
    limits: Limits,
    online: Set,
    mu: [u8; 64],
    gates: usize,
    done: usize,
    check: Option<Check>,
    /// The step that is sent next or was sent last.
    pub stage: Stage,
    /// The attempts.
    pub tries: Vec<Try>,
    /// The attempt that goes on after the marks.
    pub current: usize,
    /// The checks 1 that have begun.
    pub begun: usize,
    /// The replies of Low, Band or Release.
    pub pieces: Vec<Public>,
    v: Vec<u32>,
    shifts: Vec<i32>,
    /// The result of the count.
    pub count: Count,
    /// The wires that a party gives before the next message.
    pub wants: Vec<(Wire, Want)>,
    /// The attempts whose K is spent with the next message.
    pub spend: Vec<usize>,
    /// Whether the present gate is spent with the next message.
    pub spend_gate: bool,
}

/// The first lane of piece i of count, a multiple of eight.
pub fn cut(total: usize, i: usize, count: usize) -> usize {
    if i == count { total } else { total * i / count / 8 * 8 }
}

/// What a party gives for a piece of Low, Band or Release.
fn wanted(stage: Stage, a: usize, slot: usize, from: usize, count: usize) -> Want {
    match stage {
        Stage::Low => Want::Low(a, slot, from, count),
        Stage::Band => Want::Band(from, count),
        _ => Want::Release(a, slot, from, count),
    }
}

/// The number of places in doubt, if the count asks for Band.
pub fn in_doubt(count: &Count) -> Option<usize> {
    if let Count::Band(_, doubt) = count { Some(doubt.len()) } else { None }
}

/// c t_0.
fn hint_shifts(group: &Group, c: &Poly) -> Vec<i32> {
    let mut out = Vec::with_capacity(LOW);
    for i in 0..6 {
        let t0 = mldsa::round::power2rounds(&group.t[i]).1;
        out.extend_from_slice(&ring::challenge_times(c, &t0));
    }
    out
}

/// A wire in rows of this length.
pub fn plain(wire: Wire, row: usize) -> View {
    View { wire, start: 0, row: row as isize, step: 1 }
}

impl Script {
    /// The program up to Top.
    pub fn new(
        group: &Group,
        terms: &Terms,
        request: &Request,
        facts: &[Facts],
        limits: Limits,
    ) -> Result<(Script, Plan), Abort> {
        let (p, online) = (group.profile, request.online);
        let fixed = p.fixed | !limits.holds(rule::TOP_FROM_ALL);
        let mut s = Script {
            program: Program::run(terms, online, fixed, !p.flat),
            p,
            limits,
            online,
            mu: request.mu,
            gates: request.gates.len(),
            done: 0,
            check: None,
            stage: Stage::Top,
            tries: Vec::with_capacity(facts.len()),
            current: 0,
            begun: 0,
            pieces: Vec::new(),
            v: Vec::new(),
            shifts: Vec::new(),
            count: Count::Closed,
            wants: Vec::new(),
            spend: Vec::new(),
            spend_gate: false,
        };
        #[cfg(feature = "lab")]
        s.program.leave_out(limits.engine);
        #[cfg(feature = "sealed")]
        if p.sealed() {
            s.program.guard(online, false);
        }
        for a in 0..facts.len() {
            s.open_top(facts[a], request.approvers, fixed);
        }
        let plan = s.program.grow()?;
        Ok((s, plan))
    }

    /// The slot, the first lane, the count and the senders of piece i of Top.
    fn piece(&self, i: usize, pieces: usize, approvers: Set, fixed: bool) -> (usize, usize, usize, Set) {
        let (p, count) = (&self.p, 4 * self.p.top(i % self.p.slots).1);
        #[cfg(feature = "sealed")]
        let approvers = if p.sealed() { self.online } else { approvers };
        if pieces > p.slots {
            let from = cut(count, i, pieces);
            (0, from, cut(count, i + 1, pieces) - from, panel(self.online, i, p.f + 1))
        } else if fixed && !p.approval {
            (i, 0, count, approvers)
        } else {
            (i, 0, count, self.online)
        }
    }

    /// Opens piece i of Top.
    fn top_piece(&mut self, a: usize, i: usize, pieces: usize, approvers: Set, fixed: bool) -> Public {
        let (slot, from, count, senders) = self.piece(i, pieces, approvers, fixed);
        self.program.turn_to(slot);
        let w = self.want(Ring::Bit, count, Want::Top(a, slot, from, count));
        self.program.open(Form::linear(w), senders, 0)
    }

    fn top_pieces(&mut self, a: usize, pieces: usize, approvers: Set, fixed: bool) -> Vec<Public> {
        let mut out = Vec::with_capacity(pieces);
        for i in 0..pieces {
            out.push(self.top_piece(a, i, pieces, approvers, fixed));
        }
        out
    }

    /// Top on the next attempt.
    fn open_top(&mut self, facts: Facts, approvers: Set, fixed: bool) {
        let a = self.tries.len();
        self.program.named(a, OPEN);
        self.program.pack(self.p.slots > 1);
        let pieces = if self.p.approval & (self.p.slots == 1) { self.p.t } else { self.p.slots };
        let top = self.top_pieces(a, pieces, approvers, fixed);
        self.program.pack(false);
        self.program.tag(rule::TOP_ROWS);
        let parts = [Places::default(), Places::default(), Places::default()];
        let (w1, c_tilde, c) = ([[0; 256]; 6], [0; 64], [0; 256]);
        self.tries.push(Try { facts, top, w1, c_tilde, c, parts, alive: true });
    }

    fn want(&mut self, ring: Ring, count: usize, what: Want) -> Wire {
        let w = self.program.given(ring, count, self.done, 0);
        self.wants.push((w, what));
        w
    }

    /// The number of the gate that the present attempt reads.
    pub fn gate(&self) -> usize {
        if self.limits.holds(rule::NEXT_GATE) { self.begun - 1 } else { 0 }
    }

    /// The last round whose reply is in.
    #[cfg(feature = "lab")]
    pub fn done(&self) -> usize {
        self.done
    }

    fn single(&self) -> bool {
        self.tries.len() == 1
    }

    /// The pairs of a living attempt and a part of this side.
    fn living(&self, side: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for a in 0..self.tries.len() {
            if self.tries[a].alive {
                out.push((a, side));
            }
            if self.tries[a].alive && side == 1 {
                out.push((a, 2));
            }
        }
        out
    }

    /// Reads w_1 and forms the challenge. False if SampleInBall runs out of bytes.
    fn hash<S: Shown>(&mut self, shown: &S) -> bool {
        let mut whole = true;
        for a in 0..self.tries.len() {
            whole &= self.tries[a].hash(&self.p, &self.mu, shown);
        }
        whole
    }

    /// The wires of Fetch on a part in slot s, and its place if keep is set.
    fn fetch_in(&mut self, a: usize, part: usize, s: usize, keep: bool) {
        let (shape, cols) = (PARTS[part].shape(), self.tries[a].facts.held_in(&self.p, part, s).len());
        let (rows, inner) = (shape.rows(), 1 << shape.inner);
        self.program.turn_to(s);
        let e = self.want(Ring::Short, shape.places, Want::Shifts(a, part, s));
        let b = self.want(Ring::Short, cols * inner, Want::Inner(a, part, s));
        let dot = Dot { left: plain(e, inner), right: plain(b, inner), outer: 1, rows, cols, inner };
        self.tries[a].parts[part].fetch.push(dot);
        if keep {
            let y = self.program.keep_dot(dot, self.online, self.done);
            self.tries[a].parts[part].fetched.push(y);
        }
    }

    /// The same in all slots.
    fn fetch(&mut self, a: usize, part: usize, keep: bool) {
        self.program.named(a, FETCH + part);
        for s in 0..self.p.slots {
            self.fetch_in(a, part, s, keep);
        }
        self.program.tag(rule::FETCH_ROWS);
    }

    /// Shift on a part, on the wires of Fetch or, among 3f + 1, ahead of them.
    fn shift(&mut self, a: usize, part: usize) {
        if self.p.flat {
            self.fetch(a, part, false);
        }
        self.program.named(a, OPEN);
        for s in 0..self.p.slots {
            self.shift_in(a, part, s);
        }
        self.program.tag(rule::SHIFT_ROWS);
    }

    /// The same in slot s.
    fn shift_in(&mut self, a: usize, part: usize, s: usize) {
        let fetch = self.tries[a].parts[part].fetch[s];
        self.program.turn_to(s);
        let left = plain(self.want(Ring::Short, fetch.rows * fetch.cols, Want::Outer(a, part, s)), 0);
        let zeta = self.want(Ring::Short, fetch.cols, Want::Masks(a, part, s));
        if self.p.flat {
            let (early, v) = self.program.early(left, fetch, zeta, self.done + 1);
            self.tries[a].parts[part].early.push(early);
            self.tries[a].parts[part].shift.push(v);
        } else {
            let (right, outer, inner) =
                (plain(self.tries[a].parts[part].fetched[s], 0), fetch.cols, fetch.rows);
            let dot = Dot { left, right, outer, rows: 1, cols: 1, inner };
            let v = self.program.open_dot(dot, Some(zeta), self.online, self.done);
            self.tries[a].parts[part].shift.push(v);
        }
    }

    /// The kept places of Fetch on one part, after its early places.
    fn keep_late(&mut self, a: usize, part: usize) {
        self.program.named(a, FETCH + part);
        for s in 0..self.p.slots {
            self.program.turn_to(s);
            let y = self.program.late(self.tries[a].parts[part].early[s], self.done);
            self.tries[a].parts[part].fetched.push(y);
        }
    }

    /// Fetch after Shift, among 3f + 1.
    fn late(&mut self, side: usize) {
        let all = self.living(side);
        self.program.pack(self.p.slots > 1);
        for i in 0..all.len() {
            self.keep_late(all[i].0, all[i].1);
        }
        self.program.pack(false);
        self.program.tag(rule::FETCH_ROWS);
    }

    fn mark<S: Shown>(&mut self, a: usize, part: usize, shown: &S) {
        let (count, facts) = (PARTS[part].shape().slots, self.tries[a].facts);
        let v = shifted(&self.p, &facts, part, &self.tries[a].parts[part].shift, shown);
        self.tries[a].parts[part].v = v;
        self.program.named(a, OPEN);
        self.program.turn_to(facts.bits[part]);
        let left = plain(self.want(Ring::Bit, 3 * count, Want::Mark(a, part, 0)), 0);
        let right = plain(self.want(Ring::Bit, 3 * count, Want::Mark(a, part, 1)), 0);
        let linear = self.want(Ring::Bit, count, Want::Mark(a, part, 2));
        let dot = Dot { left, right, outer: count, rows: 1, cols: 1, inner: 3 };
        let mark = self.program.open_dot(dot, Some(linear), self.online, self.done);
        self.tries[a].parts[part].mark = Some(mark);
        self.program.tag(rule::MARK_ROWS);
    }

    /// Leaves out the attempts with a mark on this side, and tells whether one is left.
    fn filter<S: Shown>(&mut self, side: usize, shown: &S) -> bool {
        let all = self.living(side);
        for i in 0..all.len() {
            let (a, part) = all[i];
            let clear = self.tries[a].clear(part, shown);
            self.tries[a].alive &= clear;
        }
        !self.living(0).is_empty()
    }

    /// A check on the rows of the present attempt.
    fn check(&mut self, number: usize) {
        self.program.named(self.current, CHECK + number - 1);
        self.check = Some(self.program.check(self.done));
        self.program.tag(rule::CHECKS[number - 1]);
    }

    /// Check 1 on the first living attempt. False if there is none, or no gate for it.
    fn begin(&mut self) -> bool {
        let all = self.living(0);
        if all.is_empty() || (self.begun == self.gates && self.limits.holds(rule::NEXT_GATE)) {
            return false;
        }
        self.current = all[0].0;
        self.begun += 1;
        self.check(1);
        true
    }

    /// Whether the Verdict of the last check is still to be answered.
    fn waits(&self) -> bool {
        match self.check {
            Some(check) => self.done < self.program.verdict(check),
            None => false,
        }
    }

    /// The wires of a piece, one for each slot, or none if the piece is empty.
    fn parts(&mut self, stage: Stage, slots: &[usize], from: usize, count: usize) -> Vec<Wire> {
        let mut out = Vec::new();
        for k in 0..slots.len() {
            self.program.turn_to(slots[k]);
            if count > 0 {
                let what = wanted(stage, self.current, slots[k], from, count);
                out.push(self.want(Ring::Residue, count, what));
            }
        }
        out
    }

    /// Opens piece i, if it is not empty.
    fn open_piece(&mut self, i: usize, parts: &[Wire]) {
        let senders = panel(self.online, i, self.p.f + 1);
        self.program.turn_to(0);
        if parts.len() == 1 {
            self.pieces.push(self.program.open(Form::linear(parts[0]), senders, self.done));
        } else if parts.len() > 1 {
            self.pieces.push(self.program.open_parts(parts, senders, self.done));
        }
    }

    /// Opens a vector modulo q in pieces, each by a panel in turn.
    fn open(&mut self, stage: Stage, total: usize) {
        let (a, t) = (self.current, self.p.t);
        let slots = if stage == Stage::Band { vec![0] } else { self.tries[a].facts.slots() };
        self.program.named(a, OPEN);
        self.pieces.clear();
        for i in 0..t {
            let from = cut(total, i, t);
            let parts = self.parts(stage, &slots, from, cut(total, i + 1, t) - from);
            self.open_piece(i, &parts);
        }
        self.program.tag(0);
        self.stage = stage;
    }

    /// The values of the pieces.
    pub fn opened<S: Shown>(&self, shown: &S) -> Vec<u32> {
        let mut out = Vec::new();
        for i in 0..self.pieces.len() {
            out.extend_from_slice(shown.residues(self.pieces[i]));
        }
        out
    }

    /// Seals Low where the Verdict of check 1 has not spent the gate.
    #[cfg(feature = "sealed")]
    fn seal_low(&mut self, on: bool) {
        if self.p.sealed() && self.p.flat && self.p.fixed && self.limits.holds(crate::sealed::SEAL_LOW) {
            self.program.seal(on);
        }
    }

    /// The step after check number, once its Verdict is answered.
    fn after(&mut self, number: usize) {
        self.stage = Stage::Check(number);
        if self.waits() {
            return;
        }
        if number == 1 {
            self.spend_gate = true;
            #[cfg(feature = "sealed")]
            self.seal_low(true);
            self.open(Stage::Low, LOW);
            #[cfg(feature = "sealed")]
            self.seal_low(false);
            if self.p.flat && self.single() {
                self.late(1);
            }
        } else if let (Some(doubt), 2) = (in_doubt(&self.count), number) {
            self.open(Stage::Band, doubt);
        } else {
            self.open(Stage::Release, NONCE);
        }
    }

    /// The present attempt closes at the count, and the next one goes on.
    fn pass_on(&mut self) -> bool {
        self.tries[self.current].alive = false;
        let more = self.begin();
        if more {
            self.after(1);
        }
        more
    }

    fn count<S: Shown>(&mut self, group: &Group, shown: &S) {
        self.v = self.opened(shown);
        self.shifts = hint_shifts(group, &self.tries[self.current].c);
        let (w1, range) = (self.tries[self.current].w1.as_flattened(), self.p.gate_range());
        self.count = count::count(&self.v, &self.shifts, w1, range, self.limits.hints);
    }

    fn band<S: Shown>(&self, shown: &S) -> bool {
        let Count::Band(sure, doubt) = &self.count else { return false };
        let view = (&self.v[..], &self.shifts[..], self.tries[self.current].w1.as_flattened());
        count::band(view, (*sure, doubt), &self.opened(shown), self.p.gate_range(), self.limits.hints)
    }

    /// The first step on a side: Fetch, or Shift among 3f + 1. It spends the parts K that it reads.
    fn enter(&mut self, side: usize) {
        let all = self.living(side);
        for i in 0..all.len() {
            let (a, part) = all[i];
            if part == 1 {
                self.spend.push(a);
            }
            if self.p.flat {
                self.shift(a, part);
            } else {
                self.fetch(a, part, true);
            }
        }
        if self.p.flat && side == 1 {
            self.late(0);
        }
        self.stage = if self.p.flat { Stage::Shift(side) } else { Stage::Fetch(side) };
    }

    /// Shift after Fetch.
    fn shifts(&mut self, side: usize) {
        let all = self.living(side);
        for i in 0..all.len() {
            self.shift(all[i].0, all[i].1);
        }
        self.stage = Stage::Shift(side);
    }

    fn mark_all<S: Shown>(&mut self, all: &[(usize, usize)], shown: &S) {
        for i in 0..all.len() {
            self.mark(all[i].0, all[i].1, shown);
        }
    }

    /// Mark, with check 1 beside it on side 1 if there is one attempt. False if the run closes.
    fn marks<S: Shown>(&mut self, side: usize, shown: &S) -> bool {
        let (flat, single) = (self.p.flat, self.single());
        let (all, beside) = (self.living(side), side == 1 && single);
        if beside && flat && !self.begin() {
            return false;
        }
        self.mark_all(&all, shown);
        if beside && !flat && !self.begin() {
            return false;
        }
        if side == 1 && flat && !single {
            self.late(1);
        }
        self.stage = Stage::Mark(side);
        true
    }

    /// After the marks on a side.
    fn marked<S: Shown>(&mut self, side: usize, shown: &S) -> bool {
        if !self.filter((side > 0) as usize, shown) {
            return false;
        }
        if side == 0 {
            self.enter(1);
            return true;
        }
        if !self.single() && !self.begin() {
            return false;
        }
        self.after(1);
        true
    }

    /// After Low (check 2) or Band (check 3): the next check if the attempt goes on, and else the next attempt.
    fn counted(&mut self, goes: bool, number: usize) -> bool {
        if !goes {
            return self.pass_on();
        }
        self.check(number);
        self.after(number);
        true
    }

    /// Whether the run goes on, with the places of its next round.
    fn step<S: Shown>(&mut self, group: &Group, shown: &S) -> bool {
        match self.stage {
            Stage::Top => {
                let whole = self.hash(shown);
                if whole {
                    self.enter(0);
                }
                whole
            }
            Stage::Fetch(side) => {
                self.shifts(side);
                true
            }
            Stage::Shift(side) => self.marks(side, shown),
            Stage::Mark(side) => self.marked(side, shown),
            Stage::Check(number) => {
                self.after(number);
                true
            }
            Stage::Low => {
                self.count(group, shown);
                self.counted(!matches!(self.count, Count::Closed), 2)
            }
            Stage::Band => {
                let goes = self.band(shown);
                self.counted(goes, 3)
            }
            Stage::Release => false,
        }
    }

    /// Whether the next message holds the Verdict of check 1, where this spends the gate.
    fn spends(&self) -> bool {
        let first = matches!(self.stage, Stage::Mark(1) | Stage::Check(1)) && !(self.p.flat && self.p.fixed);
        match self.check {
            Some(check) if first => self.program.verdict(check) == self.done + 1,
            _ => false,
        }
    }

    /// Takes the public values of the reply to the last round.
    pub fn next<S: Shown>(&mut self, group: &Group, shown: &S) -> Result<Flow, Abort> {
        self.done += 1;
        self.wants.clear();
        self.spend.clear();
        self.spend_gate = false;
        if self.stage == Stage::Release {
            return Ok(Flow::Released);
        }
        let before = self.check;
        if !self.step(group, shown) {
            return Ok(Flow::Close);
        }
        self.spend_gate |= self.spends();
        if self.wants.is_empty() && self.check == before {
            Ok(Flow::Send(None))
        } else {
            Ok(Flow::Send(Some(Box::new(self.program.grow()?))))
        }
    }
}
