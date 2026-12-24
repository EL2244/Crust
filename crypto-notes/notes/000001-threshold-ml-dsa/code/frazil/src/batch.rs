//! A batch: its program, and the values that a preparer computes between its rounds.
#[cfg(feature = "levers")]
pub mod levers;

use crate::Abort;
use crate::draw;
use crate::draw::Drawn;
use crate::draw::Modulus;
use crate::items::Attempt;
use crate::items::Kit;
use crate::items::Made;
use crate::items::Nonce;
use crate::items::Order;
use crate::items::in_slot;
use crate::key::Share;
use crate::profile::BOTH;
use crate::profile::CIRCLE;
use crate::profile::Form::Two;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::rule;
use crate::tables;
use crate::tables::Gates;
use crate::tables::Terms as Sum;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::lifts;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;

/// A program whose products all preparers send.
pub struct Builder {
    /// The program.
    pub program: Program,
    /// The senders of products.
    pub all: Set,
    /// Whether verdict bits open under given masks.
    pub fixed: bool,
    /// These places.
    pub opened: Vec<Public>,
}

impl Gates for Builder {
    type Bits = Wire;

    fn sum(&mut self, parts: &[Wire], one: bool) -> Wire {
        self.program.sum_of(parts, one)
    }

    fn keep(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        self.program.keep(Form { products, linear, star: None }, self.all, 0)
    }

    fn last(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        if !self.fixed {
            return self.keep(products, linear);
        }
        let mask = self.program.given(Ring::Bit, self.program.count(products[0].0), 0, 0);
        let linear = Some(if let Some(x) = linear { self.program.sum_of(&[x, mask], false) } else { mask });
        self.opened.push(self.program.open(Form { products, linear, star: None }, self.all, 0));
        mask
    }
}

/// A lifted bit.
#[derive(Clone, Copy)]
pub struct Lift {
    /// The drawn value.
    pub drawn: Wire,
    /// Its opened square, which a value modulo 2 does not need.
    pub square: Option<Public>,
    /// The reply of the place that keeps a bit under it.
    pub kept: Option<Public>,
}

/// The wires of the nonces of one slot.
pub struct Nonces {
    /// For each part the bits of a place and then its sign, or on adders the top sum and then its carries.
    pub lifts: [Vec<Lift>; 2],
    /// x_1 and 2 x_2, nonce by nonce.
    pub x: Wire,
    /// The key.
    pub key: Wire,
    /// Minus r.
    pub minus: Wire,
    /// u - r.
    pub shown: Public,
    /// For each part what adders read and open.
    #[cfg(feature = "levers")]
    pub added: [levers::Added; 2],
}

/// The wires of the kits of one slot, with one lane for each.
pub struct Kits {
    /// The bits of o.
    pub circle: Vec<Lift>,
    /// The bits of the low part of the coin.
    pub low: Vec<Lift>,
    /// o less the low part and the scaled mask.
    pub covered: Wire,
    /// Its reply.
    pub shown: Public,
    /// The verdict bits, or with fixed signers their masks.
    pub verdicts: Vec<Wire>,
    /// Then each bit plus its mask.
    pub opened: Vec<Public>,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The slots that hold a nonce.
    pub nonces: Vec<Nonces>,
    /// The slots that hold a kit.
    pub kits: Vec<Kits>,
    /// In two rounds, for each attempt g_0 Gamma - gamma and its reply.
    pub gammas: Vec<(Wire, Public)>,
}

impl Builder {
    fn bits(&mut self, count: usize, lanes: usize) -> Vec<Wire> {
        let mut out = Vec::with_capacity(count);
        for _ in 0..count {
            out.push(self.program.source(Family::All, Ring::Bit, lanes));
        }
        out
    }

    fn lift(&mut self, n: usize, lanes: usize) -> Lift {
        let drawn = self.program.source(Family::All, Ring::Z(n), lanes);
        if n > 1 {
            let square = self.program.open(Form::product(drawn, drawn, Some(drawn)), self.all, 0);
            Lift { drawn, square: Some(square), kept: None }
        } else {
            Lift { drawn, square: None, kept: None }
        }
    }

    /// Lifts modulo 2^n, 2^(n - 1) and on, count of them.
    fn lifts(&mut self, n: usize, count: usize, lanes: usize) -> Vec<Lift> {
        let mut out = Vec::with_capacity(count + 1);
        for i in 0..count {
            out.push(self.lift(n - i, lanes));
        }
        out
    }

    /// Keeps a sum, with a further term, under a drawn value.
    fn keep_under(&mut self, sum: Sum<Wire>, further: Option<Wire>, drawn: Wire) -> Public {
        let (products, linear) = sum.form(self, further);
        self.program.keep_under(Form { products, linear, star: None }, self.all, 0, drawn).1
    }

    /// Keeps each sum under the lift at its place, from place at on. It gives the last round.
    fn under(
        &mut self,
        mut sums: Vec<Sum<Wire>>,
        further: Option<Wire>,
        lifts: &mut [Lift],
        at: usize,
    ) -> usize {
        let (mut ready, mut i) = (0, at);
        sums.reverse();
        while let Some(sum) = sums.pop() {
            let reply = self.keep_under(sum, further, lifts[i].drawn);
            (lifts[i].kept, ready, i) = (Some(reply), ready.max(self.program.ready_public(reply)), i + 1);
        }
        ready
    }

    /// The forms of the bits of a magnitude of part a.
    fn magnitude(&mut self, p: &Profile, short: bool, a: usize, fair: &[Wire]) -> Vec<Sum<Wire>> {
        let k = tables::constants(p.row);
        let width = k.cells[a].index();
        if short {
            tables::alias(self, &k.cells[a], &tables::digits(width), &fair[..width], &fair[width..])
        } else {
            tables::rows(self, &k.rows[a], &fair[..width - 1], &fair[width - 1..])
        }
    }

    /// The lifts of part a, and the round of their last reply.
    fn part(&mut self, p: &Profile, short: bool, a: usize, lanes: usize, sign: usize) -> (Vec<Lift>, usize) {
        let k = tables::constants(p.row);
        let width = k.cells[a].index();
        let fair = self.bits(width + k.cells[a].bits, lanes);
        let mut lifts = self.lifts(p.ring(a), width, lanes);
        lifts.push(self.lift(p.ring(a) - sign, lanes));
        let sums = self.magnitude(p, short, a, &fair);
        let sign = self.program.low(lifts[width].drawn);
        let ready = self.under(sums, Some(sign), &mut lifts, 0);
        (lifts, ready)
    }

    public_under! {
        "inner",
        /// The lifted bits of both parts of count nonces.
        fn lifted(&mut self, p: &Profile, short: bool, count: usize) -> [Vec<Lift>; 2] {
            let first = self.part(p, short, 0, PLACES[0] * count, 0).0;
            [first, self.part(p, short, 1, PLACES[1] * count, 0).0]
        }
    }

    fn nonces(&mut self, p: &Profile, short: bool, count: usize, sign: usize) -> Nonces {
        let (first, early) = self.part(p, short, 0, PLACES[0] * count, sign);
        let (second, late) = self.part(p, short, 1, PLACES[1] * count, sign);
        let ring = Ring::Z(p.ring(0));
        let x = self.program.given(ring, BOTH * count, early.max(late), 0);
        let key = self.program.given(ring, BOTH, 0, 0);
        let minus = self.program.given(ring, 256 * count, 0, 0);
        let form = Form { products: Vec::new(), linear: Some(minus), star: Some((x, key)) };
        Nonces {
            lifts: [first, second],
            x,
            key,
            minus,
            shown: self.program.open(form, self.all, 0),
            #[cfg(feature = "levers")]
            added: Default::default(),
        }
    }

    /// The bits of digit d of the coin, kept under the lifts from place at on. It gives the last round.
    fn digit(&mut self, p: &Profile, d: usize, lanes: usize, low: &mut [Lift], at: usize) -> usize {
        let k = tables::constants(p.row);
        let width = k.digits[d].index();
        let bits = self.bits(width + k.digits[d].bits, lanes);
        let sums = tables::alias(self, &k.digits[d], &tables::digits(width), &bits[..width], &bits[width..]);
        self.under(sums, None, low, at)
    }

    /// All digits.
    fn digits(&mut self, p: &Profile, lanes: usize, low: &mut [Lift]) -> usize {
        let (k, mut ready, mut at) = (tables::constants(p.row), 0, 1);
        for d in 0..k.digits.len() {
            ready = ready.max(self.digit(p, d, lanes, low, at));
            at += k.digits[d].index();
        }
        ready
    }

    /// The verdict bits, from the top bits of o, or with fixed signers the masks under which they open.
    fn verdicts(&mut self, p: &Profile, lanes: usize, circle: &[Lift]) -> Vec<Wire> {
        let (k, cells, mut cell) = (tables::constants(p.row), p.cell_bits(), Vec::new());
        let bits = self.bits(cells + 44, lanes);
        for i in CIRCLE - cells..CIRCLE {
            cell.push(self.program.low(circle[i].drawn));
        }
        let verdicts = tables::verdicts(self, &k.top, p.ahead(), &cell, (&bits[..cells], &bits[cells..]));
        for j in 0..if p.fixed() { 0 } else { verdicts.len() } {
            self.program.output(verdicts[j]);
        }
        verdicts
    }

    /// The kits of one slot.
    pub fn kits(&mut self, p: &Profile, lanes: usize, panel: Set) -> Kits {
        let circle = self.lifts(CIRCLE, CIRCLE, lanes);
        let mut low = self.lifts(CIRCLE, CIRCLE - p.cell_bits(), lanes);
        let ready = self.digits(p, lanes, &mut low);
        let covered = self.program.given(Ring::Z(CIRCLE), lanes, ready, 0);
        let shown = self.program.open(Form::linear(covered), panel, 0);
        let verdicts = self.verdicts(p, lanes, &circle);
        Kits { circle, low, covered, shown, verdicts, opened: core::mem::take(&mut self.opened) }
    }

    /// The nonces and then the kits of slot s.
    fn slot(&mut self, p: &Profile, order: &Order, s: usize, without: u64, out: &mut Layout) {
        let kits = order.made_kits(p);
        self.program.turn_to(s);
        if s < order.attempts {
            let sign = if rule::holds(without, rule::SIGN) { 0 } else { 5 };
            #[cfg(not(feature = "levers"))]
            out.nonces.push(self.nonces(p, order.short, in_slot(order.attempts, p.slots, s), sign));
            #[cfg(feature = "levers")]
            out.nonces.push(if p.pulls(crate::levers::DRAWS) {
                self.levered(p, order.short, in_slot(order.attempts, p.slots, s), without)
            } else {
                self.nonces(p, order.short, in_slot(order.attempts, p.slots, s), sign)
            });
        }
        if s < kits {
            let panel = if p.slots > 1 { self.all } else { p.arc(0, p.f + 1) };
            #[cfg(feature = "sealed")]
            let panel = crate::sealed::widened(p, panel, without);
            out.kits.push(self.kits(p, in_slot(kits, p.slots, s), panel));
        }
    }

    /// g_0 Gamma - gamma of attempt y, and its reply.
    fn gamma(&mut self, p: &Profile, turn: usize, y: usize) -> (Wire, Public) {
        let gap = self.program.given(Ring::Large, GAMMA, 0, 0);
        let panel = p.arc(turn + p.f + 1 + y * p.second_senders(), p.second_senders());
        (gap, self.program.open(Form::linear(gap), panel, 0))
    }
}

impl Layout {
    /// The layout and the plan. Order if the profile is not valid, serves the robust form or does not admit the batch.
    pub fn new(p: &Profile, terms: &Terms, order: &Order, without: u64) -> Result<(Layout, Plan), Abort> {
        let row = p.valid();
        // The test that leaves this rule out runs on other lanes than those of its row.
        #[cfg(feature = "lab")]
        let row = row | !rule::holds(without, rule::SECOND_MU);
        let row = row & !p.firm;
        if !row || !p.fits(terms) || !order.fits(p) {
            return Err(Abort::Order);
        }
        let (all, spread) = (p.all(), p.spreads());
        let wide = if spread { p.arc(order.turn, 2 * p.f + 1) } else { all };
        let narrow = p.arc(if spread { order.turn + 2 * p.f + 1 } else { 0 }, p.f + 1);
        #[cfg(feature = "sealed")]
        let narrow = crate::sealed::guards(p, narrow, without);
        let parties = Parties { preparers: all, outsiders: 0, wide, narrow, folds: p.folds() };
        let mut c = Builder { program: p.program(terms, parties), all, fixed: p.fixed(), opened: Vec::new() };
        #[cfg(feature = "sealed")]
        if p.sealed() {
            c.program.guard(narrow, false);
        }
        let mut out = Layout { nonces: Vec::new(), kits: Vec::new(), gammas: Vec::new() };
        let bits = if order.made_kits(p) > 0 { CIRCLE } else { p.ring(0) };
        c.program.check_ring(bits);
        if spread {
            c.program.in_parts();
        }
        for s in 0..p.slots {
            c.slot(p, order, s, without, &mut out);
        }
        let gammas = if p.form == Two { order.attempts } else { 0 };
        for y in 0..gammas {
            out.gammas.push(c.gamma(p, order.turn, y));
        }
        Ok((out, c.program.finish()?))
    }
}

/// The plan of a batch, which the coordinator hands to a Relay. Order if the profile does not admit it.
pub fn plan(p: &Profile, terms: &Terms, order: &Order) -> Result<Plan, Abort> {
    Ok(Layout::new(p, terms, order, 0)?.1)
}

/// A preparer's state.
pub struct Batch {
    run: Run,
    layout: Layout,
    order: Order,
    drawn: Drawn,
    /// By slot the planes of x_1 and x_2.
    x: Zeroizing<Vec<[Vec<u64>; 2]>>,
    /// With fixed signers, by kit the planes of the masks of its verdict bits in both forms.
    verdicts: Zeroizing<Vec<[[u128; 8]; 2]>>,
    without: u64,
}

/// Adds weight times the points of a value modulo 2.
fn add_low(to: &mut [u64], drawn: &[u64], weight: u64) {
    for i in 0..to.len() {
        to[i] = to[i].wrapping_add(drawn[i].wrapping_mul(weight));
    }
}

/// Adds weight times a lifted bit.
fn add(run: &Run, lift: &Lift, weight: u64, to: &mut [u64]) -> Result<(), Abort> {
    let drawn = run.wide(lift.drawn);
    match (lift.square, lift.kept) {
        (Some(square), Some(reply)) => {
            lifts::add(to, drawn, run.public_wide(square), Some(run.public_bits(reply)), weight)
        }
        (Some(square), None) => lifts::add(to, drawn, run.public_wide(square), None, weight),
        (None, _) => {
            add_low(to, drawn, weight);
            Ok(())
        }
    }
}

/// The same, unless an earlier bit was refused.
fn add_after(
    before: Result<(), Abort>,
    run: &Run,
    lift: &Lift,
    weight: u64,
    to: &mut [u64],
) -> Result<(), Abort> {
    before?;
    add(run, lift, weight, to)
}

/// Adds the number with these bits, lowest first, times a factor.
fn add_number(run: &Run, bits: &[Lift], factor: u64, to: &mut [u64]) -> Result<(), Abort> {
    let mut result = Ok(());
    for i in 0..bits.len() {
        result = add_after(result, run, &bits[i], factor.wrapping_mul(1 << i), to);
    }
    result
}

/// Adds the value of a place: the bits of its magnitude, and its sign.
fn add_place(run: &Run, lifts: &[Lift], to: &mut [u64]) -> Result<(), Abort> {
    let width = lifts.len() - 1;
    add_number(run, &lifts[..width], 1, to)?;
    add(run, &lifts[width], 1u64.wrapping_sub(1 << width), to)
}

/// 1 if a number is odd.
fn any_odd(x: &[u64]) -> u64 {
    let mut out = 0;
    for k in 0..x.len() {
        out |= x[k] & 1;
    }
    out
}

/// 1 if a square of the lift is odd.
fn odd_square(run: &Run, lift: &Lift) -> u64 {
    match lift.square {
        Some(square) => any_odd(run.public_wide(square)),
        None => 0,
    }
}

/// Whether a square is odd.
fn odd(run: &Run, lifts: &[Lift]) -> bool {
    let mut out = 0;
    for i in 0..lifts.len() {
        out |= odd_square(run, &lifts[i]);
    }
    out == 1
}

fn minus(x: &[u64]) -> Vec<u64> {
    let mut out = vec![0; x.len()];
    for i in 0..x.len() {
        out[i] = x[i].wrapping_neg();
    }
    out
}

/// Run number at among count runs of len lanes, in each of m planes, cut to n bits.
fn part(x: &[u64], (at, count, len): (usize, usize, usize), m: usize, n: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(m * len);
    for c in 0..m {
        out.extend_from_slice(&x[len * (count * c + at)..][..len]);
    }
    lifts::cut(&mut out, n);
    out
}

/// Writes 2^a times run k of part a into run k of both parts.
fn lay(both: &mut [u64], x: &[u64], a: usize, k: usize) {
    let (to, from) = (&mut both[BOTH * k + a * PLACES[0]..], &x[PLACES[a] * k..]);
    for i in 0..PLACES[a] {
        to[i] = from[i] << a;
    }
}

/// x_1 and 2 x_2, run by run.
fn joined(first: &[u64], second: &[u64], runs: usize) -> Vec<u64> {
    let mut both = vec![0; runs * BOTH];
    for k in 0..runs {
        lay(&mut both, first, 0, k);
        lay(&mut both, second, 1, k);
    }
    both
}

/// a - b modulo P.
fn gap(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = a.to_vec();
    for i in 0..GAMMA {
        out[i] = large::sub(out[i], b[i]);
    }
    out
}

/// Adds public values modulo under, scaled to the modulus.
fn add_scaled(modulus: &Modulus, to: &mut [u64], shown: &[u64], under: u64) {
    for i in 0..to.len() {
        to[i] = modulus.add(to[i], modulus.scaled(shown[i], under));
    }
}

/// The point in lane at of m planes of bits.
fn point(planes: &[u64], m: usize, at: usize) -> u8 {
    let mut out = 0;
    for c in 0..m {
        out |= (((planes[c * planes.len() / m + at / 64] >> (at % 64)) & 1) as u8) << c;
    }
    out
}

impl Batch {
    public_under! {
        "lab",
        /// Names the batch and gives the message of Join. without holds the rules of this crate and of the engine that
        /// tests leave out. Later calls take the same share untested, so only a Party and tests start a batch.
        fn start(
            share: &Share,
            keys: &Keys,
            salt: Salt,
            (request, held): (&Request, &[u8]),
            order: &Order,
            without: (u64, u64),
        ) -> Result<(Batch, Vec<u8>), Abort> {
            ct::wiped!(STACK, {
                #[cfg(not(feature = "sealed"))]
                let (layout, plan) = Layout::new(&share.group.profile, &keys.terms, order, without.0)?;
                #[cfg(not(feature = "sealed"))]
                if request.kid != share.group.kid || keys.me != share.me || request.body != order.encode() {
                    return Err(Abort::Order);
                }
                #[cfg(feature = "sealed")]
                let (asked, body) = crate::sealed::asked(&share.group.profile, &request.body)?;
                #[cfg(feature = "sealed")]
                let (layout, plan) = Layout::new(&asked, &keys.terms, order, without.0)?;
                #[cfg(feature = "sealed")]
                if request.kid != share.group.kid || keys.me != share.me || body != order.encode() {
                    return Err(Abort::Order);
                }
                #[cfg(feature = "lab")]
                let (run, out) = Run::start_without(keys, salt, request, held, plan, without.1)?;
                #[cfg(not(feature = "lab"))]
                let (run, out) = Run::start(keys, salt, request, held, plan)?;
                let (drawn, x) = (Drawn::default(), Zeroizing::new(Vec::new()));
                let verdicts = Zeroizing::new(Vec::new());
                Ok((Batch { run, layout, order: *order, drawn, x, verdicts, without: without.0 }, out))
            })
        }
    }

    /// Takes a reply, and gives the next message. The second keys hold the seeds of all that no gate reads.
    pub fn step(
        &mut self,
        share: &Share,
        (keys, second): (&Keys, &Keys),
        reply: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.run.take(keys, reply)?;
            self.checked(share, second)?;
            #[cfg(feature = "lab")]
            self.first_mu(share, keys);
            self.run.send(keys)
        })
    }

    /// Without SECOND_MU the first keys give mu.
    #[cfg(feature = "lab")]
    fn first_mu(&mut self, share: &Share, keys: &Keys) {
        if self.run.done() == 0 && !rule::holds(self.without, rule::SECOND_MU) {
            let mut other = draw::batch(keys, &share.group.profile, &self.order, &self.run.rid(), 0);
            for (x, y) in self.drawn.attempts.iter_mut().zip(&mut other.attempts) {
                core::mem::swap(&mut x.mask, &mut y.mask);
                core::mem::swap(&mut x.packed, &mut y.packed);
            }
        }
    }

    /// As step, with a call after this party has computed its values. SECOND_MU stays in force here.
    #[cfg(feature = "lab")]
    pub fn step_with(
        &mut self,
        share: &Share,
        (keys, second): (&Keys, &Keys),
        reply: &[u8],
        hook: &mut dyn FnMut(&Layout, &mut Run),
    ) -> Result<Vec<u8>, Abort> {
        self.run.take(keys, reply)?;
        self.checked(share, second)?;
        hook(&self.layout, &mut self.run);
        self.run.send(keys)
    }

    /// A failed public test stops the run.
    fn checked(&mut self, share: &Share, keys: &Keys) -> Result<(), Abort> {
        let result = self.work(share, keys);
        if result.is_err() {
            self.run.stop();
        }
        result
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    fn work(&mut self, share: &Share, keys: &Keys) -> Result<(), Abort> {
        let (p, done) = (&share.group.profile, self.run.done());
        if done == 0 {
            self.drawn = draw::batch(keys, p, &self.order, &self.run.rid(), self.without);
            self.begin(share);
        }
        if done == 0 && p.fixed() {
            self.masks(p, keys);
        }
        let bad = done == 1 && self.odd();
        #[cfg(not(feature = "levers"))]
        self.nonces(p.small().m)?;
        #[cfg(feature = "levers")]
        if p.pulls(crate::levers::DRAWS) { self.levered(p, share.me) } else { self.nonces(p.small().m) }?;
        self.kits()?;
        if bad { Err(Abort::Test) } else { Ok(()) }
    }

    /// Gives what stands after Join.
    fn begin(&mut self, share: &Share) {
        for y in 0..self.layout.gammas.len() {
            self.run.give_large(self.layout.gammas[y].0, gap(&share.gamma, &self.drawn.attempts[y].gamma));
        }
        for s in 0..self.layout.nonces.len() {
            self.run.give_wide(self.layout.nonces[s].minus, minus(&self.drawn.r[s]));
            self.run.give_wide(self.layout.nonces[s].key, share.ring[s].clone());
        }
    }

    /// With fixed signers, draws the masks of the verdict bits and gives their wide forms.
    fn masks(&mut self, p: &Profile, keys: &Keys) {
        self.verdicts = crate::fixed::verdict_masks(p, keys, &self.run.rid(), self.order.made_kits(p));
        for s in 0..self.layout.kits.len() {
            self.give_masks(p, s);
        }
    }

    /// Gives those of slot s.
    fn give_masks(&mut self, p: &Profile, s: usize) {
        let count = self.run.plan().count(self.layout.kits[s].covered);
        for j in 0..self.layout.kits[s].opened.len() {
            let planes = crate::fixed::planes(p, &self.verdicts, (s, count), j);
            self.run.give_bits(self.layout.kits[s].verdicts[j], planes);
        }
    }

    /// Whether a square of the batch is odd.
    fn odd(&self) -> bool {
        let mut out = false;
        for s in 0..self.layout.nonces.len() {
            out |= odd(&self.run, &self.layout.nonces[s].lifts[0]);
            out |= odd(&self.run, &self.layout.nonces[s].lifts[1]);
        }
        for s in 0..self.layout.kits.len() {
            out |= odd(&self.run, &self.layout.kits[s].circle);
            out |= odd(&self.run, &self.layout.kits[s].low);
        }
        out
    }

    /// Forms and gives the nonces of slot s.
    fn form_nonces(&mut self, s: usize, m: usize) -> Result<(), Abort> {
        let runs = m * (self.run.plan().count(self.layout.nonces[s].minus) / 256);
        let mut first = Zeroizing::new(vec![0; runs * PLACES[0]]);
        let mut second = Zeroizing::new(vec![0; runs * PLACES[1]]);
        add_place(&self.run, &self.layout.nonces[s].lifts[0], &mut first)?;
        add_place(&self.run, &self.layout.nonces[s].lifts[1], &mut second)?;
        self.run.give_wide(self.layout.nonces[s].x, joined(&first, &second, runs));
        self.x.push([core::mem::take(&mut first), core::mem::take(&mut second)]);
        Ok(())
    }

    /// The same if they are due, unless an earlier slot was refused.
    fn nonces_after(&mut self, before: Result<(), Abort>, s: usize, m: usize) -> Result<(), Abort> {
        before?;
        let due = self.run.done() == self.run.plan().ready(self.layout.nonces[s].x);
        if due { self.form_nonces(s, m) } else { Ok(()) }
    }

    fn nonces(&mut self, m: usize) -> Result<(), Abort> {
        let mut result = Ok(());
        for s in 0..self.layout.nonces.len() {
            result = self.nonces_after(result, s, m);
        }
        result
    }

    /// Forms and gives o less the low part of the coin and the scaled mask, for the kits of slot s.
    fn cover(&mut self, s: usize) -> Result<(), Abort> {
        let mut covered = Zeroizing::new(minus(&self.drawn.scaled[s]));
        add_number(&self.run, &self.layout.kits[s].circle, 1, &mut covered)?;
        add_number(&self.run, &self.layout.kits[s].low, u64::MAX, &mut covered)?;
        self.run.give_wide(self.layout.kits[s].covered, core::mem::take(&mut covered));
        Ok(())
    }

    /// The same if it is due, unless an earlier slot was refused.
    fn cover_after(&mut self, before: Result<(), Abort>, s: usize) -> Result<(), Abort> {
        before?;
        let due = self.run.done() == self.run.plan().ready(self.layout.kits[s].covered);
        if due { self.cover(s) } else { Ok(()) }
    }

    fn kits(&mut self) -> Result<(), Abort> {
        let mut result = Ok(());
        for s in 0..self.layout.kits.len() {
            result = self.cover_after(result, s);
        }
        result
    }

    /// Adds the scaled replies to the second forms of attempt y.
    fn scale(&mut self, p: &Profile, y: usize) {
        let (modulus, slot, at) = (Modulus::new(p.modulus()), y % p.slots, y / p.slots);
        let shown = &self.run.public_wide(self.layout.nonces[slot].shown)[256 * at..];
        add_scaled(&modulus, &mut self.drawn.attempts[y].u[..256], shown, 1 << p.ring(0));
        if p.form == Two {
            let shown = self.run.public_wide(self.layout.gammas[y].1);
            add_scaled(&modulus, &mut self.drawn.attempts[y].scaled, shown, large::P);
        }
    }

    /// Moves attempt y to what the batch has made.
    fn attempt(&mut self, p: &Profile, y: usize, out: &mut Made) {
        let (m, slot, at) = (p.small().m, y % p.slots, y / p.slots);
        let count = in_slot(self.order.attempts, p.slots, slot);
        self.scale(p, y);
        let first = part(&self.x[slot][0], (at, count, PLACES[0]), m, p.ring(0));
        let second = part(&self.x[slot][1], (at, count, PLACES[1]), m, p.ring(1));
        let from = &mut self.drawn.attempts[y];
        let (mask, own) = (core::mem::take(&mut from.mask), core::mem::take(&mut from.own));
        out.nonces.push(Nonce {
            slot,
            x: [first, second],
            mask,
            own,
            #[cfg(feature = "sealed")]
            seed: None,
        });
        let (packed, u) = (core::mem::take(&mut from.packed), core::mem::take(&mut from.u));
        let (gamma, labels) = (core::mem::take(&mut from.scaled), core::mem::take(&mut from.labels));
        out.attempts.push(Attempt { packed, u, gamma, labels });
    }

    /// Kit y.
    fn kit(&self, p: &Profile, y: usize) -> Kit {
        let (modulus, slot, at) = (Modulus::new(p.modulus()), y % p.slots, y / p.slots);
        let l = &self.layout.kits[slot];
        let shown = modulus.scaled(self.run.public_wide(l.shown)[at], 1 << CIRCLE);
        let mut out = Kit { slot, mask: modulus.add(self.drawn.masks[y], shown), bits: vec![0; p.cells()] };
        for j in 0..p.cells() {
            out.bits[j] = if p.fixed() {
                let shown = (self.run.public_bits(l.opened[j])[at / 64] >> (at % 64)) as u8 & 1;
                shown ^ crate::fixed::point(&self.verdicts[y][1], j)
            } else {
                point(self.run.bits(l.verdicts[j]), p.small().m, at)
            };
        }
        out
    }

    /// What the batch with this last digest has made.
    fn made(&mut self, p: &Profile, digest: Digest) -> Made {
        let (order, rid, kits) = (self.order, self.run.rid(), self.order.made_kits(p));
        let steps = core::mem::take(&mut self.drawn.steps);
        let own_step = core::mem::take(&mut self.drawn.own_step);
        let (nonces, attempts) = (Vec::with_capacity(order.attempts), Vec::with_capacity(order.attempts));
        let mut out =
            Made { order, rid, digest, nonces, attempts, kits: Vec::with_capacity(kits), steps, own_step };
        for y in 0..order.attempts {
            self.attempt(p, y, &mut out);
        }
        for y in 0..kits {
            out.kits.push(self.kit(p, y));
        }
        out
    }

    /// Takes the reply to Verdict, and gives what the batch has made.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<Made, Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            Ok(self.made(&share.group.profile, digest))
        })
    }
}
