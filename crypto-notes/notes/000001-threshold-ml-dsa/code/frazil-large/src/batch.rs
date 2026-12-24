//! A batch: its program, and the items that it gives.
use crate::Abort;
use crate::items::Items;
use crate::items::Kits;
use crate::items::Made;
use crate::items::Nonces;
use crate::items::Order;
use crate::items::Seat;
use crate::key::Share;
use crate::profile::AHEAD;
use crate::profile::BOTH;
use crate::profile::CELLS;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::profile::WHOLE;
use frazil::profile::Row;
use frazil::tables;
use frazil::tables::Gates;
use frazil::tables::Terms;
use frazil::tables::Value;
use large_engine::base::Data;
use large_engine::base::Held;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Ring;
use large_engine::base::Small;
use large_engine::keys::Keys;
use large_engine::keys::Request;
use large_engine::keys::Salt;
use large_engine::program::Form;
use large_engine::program::Lifted;
use large_engine::program::Plan;
use large_engine::program::Program;
use large_engine::program::Shape;
use large_engine::program::Star;
use large_engine::program::To;
use large_engine::program::Wire;
use large_engine::run::Run;

/// A program with the calls that circuits ask for.
pub struct Builder(pub Program);

impl Gates for Builder {
    type Bits = Wire;

    fn sum(&mut self, parts: &[Wire], one: bool) -> Wire {
        let mut all = Vec::with_capacity(parts.len());
        for i in 0..parts.len() {
            all.push((parts[i], 1));
        }
        self.0.sum(&all, one as u64)
    }

    fn keep(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        self.0.keep(Form { products, linear, star: None })
    }

    fn last(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        self.keep(products, linear)
    }
}

/// The wire of a value, with these wires for the constants.
fn wire_of(value: Value<Wire>, fixed: &[Wire; 2]) -> Wire {
    match value {
        Value::Fixed(one) => fixed[one as usize],
        Value::Bits(w) => w,
    }
}

impl Builder {
    /// This many vectors of drawn bits.
    pub fn bits(&mut self, count: usize, lanes: usize) -> Vec<Wire> {
        let (all, mut out) =
            (self.0.source(Ring::Bit, Shape::Lanes, count * lanes), Vec::with_capacity(count));
        for i in 0..count {
            out.push(self.0.part(all, i * lanes, lanes));
        }
        out
    }

    /// The factors of weight times a lifted bit.
    pub fn weighed(&mut self, lift: Lifted, weight: u64) -> (Wire, Wire) {
        self.0.weighed(lift, weight)
    }

    /// Lifts sum number i, with a further term, so that it can take the weight 2^(low + i), and appends its factors.
    pub fn lift(
        &mut self,
        on: (Ring, usize, usize),
        sums: Vec<Terms<Wire>>,
        further: Option<Wire>,
        out: &mut Vec<(Wire, Wire)>,
    ) {
        self.raise(on, sums, further, out);
    }

    fn raise(
        &mut self,
        (ring, low, lanes): (Ring, usize, usize),
        mut sums: Vec<Terms<Wire>>,
        further: Option<Wire>,
        out: &mut Vec<(Wire, Wire)>,
    ) {
        let mut at = low;
        sums.reverse();
        while let Some(sum) = sums.pop() {
            let (products, linear) = sum.form(self, further);
            let lifted =
                self.0.lift(ring, ring.bits() - at, Some(Form { products, linear, star: None }), lanes);
            out.push(self.weighed(lifted, 1 << at));
            at += 1;
        }
    }

    /// Runs of these lengths from each vector in turn, set by set.
    fn by_set(&mut self, parts: &[(Wire, usize)], sets: usize) -> Wire {
        let mut all = Vec::with_capacity(sets * parts.len());
        for i in 0..sets {
            for k in 0..parts.len() {
                all.push(self.0.part(parts[k].0, i * parts[k].1, parts[k].1));
            }
        }
        self.0.join(&all)
    }

    /// Each run of 256 / fold wires, filled up to 256 with zeros.
    fn filled(&mut self, x: Wire, fold: usize) -> Wire {
        if fold == 1 {
            return x;
        }
        let (first, run, mut lanes) = (self.0.part(x, 0, 1), 256 / fold, Vec::with_capacity(BOTH));
        let zero = self.0.sum(&[(first, 0)], 0);
        for i in 0..BOTH {
            lanes.push((if i % 256 < run { i / 256 * run + i % 256 } else { BOTH / fold }, false));
        }
        let both = self.0.join(&[x, zero]);
        self.0.pick(both, lanes)
    }

    /// The wires of x_1 and 2 x_2, set by set.
    pub fn nonce(&mut self, sets: usize, fold: usize, short: bool) -> Wire {
        let (k, mut parts) = (tables::constants(Row::Three), Vec::new());
        for a in 0..2 {
            let (lanes, width, mut products) = (PLACES[a] * sets / fold, k.cells[a].index(), Vec::new());
            let fair = self.bits(width + k.cells[a].bits, lanes);
            let (index, rest) = fair.split_at(if short { width } else { width - 1 });
            let sums = if short {
                tables::alias(self, &k.cells[a], &tables::digits(width), index, rest)
            } else {
                tables::rows(self, &k.rows[a], index, rest)
            };
            let sign = self.0.lift(Ring::Small, 17 - a, None, lanes);
            products.push(self.weighed(sign, (((1u64 << width) - 1) << a).wrapping_neg()));
            self.lift((Ring::Small, a, lanes), sums, Some(sign.bit), &mut products);
            parts.push((self.keep(products, None), PLACES[a] / fold));
        }
        self.by_set(&parts, sets)
    }

    /// x, u, mu, and the coins with their blinds.
    fn nonces(&mut self, p: &Profile, order: &Order) -> Vec<Wire> {
        let fold = order.fold(p);
        let (x, s) =
            (self.nonce(order.sets(p), fold, order.short), self.0.given(Ring::Small, Shape::Equal, BOTH));
        let star = Some(Star { x: self.filled(x, fold), s, period: 256, runs: 11 });
        let u = self.0.keep_values(Form { star, ..Form::default() }, To::Rows);
        let mu = self.0.source(Ring::Q, Shape::Low(p.turns()), order.count * p.bundles());
        vec![x, u, mu, self.0.source(Ring::Bit, Shape::OneWhole, order.count * (p.t + 1) * WHOLE)]
    }

    /// All bundles of all turns, from selectors of slots and s_1 on wires with equal slots.
    pub fn turns(&mut self, p: &Profile, picks: Wire, key: Wire) -> Wire {
        let (turns, mut products) = (p.turns(), Vec::new());
        for slot in 0..turns {
            let mut lanes = Vec::with_capacity(PLACES[0]);
            for i in 0..PLACES[0] {
                let (turn, at) = (i / p.bundles(), turns * (i % p.bundles()) + slot);
                let wraps = at % 256 < turn;
                lanes.push((at + 256 * wraps as usize - turn, wraps));
            }
            products.push((self.0.pick(picks, vec![(slot, false); PLACES[0]]), self.0.pick(key, lanes)));
        }
        self.keep(products, None)
    }

    /// The key on equal wires, and its turns.
    fn load(&mut self, p: &Profile) -> Vec<Wire> {
        let ring = self.0.given(Ring::Small, Shape::OneLanes, BOTH / 4);
        let (long, picks) = (
            self.0.given(Ring::Q, Shape::OnePlain, PLACES[0]),
            self.0.given(Ring::Q, Shape::Lanes, p.turns()),
        );
        let equal = self.0.keep_values(Form { linear: Some(ring), ..Form::default() }, To::Load);
        let key = self.0.keep_values(Form { linear: Some(long), ..Form::default() }, To::Load);
        let mut order = Vec::with_capacity(BOTH);
        for i in 0..BOTH {
            order.push((i % 4 * (BOTH / 4) + i / 4, false));
        }
        vec![self.0.pick(equal, order), self.turns(p, picks, key)]
    }

    /// The form of rho, and the bits of the cell.
    pub fn number(&mut self, sets: usize) -> (Form, Vec<Wire>) {
        let (k, mut products, mut cell) = (tables::constants(Row::Three), Vec::new(), Vec::new());
        for i in 0..64 {
            let lift = self.0.lift(Ring::Wide, 64 - i, None, sets);
            products.push(self.weighed(lift, 1 << i));
            if i >= 57 {
                cell.push(lift.bit);
            }
        }
        let (mut less, mut at) = (Vec::new(), 43);
        for i in 22..43 {
            let lift = self.0.lift(Ring::Wide, 64 - i, None, sets);
            less.push(self.weighed(lift, 1 << i));
        }
        for d in 0..k.digits.len() {
            let (width, bits) =
                (k.digits[d].index(), self.bits(k.digits[d].index() + k.digits[d].bits, sets));
            let sums =
                tables::alias(self, &k.digits[d], &tables::digits(width), &bits[..width], &bits[width..]);
            self.lift((Ring::Wide, at, sets), sums, None, &mut less);
            at += width;
        }
        for i in 0..less.len() {
            products.push((less[i].0, self.0.sum(&[(less[i].1, u64::MAX)], 0)));
        }
        (Form { products, ..Form::default() }, cell)
    }

    /// The form of the verdict bits.
    pub fn verdicts(&mut self, cell: &[Wire], sets: usize) -> Form {
        let k = tables::constants(Row::Three);
        let bits = self.bits(7 + k.top.bits, sets);
        let made = tables::factors(self, &k.top, AHEAD, cell, bits.split_at(7));
        let (hot, steps) = (&made[0], &made[1]);
        let fixed = [self.0.sum(&[(cell[0], 0)], 0), self.0.sum(&[(cell[0], 0)], 1)];
        let (mut left, mut right) = (Vec::with_capacity(CELLS), Vec::with_capacity(CELLS));
        for i in 0..CELLS {
            let step = if i <= AHEAD { Value::Fixed(true) } else { steps[CELLS - i - 1] };
            left.push((wire_of(hot[i], &fixed), 1));
            right.push((wire_of(step, &fixed), 1));
        }
        let (x, s) = (self.by_set(&left, sets), self.by_set(&right, sets));
        Form { star: Some(Star { x, s, period: CELLS, runs: 1 }), ..Form::default() }
    }

    /// rho, the covers and the verdict bits.
    fn kits(&mut self, p: &Profile, order: &Order) -> Vec<Wire> {
        let (form, cell) = self.number(order.sets(p));
        let rho = self.0.keep_values(form, To::Slots);
        let form = self.verdicts(&cell, order.sets(p));
        let verdicts = self.0.keep_values(form, To::Plain);
        vec![rho, self.0.source(Ring::Wide, Shape::OneTrace, order.count), verdicts]
    }
}

/// The outputs and the plan, on the profile of the batch. Order if the bounds do not admit it.
fn layout(p: &Profile, order: &Order) -> Result<(Vec<Wire>, Plan), Abort> {
    if !order.fits() || (order.loads() && !p.absent) {
        return Err(Abort::Order);
    }
    let mut c = Builder(Program::new(&p.terms));
    if p.groups && order.attempts() {
        c.0.on_groups();
    }
    if p.terms.slots == 1 {
        c.0.by_values();
    }
    let wires = if order.kits {
        c.kits(p, order)
    } else if order.loads() {
        c.load(p)
    } else {
        c.nonces(p, order)
    };
    Ok((wires, c.0.finish()?))
}

/// The plan of a batch, which the coordinator hands to a Relay.
pub fn plan(p: &Profile, order: &Order) -> Result<Plan, Abort> {
    Ok(layout(p, order)?.1)
}

/// The points of an output.
pub fn points<B: Held>(run: &Run, w: Wire) -> Result<Planes<B>, Abort> {
    match B::view(run.output(w)?) {
        Some(x) => Ok(x.clone()),
        None => Err(Abort::Order),
    }
}

/// The wires of u for each attempt, from those of its parts. Part k stands for X^(256 k / fold) times its star.
fn unfold(parts: &Planes<Small>, count: usize, fold: usize) -> Planes<Small> {
    let mut out = Planes::<Small>::new(8, 64 * count);
    for c in 0..8 {
        for v in 0..count * fold {
            let (from, shift) = (&parts.plane(c)[64 * v..64 * (v + 1)], v % fold * 64 / fold);
            let to = &mut out.plane_mut(c)[64 * (v / fold)..][..64];
            for i in 0..64 {
                let x = from[(i + 64 - shift) % 64];
                to[i] = if i < shift { to[i].wrapping_sub(x) } else { to[i].wrapping_add(x) };
            }
        }
    }
    out
}

/// A holder's points of the selectors of the first slots.
pub(crate) fn selectors(p: &Profile, rank: usize) -> Planes<Q> {
    let (mut slots, mut out) = (Vec::with_capacity(p.terms.slots), Planes::<Q>::new(1, p.turns()));
    for s in 0..p.terms.slots {
        slots.push(p.terms.slot::<Q>(s));
    }
    let by = large_engine::points::lagrange::<Q>(&slots, &[p.terms.point::<Q>(rank)]);
    for s in 0..p.turns() {
        out.data[s] = by[s][0] as u32;
    }
    out
}

/// A preparer's state.
pub struct Batch {
    run: Run,
    /// The keys by rank among the preparers.
    keys: Keys,
    seat: Seat,
    wires: Vec<Wire>,
    order: Order,
}

impl Batch {
    public_under!(
        "lab",
        /// Names the batch and gives the message of Deal. A batch of attempts reads the key on the wires ring.
        fn start(
            (share, keys, ring): (&Share, &Keys, &Planes<Small>),
            salt: Salt,
            request: &Request,
            (order, seat): (&Order, &Seat),
            fresh: &[u8; 32],
        ) -> Result<(Batch, Vec<u8>), Abort> {
            let ((wires, plan), mut given) = (layout(&seat.profile, order)?, Vec::with_capacity(3));
            let Some(keys) = keys.among(&seat.profile.terms) else { return Err(Abort::Order) };
            if !order.kits {
                given.push(Data::Small(ring.clone()));
            }
            if order.loads() {
                given.push(Data::Q(share.vectors.turns.clone()));
                given.push(Data::Q(selectors(&seat.profile, keys.me())));
            }
            let (run, out) = Run::start(&keys, plan, request, salt, (given, Vec::new()), fresh)?;
            Ok((Batch { run, keys, seat: *seat, wires, order: *order }, out))
        }
    );

    /// Takes a reply, and gives the next message or None at the pass.
    pub fn step(&mut self, reply: &[u8], fresh: &[u8; 32]) -> Result<Option<Vec<u8>>, Abort> {
        self.run.step(&self.keys, reply, fresh)
    }

    /// The items. Order before the pass.
    pub fn made(self) -> Result<Made, Abort> {
        let (run, w) = (&self.run, &self.wires);
        let items = if self.order.kits {
            Items::Kits(Kits { rho: points(run, w[0])?, cover: points(run, w[1])?, bits: points(run, w[2])? })
        } else if self.order.loads() {
            Items::Load(points(run, w[0])?, points(run, w[1])?)
        } else {
            let (fold, x, mut u) =
                (self.order.fold(&self.seat.profile), points(run, w[0])?, points(run, w[1])?);
            if fold > 1 {
                u = unfold(&u, self.order.count, fold);
            }
            Items::Nonces(Nonces { fold, x, u, mu: points(run, w[2])?, whole: points(run, w[3])? })
        };
        Ok(Made { order: self.order, seat: self.seat, digest: run.digest()?, items })
    }
}
