//! Key generation: two batches of all holders, and four lists. A party stores nothing before its last list has passed.
use crate::Abort;
use crate::batch::Builder;
use crate::batch::points;
use crate::key::CAPS;
use crate::key::Group;
use crate::key::Share;
use crate::key::Vectors;
use crate::key::keys_digest;
use crate::key::listed;
use crate::profile::BOTH;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use crate::profile::WHOLE;
use crate::rule;
use frazil::tables;
use frazil::tables::Gates;
use frazil::tables::Table;
use large_engine::base::Base;
use large_engine::base::Bit;
use large_engine::base::Data;
use large_engine::base::Held;
use large_engine::base::Matrix;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Ring;
use large_engine::base::Small;
use large_engine::base::Wide;
use large_engine::hash;
use large_engine::hash::Digest;
use large_engine::keys::Keys;
use large_engine::keys::Request;
use large_engine::keys::Salt;
use large_engine::list;
use large_engine::list::Part;
use large_engine::points;
use large_engine::points::Terms;
use large_engine::program::Form;
use large_engine::program::Plan;
use large_engine::program::Program;
use large_engine::program::Shape;
use large_engine::program::Star;
use large_engine::program::To;
use large_engine::program::Wire;
use large_engine::relay::Relay;
use large_engine::run::Run;
use mldsa::Set::MlDsa65;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;
/// The tests that tie the two copies of the key.
const TESTS: usize = 12;
/// The bits of a dealer's mask for a coefficient and for a test.
const MASKS: [usize; 2] = [33, 56];
/// 7/9 and 8/9 of 2^40.
const KEEP: [u64; 2] = [855_175_710_492, 977_343_669_134];
/// The nine values 0 to 8, with equal masses.
#[rustfmt::skip]
const NINE: [(u64, u8); 16] = [
    (KEEP[0], 7), (KEEP[0], 7), (KEEP[0], 7), (KEEP[0], 8), (KEEP[0], 8), (KEEP[0], 8), (KEEP[0], 7), (KEEP[1], 8),
    (0, 8), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
];

/// The packed wires that hold all coefficients. Coefficient v W + t is value v of wire t.
fn wires(p: &Profile) -> usize {
    let step = 1 + 3 * p.absent as usize;
    BOTH.div_ceil(p.values()).div_ceil(step) * step
}

/// The outputs of the first batch.
struct First {
    /// s + 4 in lanes, and with equal slots.
    packed: Wire,
    equal: Wire,
    /// The wires that are stored: those with equal slots, or single ones with lanes.
    stored: Wire,
    /// Gamma and Y_2 on plain single wires.
    gamma: Wire,
    spread: Wire,
    /// The masks of the key test, and their bits.
    rho: Wire,
    bits: Vec<Wire>,
    /// The dealers' masks: r and m modulo 2^64, r lane by lane modulo q, and m modulo q.
    masks: Vec<Wire>,
    seed: Wire,
}

fn linear(w: Wire) -> Form {
    Form { linear: Some(w), ..Form::default() }
}

/// The wires modulo 2^64 that are stored.
fn lasting(c: &mut Builder, p: &Profile, packed: Wire, equal: Wire) -> Wire {
    if p.absent {
        let rows = c.0.keep_values(linear(packed), To::Rows);
        c.0.part(rows, 0, BOTH / 4)
    } else {
        equal
    }
}

/// The wires modulo q that are stored.
fn turned(c: &mut Builder, p: &Profile, picks: Wire, key: Wire) -> Wire {
    if p.absent {
        let first = c.0.part(key, 0, PLACES[0]);
        c.0.keep_values(linear(first), To::Same(Shape::OnePlain))
    } else {
        c.turns(p, picks, key)
    }
}

fn first(p: &Profile) -> Result<(First, Plan), Abort> {
    let (mut c, count, mut products) = (Builder(Program::new(&p.terms)), wires(p), Vec::new());
    let (nine, fair) = (Table { bits: 40, cells: NINE.to_vec() }, c.bits(44, count));
    let sums = tables::alias(&mut c, &nine, &tables::digits(4), &fair[..4], &fair[4..]);
    c.lift((Ring::Wide, 0, count), sums, None, &mut products);
    let packed = c.keep(products, None);
    let all = c.0.keep_values(linear(packed), To::Equal);
    let equal = c.0.part(all, 0, BOTH);
    let stored = lasting(&mut c, p, packed, equal);
    let s = c.0.sum(&[(equal, 1)], 4u64.wrapping_neg());
    let (s1, s2) = (c.0.part(s, 0, PLACES[0]), c.0.part(s, PLACES[0], PLACES[1]));
    let twelve = c.0.sum(&[(s2, 12)], 0);
    let star = Some(Star { x: c.0.join(&[s1, twelve]), s, period: 256, runs: 11 });
    let whole = c.0.keep_values(Form { star, ..Form::default() }, To::Same(Shape::Equal));
    let (held, mut squares) = (c.0.part(whole, 0, GAMMA), Vec::new());
    for i in 1..GAMMA {
        let one = c.0.part(whole, i, 1);
        squares.push((one, one));
    }
    let gamma = c.0.keep_values(linear(held), To::Same(Shape::OnePlain));
    let spread = c.0.keep_values(Form { products: squares, ..Form::default() }, To::Same(Shape::OnePlain));
    let (mut products, mut bits) = (Vec::new(), Vec::new());
    for i in 0..64 {
        let lift = c.0.lift(Ring::Wide, 64 - i, None, 1);
        products.push(c.weighed(lift, 1 << i));
        bits.push(lift.bit);
    }
    let rho = c.0.keep_values(Form { products, ..Form::default() }, To::Slots);
    let mut masks =
        vec![c.0.chosen(Ring::Wide, Shape::Lanes, count, 1), c.0.chosen(Ring::Wide, Shape::Equal, TESTS, 1)];
    for _ in 0..4usize {
        masks.push(c.0.chosen(Ring::Q, Shape::Lanes, count, 1));
    }
    masks.push(c.0.chosen(Ring::Q, Shape::Equal, TESTS, 1));
    let seed = c.0.source(Ring::Bit, Shape::OneWhole, WHOLE);
    Ok((First { packed, equal, stored, gamma, spread, rho, bits, masks, seed }, c.0.finish()?))
}

/// The key modulo q with equal slots, its turns or s_1 on single wires, and the two comparisons.
fn second(p: &Profile) -> Result<([Wire; 3], Plan), Abort> {
    let (mut c, turns) = (Builder(Program::new(&p.terms)), p.turns());
    let (gap, picks) =
        (c.0.given(Ring::Q, Shape::Lanes, 4 * wires(p)), c.0.given(Ring::Q, Shape::Lanes, turns));
    let (x, y) = (c.0.given(Ring::Bit, Shape::Lanes, 128), c.0.given(Ring::Bit, Shape::Lanes, 128));
    let key = c.0.keep_values(linear(gap), To::Equal);
    let turned = turned(&mut c, p, picks, key);
    let other = c.sum(&[x], true);
    let (mut under, mut same, mut half) = (c.keep(vec![(y, other)], None), c.sum(&[x, y], true), 64);
    while half > 1 {
        let (low, high, equal) =
            (c.0.part(under, 0, half), c.0.part(under, half, half), c.0.part(same, half, half));
        under = c.keep(vec![(equal, low)], Some(high));
        if half > 2 {
            let low = c.0.part(same, 0, half);
            same = c.keep(vec![(equal, low)], None);
        }
        half /= 2;
    }
    Ok(([key, turned, under], c.0.finish()?))
}

/// The parts of the four lists.
fn parts(p: &Profile, number: usize) -> Vec<Part> {
    let (f, d, slots) = (p.terms.f, p.terms.degree(), p.terms.slots);
    match number {
        1 => vec![
            Part { ring: Ring::Wide, count: wires(p), degree: d },
            Part { ring: Ring::Wide, count: 1, degree: f },
        ],
        2 => vec![
            Part { ring: Ring::Bit, count: 1, degree: d },
            Part { ring: Ring::Wide, count: TESTS, degree: d },
            Part { ring: Ring::Q, count: TESTS, degree: d },
        ],
        3 => vec![Part { ring: Ring::Bit, count: WHOLE, degree: f }],
        _ => vec![Part { ring: Ring::Q, count: PLACES[1].div_ceil(slots), degree: d + slots - 1 }],
    }
}

fn view<B: Held>(x: &Data) -> Result<&Planes<B>, Abort> {
    B::view(x).ok_or(Abort::Order)
}

/// The matrix that gives a holder's point of the wire of degree under kappa with given values.
fn enter<B: Base>(terms: &Terms, me: usize) -> Matrix {
    let (lanes, mut slots) = (B::RING.lanes(), Vec::with_capacity(terms.slots));
    for s in 0..terms.slots {
        slots.push(terms.slot::<B>(s));
    }
    let weights = points::lagrange::<B>(&slots, &[terms.point::<B>(me)]);
    let mut out = Matrix::new(B::RING.planes(), lanes * terms.slots);
    for v in 0..out.cols {
        let column = points::mul::<B>(&weights[v / lanes], &points::lane_in::<B>(v % lanes));
        for c in 0..out.rows {
            out.at[c * out.cols + v] = column[c];
        }
    }
    out
}

/// Value v of lane t, from public slots.
fn value<B: Base>(slots: &Planes<B>, v: usize, t: usize) -> u64 {
    let (row, mut out) = (points::lane_out::<B>(v % 4), 0);
    for c in 0..8 {
        out = B::add(out, B::mul(row[c], B::get(slots.plane(8 * (v / 4) + c), t)));
    }
    out
}

/// The digest that names the list after some slots have shown.
fn after(view: &Digest, number: usize, slots: &[Data]) -> Digest {
    let mut bytes = Vec::new();
    for i in 0..slots.len() {
        list::put(&slots[i], &mut bytes);
    }
    hash::digest("frazil-large/keygen", &[view, &[number as u8], &bytes])
}

/// What stands for kid in salts and requests.
fn stand_in(p: &Profile) -> Digest {
    hash::digest("frazil-large/profile", &[&p.encode()])
}

fn seed_of(slots: &Planes<Bit>) -> [u8; 32] {
    let mut out = [0; 32];
    for c in 0..8 {
        out[4 * c..4 * c + 4].copy_from_slice(&slots.plane(c)[0].to_le_bytes()[..4]);
    }
    out
}

/// The group, from rho, the slots of the last list and the digest before it. Test if ExpandA runs out of bytes.
fn group(p: &Profile, setup: &Digest, view: &Digest, rho: &[u8; 32], last: &[Data]) -> Result<Group, Abort> {
    let (slots, mut t) = (self::view::<Q>(&last[0])?, [[0; 256]; 6]);
    for i in 0..PLACES[1] {
        t[i / 256][i % 256] = slots.plane(i % p.terms.slots)[i / p.terms.slots];
    }
    Group::new(p, [setup, &after(view, 5, last)], rho, &t).ok_or(Abort::Test)
}

/// The dealer's values, in the order of the calls.
fn chosen(p: &Profile, fresh: &[u8; 64], stored: &[u8], request: &[u8]) -> Vec<Data> {
    let (count, slots, mut s) =
        (wires(p), p.terms.slots, hash::oracle("frazil-large/masks", &[fresh, stored, request]));
    let (mut r, mut m) = (Planes::<Wide>::new(4 * slots, count), Planes::<Wide>::new(1, TESTS));
    Wide::draw(&mut s, &mut r.data, 4 * slots * count, MASKS[0]);
    Wide::draw(&mut s, &mut m.data, TESTS, MASKS[1]);
    let (mut out, mut last) = (Vec::with_capacity(7), Planes::<Q>::new(1, TESTS));
    out.push(Data::Wide(r.clone()));
    out.push(Data::Wide(m.clone()));
    for b in 0..4 {
        let mut lane = Planes::<Q>::new(slots, count);
        for i in 0..slots * count {
            lane.data[i] = seed_engine::fq::reduce_word(r.plane(4 * (i / count) + b)[i % count]);
        }
        out.push(Data::Q(lane));
    }
    for k in 0..TESTS {
        last.data[k] = seed_engine::fq::reduce_word(m.data[k]);
    }
    out.push(Data::Q(last));
    out
}

/// The points that a holder keeps from the first batch.
struct Kept {
    equal: Planes<Wide>,
    stored: Planes<Wide>,
    gamma: Planes<Wide>,
    bits: Planes<Bit>,
    masks: Vec<Planes<Q>>,
    tests: Planes<Wide>,
    seed: Planes<Bit>,
    /// From the second batch.
    key: Planes<Q>,
    turns: Planes<Q>,
}

enum Stage {
    Salted(Salt),
    First(Run, First),
    /// The first list has gone out, with the salt of the second batch.
    Opened(Salt),
    Second(Run, [Wire; 3]),
    /// List number 2, 3 or 4 has gone out.
    Listed(usize),
    Ended,
}

/// A holder's state. Each error ends it for good.
pub struct Keygen {
    profile: Profile,
    caps: [u64; 2],
    without: u64,
    #[cfg(feature = "lab")]
    cheat: Option<fn(&mut [Data])>,
    keys: Zeroizing<Vec<u8>>,
    stage: Stage,
    kept: Option<Box<Kept>>,
    /// The digest of the last list, its own points there, D_1 and D_2, and rho.
    view: Digest,
    own: Vec<Data>,
    shown: [u64; 2],
    rho: [u8; 32],
}

impl Keygen {
    /// Gives the salt. Order unless the keys fit the profile and were made among the holders of kems, the authentic
    /// ML-KEM keys of the caller's record.
    pub fn new(
        p: &Profile,
        kems: &[Vec<u8>],
        keys: &Keys,
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !p.valid() || !p.fits(keys) || !listed(keys, kems) {
                return Err(Abort::Order);
            }
            let salt = Salt::draw(keys, &stand_in(p), fresh);
            let out = salt.bytes().to_vec();
            let party = Keygen {
                profile: *p,
                caps: CAPS,
                without: 0,
                keys: keys_digest(keys),
                stage: Stage::Salted(salt),
                #[cfg(feature = "lab")]
                cheat: None,
                kept: None,
                view: [0; 64],
                own: Vec::new(),
                shown: [0; 2],
                rho: [0; 32],
            };
            Ok((party, out))
        })
    }

    /// Leaves rules out, and tests the key against other caps.
    #[cfg(feature = "lab")]
    pub fn leave_out(&mut self, rules: u64, caps: [u64; 2]) {
        (self.without, self.caps) = (rules, caps);
    }

    /// A cheater's change of the masks that it deals.
    #[cfg(feature = "lab")]
    pub fn cheat(&mut self, change: fn(&mut [Data])) {
        self.cheat = Some(change);
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_end(&self) -> bool {
        matches!(self.stage, Stage::Listed(4))
    }

    /// Takes each reply but the last, with 64 fresh bytes, and gives the next message. Order on other keys than those of
    /// new, and Used if the first call takes the bytes of new again.
    pub fn step(&mut self, keys: &Keys, reply: &[u8], fresh: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let stage = core::mem::replace(&mut self.stage, Stage::Ended);
            let out = if hash::same(&keys_digest(keys), &self.keys) {
                self.next(keys, stage, reply, fresh)
            } else {
                Err(Abort::Order)
            };
            if out.is_err() {
                (self.stage, self.kept, self.own) = (Stage::Ended, None, Vec::new());
            }
            out
        })
    }

    fn next(&mut self, keys: &Keys, stage: Stage, reply: &[u8], fresh: &[u8; 64]) -> Result<Vec<u8>, Abort> {
        let (p, mut short) = (self.profile, Zeroizing::new([0; 32]));
        short.copy_from_slice(&fresh[..32]);
        match stage {
            Stage::Salted(salt) => {
                if Salt::draw(keys, &stand_in(&p), fresh).bytes() == salt.bytes() {
                    return Err(Abort::Used);
                }
                let (request, (wires, plan)) = (Request::decode(reply, p.terms.n)?, first(&p)?);
                if !request.body.is_empty() {
                    return Err(Abort::Order);
                }
                #[allow(unused_mut)]
                let mut values = chosen(&p, fresh, &self.keys, reply);
                #[cfg(feature = "lab")]
                if let Some(change) = self.cheat {
                    change(&mut values);
                }
                let (run, out) = Run::start(keys, plan, &request, salt, (Vec::new(), values), &short)?;
                self.stage = Stage::First(run, wires);
                Ok(out)
            }
            Stage::First(mut run, wires) => {
                if let Some(out) = run.step(keys, reply, &short)? {
                    self.stage = Stage::First(run, wires);
                    return Ok(out);
                }
                self.keep(&run, &wires)?;
                let salt = Salt::draw(keys, &stand_in(&p), fresh);
                let out = [list::send(keys, &self.view, &self.own, 0), salt.bytes().to_vec()].concat();
                self.stage = Stage::Opened(salt);
                Ok(out)
            }
            Stage::Opened(salt) => {
                let at = list::bytes(&p.terms, &parts(&p, 1)).1.min(reply.len());
                let slots = list::take(keys, &self.view, (&parts(&p, 1), &self.own), &reply[..at], 0)?;
                let (request, (wires, plan)) = (Request::decode(&reply[at..], p.terms.n)?, second(&p)?);
                if request.body[..] != after(&self.view, 1, &slots)[..] {
                    return Err(Abort::Order);
                }
                let given = self.given(keys.me(), &slots)?;
                let (run, out) = Run::start(keys, plan, &request, salt, (given, Vec::new()), &short)?;
                self.stage = Stage::Second(run, wires);
                Ok(out)
            }
            Stage::Second(mut run, wires) => {
                if let Some(out) = run.step(keys, reply, &short)? {
                    self.stage = Stage::Second(run, wires);
                    return Ok(out);
                }
                self.tests(&run, &wires)?;
                self.stage = Stage::Listed(2);
                Ok(list::send(keys, &self.view, &self.own, 0))
            }
            Stage::Listed(number) if number < 4 => {
                let slots = list::take(keys, &self.view, (&parts(&p, number), &self.own), reply, 0)?;
                if number == 2 {
                    self.judge(&slots)?
                } else {
                    self.public_key(keys.me(), &slots)?
                }
                (self.view, self.stage) = (after(&self.view, number + 1, &slots), Stage::Listed(number + 1));
                Ok(list::send(keys, &self.view, &self.own, 0))
            }
            _ => Err(Abort::Order),
        }
    }

    /// At the pass of the first batch: what it keeps, and its points of s + 4 + r and of both D_i.
    fn keep(&mut self, run: &Run, w: &First) -> Result<(), Abort> {
        let (mut open, gamma) = (points::<Wide>(run, w.packed)?, points::<Wide>(run, w.gamma)?);
        open.add_scaled(&points(run, w.masks[0])?, 1);
        let mut masked = points::<Wide>(run, w.rho)?.part(0, 1);
        let sums = [gamma.part(0, 1), points(run, w.spread)?];
        for b in 0..2 {
            points::expand::<Wide>(&[points::lane_in::<Wide>(b)], 1).apply(&sums[b], &mut masked);
        }
        let (mut bits, mut masks, mut result) = (Planes::<Bit>::new(8, 128), Vec::with_capacity(5), Ok(()));
        for i in 0..128 {
            if result.is_ok() {
                result = put_bit(run, w.bits[place(i)], i, &mut bits);
            }
        }
        for i in 2..7 {
            if result.is_ok() {
                result = put_mask(run, w.masks[i], &mut masks);
            }
        }
        result?;
        let (equal, tests, seed) = (points(run, w.equal)?, points(run, w.masks[1])?, points(run, w.seed)?);
        let (stored, key, turns) = (points(run, w.stored)?, Planes::new(1, 0), Planes::new(1, 0));
        self.kept = Some(Box::new(Kept { equal, stored, gamma, bits, masks, tests, seed, key, turns }));
        (self.view, self.own) = (after(&run.digest()?, 0, &[]), vec![Data::Wide(open), Data::Wide(masked)]);
        Ok(())
    }

    /// The given wires of the second batch. Test if a D_i is 2^64 - 1.
    fn given(&mut self, me: usize, slots: &[Data]) -> Result<Vec<Data>, Abort> {
        let (p, open, masked) = (&self.profile, view::<Wide>(&slots[0])?, view::<Wide>(&slots[1])?);
        let Some(kept) = &self.kept else { return Err(Abort::Order) };
        let (count, to) = (wires(p), enter::<Q>(&p.terms, me));
        let mut values = Planes::<Q>::new(p.terms.slots, 4 * count);
        for i in 0..p.values() * count {
            let e = value(open, i / count, i % count) % mldsa::Q as u64;
            values.data[i] = mldsa::ring::sub(e as u32, 4);
        }
        let (mut gap, mut picks) = (to.times(&values), Planes::<Q>::new(1, p.turns()));
        for i in 0..4 * count {
            gap.data[i] = mldsa::ring::sub(gap.data[i], kept.masks[i / count].data[i % count]);
        }
        for s in 0..p.turns() {
            picks.data[s] = to.at[s] as u32;
        }
        let mut bounds = Planes::<Bit>::new(p.values(), 128);
        for b in 0..2 {
            self.shown[b] = value(masked, b, 0);
            let both = [self.shown[b].wrapping_add(1), self.shown[b].wrapping_sub(self.caps[b])];
            for i in 0..128 {
                Bit::put(bounds.plane_mut(b), i, both[i % 2] >> place(i));
            }
        }
        if self.shown[0] == u64::MAX || self.shown[1] == u64::MAX {
            return Err(Abort::Test);
        }
        let bounds = enter::<Bit>(&p.terms, me).times(&bounds);
        Ok(vec![Data::Q(gap), Data::Q(picks), Data::Bit(kept.bits.clone()), Data::Bit(bounds)])
    }

    /// At the pass of the second batch: its points of the comparisons and of the sums of the twelve tests.
    fn tests(&mut self, run: &Run, w: &[Wire; 3]) -> Result<(), Abort> {
        let Some(kept) = &mut self.kept else { return Err(Abort::Order) };
        (kept.key, kept.turns) = (points::<Q>(run, w[0])?.part(0, BOTH), points(run, w[1])?);
        let (under, mut weights) = (points::<Bit>(run, w[2])?, vec![0; BOTH]);
        let mut verdict = under.part(0, 1);
        verdict.add_scaled(&under.part(1, 1), 1);
        self.view = after(&run.digest()?, 2, &[]);
        let mut coins = hash::oracle("frazil-large/weights", &[&self.view]);
        let (mut wide, mut long) = (kept.tests.clone(), kept.masks[4].clone());
        for k in 0..TESTS {
            hash::residues(&mut coins, &mut weights);
            for c in 0..8 {
                let (plane, mut sum) = (kept.equal.plane(c), 0u64);
                for i in 0..BOTH {
                    sum = sum.wrapping_add(plane[i].wrapping_mul(weights[i] as u64));
                }
                Wide::put(wide.plane_mut(c), k, sum);
            }
            let mut sum = 0u64;
            for i in 0..BOTH {
                sum = sum.wrapping_add((kept.key.data[i] as u64 + 4).wrapping_mul(weights[i] as u64));
            }
            Q::put(&mut long.data, k, seed_engine::fq::reduce_word(sum) as u64);
        }
        self.own = vec![Data::Bit(verdict), Data::Wide(wide), Data::Q(long)];
        Ok(())
    }

    /// Test unless the key passes and both copies agree.
    fn judge(&mut self, slots: &[Data]) -> Result<(), Abort> {
        let (verdict, wide, long) =
            (view::<Bit>(&slots[0])?, view::<Wide>(&slots[1])?, view::<Q>(&slots[2])?);
        let (Some(kept), mut good) = (&self.kept, true) else { return Err(Abort::Order) };
        for b in 0..2 {
            good &= value(verdict, b, 0) ^ (self.shown[b] < self.caps[b]) as u64 == 1;
        }
        for k in 0..if rule::holds(self.without, rule::TIE) { TESTS } else { 0 } {
            good &= wide.plane(0)[k] % mldsa::Q as u64 == long.plane(0)[k] as u64;
        }
        self.own = vec![Data::Bit(kept.seed.clone())];
        if good { Ok(()) } else { Err(Abort::Test) }
    }

    /// After rho: its points of t, kappa to a wire. Test if ExpandA runs out of bytes.
    fn public_key(&mut self, me: usize, slots: &[Data]) -> Result<(), Abort> {
        self.rho = seed_of(view::<Bit>(&slots[0])?);
        let ((a, whole), terms) = (mldsa::sample::try_expand_a(MlDsa65, &self.rho), &self.profile.terms);
        let (Some(kept), true) = (&self.kept, whole) else { return Err(Abort::Test) };
        let (mut s1, mut t) = ([[0; 256]; 5], [[0; 256]; 6]);
        s1.as_flattened_mut().copy_from_slice(&kept.key.data[..PLACES[0]]);
        a.times(&s1, &mut t);
        let each = by_slot(terms.slots, &t, &kept.key.data[PLACES[0]..]);
        self.own = vec![Data::Q(enter::<Q>(terms, me).times(&each))];
        s1.zeroize();
        t.zeroize();
        Ok(())
    }

    /// Takes the last reply, and gives the share if its list holds. Order on other keys than those of new, and
    /// Used if tr is among the stored ones.
    pub fn finish(
        mut self,
        keys: &Keys,
        stored: &[Digest],
        reply: &[u8],
        fresh: &[u8; 32],
    ) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let (Some(kept), true) = (self.kept.take(), self.waits_for_end()) else {
                return Err(Abort::Order);
            };
            if !hash::same(&keys_digest(keys), &self.keys) {
                return Err(Abort::Order);
            }
            let slots = list::take(keys, &self.view, (&parts(&self.profile, 4), &self.own), reply, 0)?;
            let group = group(&self.profile, &keys.name(), &self.view, &self.rho, &slots)?;
            if stored.contains(&group.tr) {
                return Err(Abort::Used);
            }
            let mut ring = Planes::<Small>::new(8, kept.stored.count);
            for i in 0..ring.data.len() {
                ring.data[i] =
                    (kept.stored.data[i] as u32).wrapping_sub(4 * (i < ring.count) as u32) & 0x1ffff;
            }
            let vectors = Vectors { ring, gamma: kept.gamma.clone(), turns: kept.turns.clone() };
            Ok(Share::new(group, keys, vectors, fresh))
        })
    }
}

/// The sums of both vectors, with coefficient i in plane i modulo the slots.
fn by_slot(slots: usize, t: &[[u32; 256]; 6], s2: &[u32]) -> Planes<Q> {
    let mut out = Planes::<Q>::new(slots, PLACES[1].div_ceil(slots));
    for i in 0..PLACES[1] {
        out.plane_mut(i % slots)[i / slots] = mldsa::ring::add(t[i / 256][i % 256], s2[i]);
    }
    out
}

/// Puts the point of a wire over bits into lane i.
fn put_bit(run: &Run, w: Wire, i: usize, bits: &mut Planes<Bit>) -> Result<(), Abort> {
    let bit = points::<Bit>(run, w)?;
    for c in 0..8 {
        Bit::put(bits.plane_mut(c), i, bit.plane(c)[0]);
    }
    Ok(())
}

/// Appends the points of a vector of residues.
fn put_mask(run: &Run, w: Wire, masks: &mut Vec<Planes<Q>>) -> Result<(), Abort> {
    masks.push(points::<Q>(run, w)?);
    Ok(())
}

/// The bit of a mask that lane i of a comparison reads. Lanes go by the reversed number of the bit, two to a bit.
fn place(i: usize) -> usize {
    ((i as u8 >> 1).reverse_bits() >> 2) as usize
}

/// The coordinator's part. Messages come and go in the order of the holders.
pub struct Host {
    profile: Profile,
    setup: Digest,
    relay: Option<Relay>,
    /// The number of the next list, or 0 before the salts and 5 at the end.
    number: usize,
    view: Digest,
    rho: [u8; 32],
    group: Option<Group>,
}

impl Host {
    /// For a profile and the name of the set-up (Keys::name).
    pub fn new(p: &Profile, setup: &Digest) -> Result<Host, Abort> {
        let host = Host {
            profile: *p,
            setup: *setup,
            relay: None,
            number: 0,
            view: [0; 64],
            rho: [0; 32],
            group: None,
        };
        if p.valid() { Ok(host) } else { Err(Abort::Order) }
    }

    /// The request on the salts that end the messages, which it cuts off.
    fn request(&mut self, plan: Plan, body: &[u8], messages: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let mut salts = vec![[0; 64]; messages.len()];
        for j in 0..messages.len() {
            salts[j].copy_from_slice(&messages[j][messages[j].len() - 64..]);
        }
        let request = Request { kid: stand_in(&self.profile), setup: self.setup, body: body.to_vec(), salts };
        self.relay = Some(Relay::new(plan, &request)?);
        Ok(request.encode())
    }

    /// Takes the messages of a round, the salts first, and gives the replies. Each error ends it.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let out = self.answer(messages);
        if out.is_err() {
            (self.relay, self.number) = (None, 5);
        }
        out
    }

    fn answer(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (p, number) = (self.profile, self.number);
        if let Some(relay) = &mut self.relay {
            let out = relay.round(messages)?;
            if relay.ended() {
                self.view = after(&relay.digest(), 2 * (number - 1), &[]);
                self.relay = None;
            }
            return Ok(out);
        }
        if number > 4 || messages.len() != p.terms.n {
            return Err(Abort::Order);
        }
        let (mut lists, salted) = (Vec::with_capacity(messages.len()), 64 * (number < 2) as usize);
        let mut good = true;
        for j in 0..messages.len() {
            good &= messages[j].len() >= salted && (number != 0 || messages[j].len() == 64);
            if good {
                lists.push(messages[j][..messages[j].len() - salted].to_vec());
            }
        }
        if !good {
            return Err(Abort::Malformed);
        }
        self.number += 1;
        if number == 0 {
            return Ok(vec![self.request(first(&p)?.1, &[], messages)?; p.terms.n]);
        }
        let (mut out, slots) = list::relay(&p.terms, &parts(&p, number), &lists)?;
        if number == 1 {
            let request = self.request(second(&p)?.1, &after(&self.view, 1, &slots), messages)?;
            for j in 0..out.len() {
                out[j].extend_from_slice(&request);
            }
        } else if number == 4 {
            self.group = Some(group(&p, &self.setup, &self.view, &self.rho, &slots)?);
        } else {
            if number == 3 {
                self.rho = seed_of(view::<Bit>(&slots[0])?);
            }
            self.view = after(&self.view, number + 1, &slots);
        }
        Ok(out)
    }

    /// After the last replies, the group as the coordinator saw it. Only a holder's share vouches for a key.
    pub fn group(&self) -> Option<&Group> {
        self.group.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn masks_read_request_and_keys() {
        let first = |stored: &[u8], request: &[u8]| match &chosen(
            &Profile::row(5, 7, 2).unwrap(),
            &[1; 64],
            stored,
            request,
        )[1]
        {
            Data::Wide(m) => m.data.clone(),
            _ => Vec::new(),
        };
        assert!(first(b"a", b"b") != first(b"a", b"c") && first(b"a", b"b") != first(b"c", b"b"));
    }

    #[test]
    fn nine_values_have_equal_masses() {
        let mut mass = [0u64; 16];
        for (j, (keep, other)) in NINE.iter().enumerate() {
            mass[j] += keep;
            mass[*other as usize] += (1 << 40) - keep;
        }
        assert!(mass[..9].iter().all(|m| (9 * m).abs_diff(16 << 40) < 32) && mass[9..] == [0; 7]);
        assert_eq!((place(0), place(1), place(64), place(2), place(127)), (0, 0, 1, 32, 63));
    }
}
