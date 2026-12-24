//! A helper's run of the program of Frazil for nonces and kits.
use crate::Abort;
use crate::draw;
use crate::draw::Drawn;
use crate::forms::Both;
use crate::key::Share;
use crate::order::Order;
use frazil::batch::Layout;
use frazil::batch::Lift;
use frazil::draw::Modulus;
use frazil::items::in_slot;
use frazil::profile::BOTH;
use frazil::profile::CIRCLE;
use frazil::profile::PLACES;
use frazil::profile::Profile as Inner;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::large;
use seed_engine::lifts;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::run::Run;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What a batch gives a helper for its hand-off.
pub struct Made {
    /// The body of the request.
    pub order: Order,
    /// The name of the batch.
    pub rid: Digest,
    /// Its last digest.
    pub digest: Digest,
    /// By attempt the planes of x_1 and x_2.
    pub x: Vec<[Vec<u64>; 2]>,
    /// By attempt the points of the second form of u.
    pub u: Vec<Vec<u64>>,
    /// By kit its wires.
    pub wires: Vec<Both>,
    /// By kit the points of its verdict bits.
    pub bits: Vec<Vec<u8>>,
}

impl Drop for Made {
    fn drop(&mut self) {
        self.x.zeroize();
        self.u.zeroize();
        self.bits.zeroize();
    }
}

/// A helper's state.
pub struct Batch {
    run: Run,
    layout: Layout,
    order: Order,
    drawn: Drawn,
    /// By slot the planes of x_1 and x_2.
    x: Zeroizing<Vec<[Vec<u64>; 2]>>,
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
    /// Names the batch and gives the message of Join. The caller has read the order from the request.
    pub fn start(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        (request, order): (&Request, &Order),
        without: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let (layout, plan) = Layout::new(&share.record.profile.inner, &keys.terms, &order.inner(), 0)?;
        let (run, out) = Run::start(keys, salt, request, &[], plan)?;
        let (drawn, x) = (Drawn::default(), Zeroizing::new(Vec::with_capacity(keys.terms.slots)));
        Ok((Batch { run, layout, order: *order, drawn, x, without }, out))
    }

    /// Takes a reply, and gives the next message. The caller drops the batch at a refusal.
    pub fn step(&mut self, share: &Share, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        self.run.take(keys, reply)?;
        self.work(share, keys)?;
        self.run.send(keys)
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    fn work(&mut self, share: &Share, keys: &Keys) -> Result<(), Abort> {
        let done = self.run.done();
        if done == 0 {
            self.drawn = draw::batch(keys, &share.record.profile, &self.order, &self.run.rid(), self.without);
            self.begin(share);
        }
        let bad = done == 1 && self.odd();
        self.nonces(share.record.profile.inner.small().m)?;
        self.kits()?;
        if bad { Err(Abort::Test) } else { Ok(()) }
    }

    /// Gives what stands after Join.
    fn begin(&mut self, share: &Share) {
        for s in 0..self.layout.nonces.len() {
            self.run.give_wide(self.layout.nonces[s].minus, minus(&self.drawn.r[s]));
            self.run.give_wide(self.layout.nonces[s].key, share.ring[s].clone());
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

    /// Adds attempt y to what the batch has made.
    fn attempt(&self, p: &Inner, y: usize, out: &mut Made) {
        let (m, slot, at) = (p.small().m, y % p.slots, y / p.slots);
        let count = in_slot(self.order.counts[0], p.slots, slot);
        let shown = &self.run.public_wide(self.layout.nonces[slot].shown)[256 * at..];
        add_scaled(&Modulus::new(large::P), &mut out.u[y][..256], shown, 1 << p.ring(0));
        let first = part(&self.x[slot][0], (at, count, PLACES[0]), m, p.ring(0));
        let second = part(&self.x[slot][1], (at, count, PLACES[1]), m, p.ring(1));
        out.x.push([first, second]);
    }

    /// The same for kit y.
    fn kit(&self, p: &Inner, y: usize, out: &mut Made) {
        let (l, at) = (&self.layout.kits[y % p.slots], y / p.slots);
        let shown = Modulus::new(large::P).scaled(self.run.public_wide(l.shown)[at], 1 << CIRCLE);
        out.wires[y].p[0] = large::add(out.wires[y].p[0], shown);
        for j in 0..p.cells() {
            out.bits[y][j] = point(self.run.bits(l.verdicts[j]), p.small().m, at);
        }
    }

    /// What the batch with this last digest has made.
    fn made(&mut self, p: &Inner, digest: Digest) -> Made {
        let (order, rid, [attempts, kits, _]) = (self.order, self.run.rid(), self.order.counts);
        let (u, wires) = (core::mem::take(&mut self.drawn.u), core::mem::take(&mut self.drawn.wires));
        let (x, bits) = (Vec::with_capacity(attempts), vec![vec![0; p.cells()]; kits]);
        let mut out = Made { order, rid, digest, x, u, wires, bits };
        for y in 0..attempts {
            self.attempt(p, y, &mut out);
        }
        for y in 0..kits {
            self.kit(p, y, &mut out);
        }
        out
    }

    /// Takes the reply to Verdict, and gives what the batch has made.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<Made, Abort> {
        let digest = self.run.finish(reply)?;
        Ok(self.made(&share.record.profile.inner, digest))
    }
}
