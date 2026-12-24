//! A pool of kits: its program, and the values that a preparer computes between its rounds.
use crate::Abort;
use crate::items;
use crate::items::Blinds;
use crate::items::Kit;
use crate::key::Share;
use crate::profile::Kind;
use crate::profile::Profile;
use crate::tables;
use crate::tables::Sums;
use nunatak_cores::circuit;
use nunatak_cores::circuit::Builder;
use seed_engine::Set;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::lifts;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::prime::P;
use seed_engine::prime::Six;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroizing;

/// The most kits of a pool.
pub const MOST: usize = 1024;
/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;
/// The fair bits of a coin: four and 47 for each digit, and 47 for the top bit.
const FAIR: usize = 10 * 51 + 47;

/// Appends the four bits of a digit, from four index bits and 47 fair bits.
fn digit<C: Sums>(c: &mut C, cells: &[tables::Cell], bits: &[C::Bits], out: &mut Vec<C::Bits>) {
    let products = tables::products(c, &bits[..4]);
    let keep = tables::below(c, cells, &products, &bits[4..]);
    let forms = tables::choice(c, cells, &products, keep, &[]);
    for i in 0..4 {
        out.push(c.keep(vec![(forms[i].0, forms[i].1)], forms[i].2));
    }
}

/// The 41 bits of the coin E, from its fair bits.
fn coin<C: Sums>(c: &mut C, scale: usize, fair: &[C::Bits]) -> Vec<C::Bits> {
    let (row, mut out) = (tables::row(scale), Vec::new());
    for g in 0..10 {
        digit(c, &tables::DIGITS[row][g], &fair[51 * g..51 * (g + 1)], &mut out);
    }
    let top = tables::below(c, &[(tables::TOP[row], 0)], &[], &fair[510..]);
    for i in 29..40 {
        out[i] = c.keep(vec![(out[i], top)], Some(out[i]));
    }
    out.push(top);
    out
}

/// The products of the top six bits of the sum of the public number e, the bits beta and the coin.
fn cells<C: Sums>(c: &mut C, e: &[C::Shown], beta: &[C::Bits], coin: &[C::Bits]) -> Vec<C::Bits> {
    let (mut columns, mut carry) = (vec![vec![c.flip(beta[0], e[0]), coin[0]]], c.and(beta[0], e[0]));
    for i in 1..41 {
        let both = c.xor(beta[i], carry);
        columns.push(vec![c.flip(both, e[i]), coin[i]]);
        if i < 40 {
            let linear = c.and(both, e[i]);
            carry = c.keep(vec![(beta[i], carry)], Some(linear));
        }
    }
    let sum = circuit::add(c, columns);
    tables::products(c, &sum[35..])
}

/// The wires of the kits of one slot, with one lane for each.
pub struct Slot {
    /// The bits under the coin.
    #[cfg(feature = "lab")]
    pub fair: Vec<Wire>,
    /// The mask modulo P and its second form.
    pub mask: (Wire, Wire),
    /// The drawn values under the bits beta, and their squares.
    pub lifted: Vec<(Wire, Public)>,
    /// The second form less the number beta, its reply and the bits of the reply.
    pub covered: (Wire, Public, Vec<Public>),
    /// The products of the top six bits of o.
    pub products: Vec<Wire>,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The signers and the preparers.
    pub sets: (Set, Set),
    /// The kits.
    pub count: usize,
    /// The slots that hold a kit.
    pub slots: Vec<Slot>,
    /// In the first kind the blinds, the screens and the factors, each modulo P and over K.
    pub first: Vec<(Wire, Wire)>,
}

/// Step 2.
fn squares(c: &mut Builder, lanes: usize) -> (Vec<(Wire, Public)>, Vec<Wire>) {
    let (mut lifted, mut beta) = (Vec::new(), Vec::new());
    for i in 0..41 {
        let both = items::square(c, 41 - i, lanes);
        lifted.push(both);
        beta.push(c.program.low(both.0));
    }
    (lifted, beta)
}

fn slot(c: &mut Builder, scale: usize, linear: Set, lanes: usize) -> Slot {
    let (mask, mut bits) = (c.program.source_down(lanes), Vec::new());
    let (fair, (lifted, beta)) = (items::bits(c, FAIR, lanes), squares(c, lanes));
    let covered = c.program.given(Ring::Z(41), lanes, 1, 0);
    let reply = c.program.open(Form::linear(covered), linear, 0);
    for _ in 0..41 {
        bits.push(c.program.given_public(lanes, 2));
    }
    let coin = coin(c, scale, &fair);
    let products = cells(c, &bits, &beta, &coin);
    for a in 1..64 {
        c.program.output(products[a]);
    }
    Slot {
        #[cfg(feature = "lab")]
        fair,
        mask,
        lifted,
        covered: (covered, reply, bits),
        products,
    }
}

/// The sources of the first kind.
fn further(c: &mut Builder, p: &Profile, count: usize) -> Vec<(Wire, Wire)> {
    let mut out = Vec::new();
    for i in 0..if p.kind == Kind::First { 3 } else { 0 } {
        let each = [1, count, count * p.t][i];
        let over_p = c.program.source(Family::All, Ring::P, 6 * each);
        out.push((over_p, c.program.source(Family::All, Ring::K, each)));
    }
    out
}

impl Layout {
    /// The layout and the plan. Order if the sets or the count are not admitted.
    pub fn new(
        p: &Profile,
        terms: &Terms,
        signers: Set,
        preparers: Set,
        count: usize,
    ) -> Result<(Layout, Plan), Abort> {
        let ((mut c, linear), mut slots) = (items::builder(p, terms, signers, preparers)?, Vec::new());
        if count == 0 || count > MOST {
            return Err(Abort::Order);
        }
        for s in 0..terms.slots.min(count) {
            c.program.turn_to(s);
            slots.push(slot(&mut c, p.scale, linear, items::in_slot(count, terms.slots, s)));
        }
        let first = further(&mut c, p, count);
        Ok((Layout { sets: (signers, preparers), count, slots, first }, c.program.finish()?))
    }
}

/// The plan for count new kits, which the coordinator hands to a Relay.
pub fn plan(p: &Profile, terms: &Terms, signers: Set, preparers: Set, count: usize) -> Result<Plan, Abort> {
    Ok(Layout::new(p, terms, signers, preparers, count)?.1)
}

/// A preparer's state.
pub struct Batch {
    run: Run,
    layout: Layout,
}

/// Subtracts 2^i times the lifted bit beta_i.
fn add_bit(run: &Run, l: &Slot, i: usize, x: &mut [u64]) -> Result<(), Abort> {
    lifts::add(x, run.wide(l.lifted[i].0), run.public_wide(l.lifted[i].1), None, (1u64 << i).wrapping_neg())
}

/// Gives the second form less the number beta.
fn cover(run: &mut Run, l: &Slot) -> Result<(), Abort> {
    let (mut x, mut state) = (Zeroizing::new(run.wide(l.mask.1).to_vec()), Ok(()));
    for i in 0..41 {
        if state.is_ok() {
            state = add_bit(run, l, i, &mut x);
        }
    }
    state?;
    run.give_wide(l.covered.0, core::mem::take(&mut x));
    Ok(())
}

/// Bit i of each value.
fn plane(values: &[u64], i: usize) -> Vec<u64> {
    let mut out = vec![0; values.len().div_ceil(64)];
    for y in 0..values.len() {
        out[y / 64] |= ((values[y] >> i) & 1) << (y % 64);
    }
    out
}

/// Gives the bits of e.
fn show(run: &mut Run, l: &Slot) {
    let reply = run.public_wide(l.covered.1).to_vec();
    for i in 0..41 {
        run.give_public(l.covered.2[i], plane(&reply, i));
    }
}

/// What a preparer tests and gives in one slot after a reply.
fn work(run: &mut Run, l: &Slot) -> Result<(), Abort> {
    let done = run.done();
    if done == 2 {
        show(run, l);
    }
    if done == 1 { cover(run, l) } else { Ok(()) }
}

/// The point in one lane of m planes.
fn point(planes: &[u64], m: usize, at: usize) -> u8 {
    let mut out = 0;
    for c in 0..m {
        out |= (((planes[c * planes.len() / m + at / 64] >> (at % 64)) & 1) as u8) << c;
    }
    out
}

/// Writes the points of the 63 products in one lane.
fn products(run: &Run, l: &Slot, m: usize, at: usize, out: &mut [u8; 64]) {
    for a in 1..64 {
        out[a] = point(run.bits(l.products[a]), m, at);
    }
}

/// Element i of a pair of vectors of the first kind.
fn pair(run: &Run, wires: (Wire, Wire), i: usize) -> (Six, K) {
    (Six::of(&run.wide(wires.0)[6 * i..]), run.k(wires.1)[i])
}

/// Writes the screens and the factors of kit y among t signers.
fn screen(run: &Run, first: &[(Wire, Wire)], t: usize, y: usize, kit: &mut Kit) {
    for i in 0..t {
        kit.screens = pair(run, first[1], y);
        kit.factors.push(pair(run, first[2], t * y + i));
    }
}

impl Batch {
    /// Names the batch and gives the message of Join. The caller has read signers and count from the body.
    pub fn start(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        signers: Set,
        count: usize,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Batch::begin(share, keys, salt, request, (signers, count), 0) })
    }

    /// The same, with some rules of the engine left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: (Set, usize),
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        Batch::begin(share, keys, salt, request, order, rules)
    }

    fn begin(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        (signers, count): (Set, usize),
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let (layout, plan) =
            Layout::new(&share.group.profile, &keys.terms, signers, request.preparers, count)?;
        if request.kid != share.group.kid || keys.me != share.me || request.outsiders != 0 {
            return Err(Abort::Order);
        }
        #[cfg(feature = "lab")]
        let (run, out) = Run::start_without(keys, salt, request, &[], plan, rules)?;
        #[cfg(not(feature = "lab"))]
        let (run, out) = Run::start(keys, salt, request, &[], plan)?;
        let _ = rules;
        Ok((Batch { run, layout }, out))
    }

    /// Takes a reply, and gives the next message.
    pub fn step(&mut self, share: &Share, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.run.take(keys, reply)?;
            self.checked(share)?;
            self.run.send(keys)
        })
    }

    /// The same, with a call after this party has computed its values.
    #[cfg(feature = "lab")]
    pub fn step_with(
        &mut self,
        share: &Share,
        keys: &Keys,
        reply: &[u8],
        hook: &mut dyn FnMut(&Layout, &mut Run),
    ) -> Result<Vec<u8>, Abort> {
        self.run.take(keys, reply)?;
        self.checked(share)?;
        hook(&self.layout, &mut self.run);
        self.run.send(keys)
    }

    /// A failed public test stops the run.
    fn checked(&mut self, share: &Share) -> Result<(), Abort> {
        let result = self.work(share);
        if result.is_err() {
            self.run.stop();
        }
        result
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    fn work(&mut self, _: &Share) -> Result<(), Abort> {
        let mut state = Ok(());
        for s in 0..self.layout.slots.len() {
            if state.is_ok() {
                state = work(&mut self.run, &self.layout.slots[s]);
            }
        }
        state
    }

    /// Takes the reply to Verdict, and gives the last digest, the new kits in the order of their indexes and the blinds.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<(Digest, Vec<Kit>, Blinds), Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            let t = if self.layout.first.is_empty() { 0 } else { share.group.profile.t };
            Ok((digest, self.made(t), self.blinds(t)))
        })
    }

    fn made(&self, t: usize) -> Vec<Kit> {
        let (terms, (signers, preparers)) = (*self.run.plan().terms(), self.layout.sets);
        let (m, mut out) = (terms.small().m, Vec::with_capacity(self.layout.count));
        for y in 0..self.layout.count {
            let (slot, at, screens) = (y % terms.slots, y / terms.slots, (Six::default(), K::ZERO));
            let (mask, factors) = (self.run.wide(self.layout.slots[slot].mask.0)[at], Vec::with_capacity(t));
            out.push(Kit { signers, preparers, slot, mask, products: [1; 64], screens, factors });
            products(&self.run, &self.layout.slots[slot], m, at, &mut out[y].products);
            screen(&self.run, &self.layout.first, t, y, &mut out[y]);
        }
        out
    }

    fn blinds(&self, t: usize) -> Blinds {
        if t == 0 {
            return Blinds::default();
        }
        let (over_p, over_k) = pair(&self.run, self.layout.first[0], 0);
        Blinds(over_p, over_k)
    }
}

/// j_0(D) modulo 64, for a public D under P. The level over the circle is 9.05 times 2,529 over 2^17 at each scale.
pub fn first_cell(d: u64) -> usize {
    let under = 204800 * P as u128;
    ((204800 * 64 * d as u128 + 2288745 * P as u128).div_ceil(under) % 64) as usize
}

/// The products whose sum is b(D), one bit for each entry of Kit::products, for a public D under P.
pub fn verdict(d: u64) -> u64 {
    tables::normal(((1u64 << 33) - 1).rotate_left(first_cell(d) as u32), 6)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tables::tests::{Clear, draws, near, pick, plane};
    use nunatak_cores::circuit::Gates;

    #[test]
    fn the_cell_is_that_of_the_sum() {
        for (run, scale) in (0..30).map(|run| (run, [320, 384, 480][run % 3])) {
            let (mut c, mut next, row) = (Clear::default(), draws(run as u64), tables::row(scale));
            let (mut fair, mut want) = (Vec::new(), [0u64; 64]);
            for g in 0..10 {
                let (cells, index) = (&tables::DIGITS[row][g], core::array::from_fn(|_| next() % 16));
                let x = near(cells, &index, 47, &mut next);
                fair.extend(c.word(&index, 4));
                fair.extend(c.word(&x.map(|x| !x), 47));
                (0..64).for_each(|i| want[i] |= pick(cells, index[i] as usize, x[i]) << (4 * g));
            }
            let x = near(&[(tables::TOP[row], 0)], &[0; 64], 47, &mut next);
            fair.extend(c.word(&x.map(|x| !x), 47));
            let bits = coin(&mut c, scale, &fair);
            let edge =
                |x: u64| [x, x | 0xf_ffff_ffff, x & !0xf_ffff_ffff][(x >> 60) as usize % 3] % (1 << 41);
            let (e, beta): ([u64; 64], [u64; 64]) =
                (core::array::from_fn(|_| edge(next())), core::array::from_fn(|_| edge(next())));
            let (shown, digits): (Vec<_>, _) = ((0..41).map(|b| plane(&e, b)).collect(), c.word(&beta, 41));
            let products = cells(&mut c, &shown, &digits, &bits);
            for i in 0..64 {
                let coin = if x[i] < tables::TOP[row] { (1 << 40) + want[i] % (1 << 29) } else { want[i] };
                let (cell, d) = (((e[i] + beta[i] + coin) % (1 << 41)) >> 35, next() % P);
                assert_eq!(c.number(&bits, i), coin);
                let all: u64 = (1..64).map(|a| (c.bits[products[a]].0 >> i & 1) << a).sum::<u64>() | 1;
                assert!((0..64).all(|a| (all >> a & 1 == 1) == (a & cell == a)));
                let level = (64.0 * (d as f64 / P as f64 + 9.05 * 2529.0 / 131072.0)).ceil() as u64;
                assert_eq!((all & verdict(d)).count_ones() % 2 == 1, (cell + 128 - level) % 64 < 33);
            }
            assert!(
                (808..=816).contains(&c.kept) && products.iter().all(|&a| c.ready(a) <= 93),
                "{}",
                c.kept
            );
        }
    }
}
