//! A batch of nonces: its program, and the values that a preparer computes between its rounds.
use crate::Abort;
use crate::items;
use crate::items::Nonce;
use crate::key::Share;
use crate::profile::NONCE;
#[cfg(feature = "lab")]
use crate::profile::Profile;
use crate::rule;
use crate::tables;
use crate::view::Limits;
use nunatak_cores::circuit::Builder;
use seed_engine::Set;
use seed_engine::gr;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::lifts;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::prime;
use seed_engine::program::Form;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroizing;

/// The most nonces of a batch.
pub const MOST: usize = 128;
/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;

/// The wires of the nonces of one slot, with 1,280 or 256 lanes for each.
pub struct Slot {
    /// The index bits and the fair bits.
    #[cfg(feature = "lab")]
    pub fair: Vec<Wire>,
    /// The drawn values under the five bits of a place and under the sign, and their squares.
    pub lifted: Vec<(Wire, Public)>,
    /// The replies of the places that keep the five bits.
    pub kept: Vec<Public>,
    /// x.
    pub x: Wire,
    /// s_1.
    pub key: Wire,
    /// The mask r, its second form and minus r.
    pub mask: [Wire; 3],
    /// u - r.
    pub shown: Public,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The signers and the preparers.
    pub sets: (Set, Set),
    /// The nonces.
    pub count: usize,
    /// The slots that hold a nonce.
    pub slots: Vec<Slot>,
}

/// Step 2.
fn squares(c: &mut Builder, lanes: usize, sign: usize) -> Vec<(Wire, Public)> {
    let mut out = Vec::new();
    for i in 0..6 {
        out.push(items::square(c, if i < 5 { 17 - i } else { sign }, lanes));
    }
    out
}

/// The places of step 4, and the last round among them.
fn under(c: &mut Builder, forms: &[tables::Term<Wire>], lifted: &[(Wire, Public)]) -> (Vec<Public>, usize) {
    let (mut kept, mut ready) = (Vec::new(), 0);
    for i in 0..5 {
        let form = Form::product(forms[i].0, forms[i].1, forms[i].2);
        kept.push(c.program.keep_under(form, c.wide, 0, lifted[i].0).1);
        ready = ready.max(c.program.ready_public(kept[i]));
    }
    (kept, ready)
}

fn slot(c: &mut Builder, count: usize, sign: usize) -> Slot {
    let lanes = NONCE * count;
    let (fair, lifted) = (items::bits(c, 65, lanes), squares(c, lanes, sign));
    let (r, second) = c.program.source_up(256 * count);
    let (sign, products) = (c.program.low(lifted[5].0), tables::products(c, &fair[..5]));
    let keep = tables::below(c, &tables::NONCE, &products, &fair[5..]);
    let forms = tables::choice(c, &tables::NONCE, &products, keep, &[sign]);
    let (kept, ready) = under(c, &forms, &lifted);
    let (x, key) = (c.program.given(Ring::Z(17), lanes, ready, 0), c.program.given(Ring::Z(17), NONCE, 0, 0));
    let minus = c.program.given(Ring::Z(17), 256 * count, 0, 0);
    let form = Form { products: Vec::new(), linear: Some(minus), star: Some((x, key)) };
    Slot {
        #[cfg(feature = "lab")]
        fair,
        lifted,
        kept,
        x,
        key,
        mask: [r, second, minus],
        shown: c.program.open(form, c.wide, 0),
    }
}

impl Layout {
    /// The layout and the plan. Order if the sets or the count are not admitted.
    pub fn new(
        limits: &Limits,
        terms: &Terms,
        signers: Set,
        preparers: Set,
        count: usize,
    ) -> Result<(Layout, Plan), Abort> {
        let (mut c, mut slots) = (items::builder(&limits.profile, terms, signers, preparers)?.0, Vec::new());
        if count == 0 || count > MOST {
            return Err(Abort::Order);
        }
        for s in 0..terms.slots.min(count) {
            c.program.turn_to(s);
            let sign = if limits.holds(rule::SIGN) { 17 } else { 12 };
            slots.push(slot(&mut c, items::in_slot(count, terms.slots, s), sign));
        }
        Ok((Layout { sets: (signers, preparers), count, slots }, c.program.finish()?))
    }
}

/// The plan for count new nonces.
#[cfg(feature = "lab")]
pub fn plan(p: &Profile, terms: &Terms, signers: Set, preparers: Set, count: usize) -> Result<Plan, Abort> {
    Ok(Layout::new(&Limits::new(p), terms, signers, preparers, count)?.1)
}

/// A preparer's state.
pub struct Batch {
    run: Run,
    layout: Layout,
}

/// After Join: minus r, and s_1.
fn joined(run: &mut Run, l: &Slot, key: &[u64]) {
    let mut minus = run.wide(l.mask[0]).to_vec();
    for i in 0..minus.len() {
        minus[i] = minus[i].wrapping_neg();
    }
    run.give_wide(l.mask[2], minus);
    run.give_wide(l.key, key.to_vec());
}

/// Whether the reply to a square is odd.
fn odd(run: &Run, l: &Slot) -> bool {
    let mut any = 0;
    for i in 0..6 {
        let squares = run.public_wide(l.lifted[i].1);
        for k in 0..squares.len() {
            any |= squares[k] & 1;
        }
    }
    any == 1
}

/// Adds 2^i times lifted bit i, or -31 times the lifted sign.
fn add_bit(run: &Run, l: &Slot, i: usize, x: &mut [u64]) -> Result<(), Abort> {
    let (rho, squares) = (run.wide(l.lifted[i].0), run.public_wide(l.lifted[i].1));
    if i < 5 {
        lifts::add(x, rho, squares, Some(run.public_bits(l.kept[i])), 1 << i)
    } else {
        lifts::add(x, rho, squares, None, 31u64.wrapping_neg())
    }
}

/// Gives x.
fn lifted(run: &mut Run, l: &Slot) -> Result<(), Abort> {
    let (mut x, mut state) = (Zeroizing::new(vec![0; run.wide(l.lifted[0].0).len()]), Ok(()));
    for i in 0..6 {
        if state.is_ok() {
            state = add_bit(run, l, i, &mut x);
        }
    }
    state?;
    run.give_wide(l.x, core::mem::take(&mut x));
    Ok(())
}

/// What a preparer tests and gives in one slot after a reply.
fn work(run: &mut Run, l: &Slot, key: &[u64]) -> Result<(), Abort> {
    let done = run.done();
    if done == 0 {
        joined(run, l, key);
    }
    if done == 1 && odd(run, l) {
        return Err(Abort::Test);
    }
    if done == run.plan().ready(l.x) { lifted(run, l) } else { Ok(()) }
}

/// The shares a_j of the nonces of slot s, before they are cut to 17 bits.
fn weighed(run: &Run, l: &Slot, s: usize, signers: Set, me: usize, scale: usize) -> Zeroizing<Vec<u64>> {
    let terms = *run.plan().terms();
    let mut weight = gr::lagrange(terms.small(), signers, me, terms.slot(s));
    for c in 0..8 {
        weight[c] = weight[c].wrapping_mul(scale as u64);
    }
    Zeroizing::new(gr::first(terms.small(), run.wide(l.x), &weight))
}

/// The points of u for nonce number at of a slot.
fn product(run: &Run, l: &Slot, at: usize) -> Vec<u64> {
    let (second, shown, mut u) = (run.wide(l.mask[1]), run.public_wide(l.shown), vec![0; 256]);
    for i in 0..256 {
        u[i] = prime::add(second[256 * at + i], prime::up(shown[256 * at + i]));
    }
    u
}

/// The share of nonce number at of slot s, or nothing at a helper.
fn share_of(shares: &[Zeroizing<Vec<u64>>], s: usize, at: usize) -> Vec<u32> {
    if shares.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0; NONCE];
    for i in 0..NONCE {
        out[i] = (shares[s][NONCE * at + i] & gr::mask(17)) as u32;
    }
    out
}

impl Batch {
    /// Names the batch and gives the message of Join. The caller has read signers and count from the body.
    pub fn start(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        limits: &Limits,
        signers: Set,
        count: usize,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Batch::begin(share, keys, salt, request, limits, (signers, count), 0) })
    }

    /// The same, with some rules of the engine left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        limits: &Limits,
        order: (Set, usize),
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        Batch::begin(share, keys, salt, request, limits, order, rules)
    }

    fn begin(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        limits: &Limits,
        (signers, count): (Set, usize),
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let (layout, plan) = Layout::new(limits, &keys.terms, signers, request.preparers, count)?;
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

    fn work(&mut self, share: &Share) -> Result<(), Abort> {
        let mut state = Ok(());
        for s in 0..self.layout.slots.len() {
            if state.is_ok() {
                state = work(&mut self.run, &self.layout.slots[s], &share.ring[s]);
            }
        }
        state
    }

    /// Takes the reply to Verdict, and gives the last digest with the new nonces in the order of their indexes.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<(Digest, Vec<Nonce>), Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            Ok((digest, self.made(share)))
        })
    }

    fn made(&self, share: &Share) -> Vec<Nonce> {
        let (slots, (signers, preparers)) = (self.run.plan().terms().slots, self.layout.sets);
        let (mut shares, mut out) = (Vec::new(), Vec::with_capacity(self.layout.count));
        for s in 0..if (signers >> share.me) & 1 == 1 { self.layout.slots.len() } else { 0 } {
            let scale = share.group.profile.scale;
            shares.push(weighed(&self.run, &self.layout.slots[s], s, signers, share.me, scale));
        }
        for y in 0..self.layout.count {
            let (s, at) = (y % slots, y / slots);
            let u = product(&self.run, &self.layout.slots[s], at);
            out.push(Nonce { signers, preparers, share: share_of(&shares, s, at), u });
        }
        out
    }
}
