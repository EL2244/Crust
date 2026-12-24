//! A preparer's part ahead of the message: the batch, roots, the run for u, Commit and the audit.
use crate::Abort;
use crate::Group;
use crate::Profile;
use crate::audit;
use crate::audit::Opening as Opened;
use crate::audit::Sums;
use crate::audit::Weights;
use crate::batch;
use crate::batch::Layout;
use crate::batch::Opening;
use crate::batch::Row;
use crate::case;
use crate::commit;
use crate::commit::At;
use crate::dead::Aid;
use crate::dead::Own;
use crate::draw;
use crate::draw::OfAttempt;
use crate::draw::OfKit;
use crate::holder::Holder;
use crate::items::Attempt;
use crate::items::Kit;
use crate::items::Name;
use crate::items::Source;
use crate::items::upto;
use crate::letter::Reader;
use crate::rule;
use crate::stock::Held;
use crate::stock::Mark;
use crate::stock::Ready;
use crate::stock::Stock;
use frazil::batch::Kits;
use frazil::batch::Lift;
use frazil::draw::Modulus;
use frazil::profile::BOTH;
use frazil::profile::CIRCLE;
use frazil::profile::PLACES;
use frazil::sources;
use frazil::sources::Want;
use frazil::view;
use frazil::view::COMMITMENT;
use seed_engine::firm::account::Sheet;
use seed_engine::firm::crew::Crew;
use seed_engine::firm::tally::Birth;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::large;
use seed_engine::lifts;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 19;

/// A nonce, from the pass of Join until its Commit, the end of its audit, or the loss of its batch.
pub struct Nonce {
    /// The planes of (x_1, 2 x_2) modulo 2^17.
    pub x: Zeroizing<Vec<u64>>,
    /// The sources in several forms.
    pub drawn: OfAttempt,
    /// The description.
    pub described: Vec<u8>,
    /// At a member its keys, its Commit and the salt of its leaf.
    pub keys: Zeroizing<Vec<K>>,
    /// See keys.
    pub message: Zeroizing<Vec<u8>>,
    /// See keys.
    pub salt: Zeroizing<[u8; 32]>,
}

/// How far the batch has come.
pub enum Stage {
    /// The batch runs, or its tally has failed.
    Batch(Box<Run>, Layout),
    /// The batch was opened, or its Join has failed.
    Dead(Box<Run>, Own),
    /// The run for u is under way, or its tally has failed.
    Run(Box<Run>, Opening),
    /// Commit was sent.
    Passed,
    /// It holds nothing.
    Over,
}

/// One batch, from Join to the end of its audit.
pub struct Ahead {
    pub source: Source,
    pub stage: Stage,
    /// The last digests of the batch and of the run.
    pub digest: Digest,
    pub last: Digest,
    pub nonces: Vec<Option<Box<Nonce>>>,
    pub kits: Zeroizing<Vec<OfKit>>,
    /// The audited attempts, and the bytes of (A2) once it has answered.
    pub audited: Vec<usize>,
    pub late: Option<[u8; 32]>,
    /// Whether it has sent the points of single keys, and whether it has given its account.
    pub single: bool,
    proved: bool,
}

/// The planes of count lanes from lane at on, among m planes.
fn lanes(x: &[u64], m: usize, at: usize, count: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(m * count);
    for c in 0..m {
        out.extend_from_slice(&x[x.len() / m * c + at..][..count]);
    }
    out
}

/// Whether a call was refused with Test.
fn tested(taken: &Result<(), Abort>) -> bool {
    matches!(taken, Err(Abort::Test))
}

/// The planes of the lanes that a nonce reads.
fn read(run: &Run, reads: &[(Wire, usize, usize)], m: usize) -> Vec<Vec<u64>> {
    let mut rho = Vec::with_capacity(reads.len());
    for i in 0..reads.len() {
        rho.push(lanes(run.wide(reads[i].0), m, reads[i].1, reads[i].2));
    }
    rho
}

/// Describes nonce number a and forms its planes.
fn describe(
    place: &mut Option<Box<Nonce>>,
    (layout, source, run): (&Layout, &Source, &Run),
    (a, m): (usize, usize),
    rho: &[Vec<u64>],
) -> Result<(), Abort> {
    let Some(nonce) = place else { return Ok(()) };
    nonce.described = layout.describe(source, run, a);
    nonce.x = batch::nonce(m, &nonce.described, rho)?;
    Ok(())
}

/// The own keys for Commit of all attempts.
fn own_keys(p: &Profile, source: &Source, me: usize) -> Vec<Want> {
    let mut wants = Vec::new();
    for a in 0..source.order.attempts {
        let at = At::new(p, source, a);
        if at.sends(1, me) {
            wants.extend_from_slice(&at.keys_of(me));
        }
    }
    wants
}

/// A nonce with its sources, which move, and its keys.
fn fresh(drawn: &mut OfAttempt, keys: &[K]) -> Box<Nonce> {
    Box::new(Nonce {
        x: Zeroizing::new(Vec::new()),
        drawn: core::mem::take(drawn),
        described: Vec::new(),
        keys: Zeroizing::new(keys.to_vec()),
        message: Zeroizing::new(Vec::new()),
        salt: Zeroizing::new([0; 32]),
    })
}

/// All nonces.
fn nonces(
    p: &Profile,
    source: &Source,
    me: usize,
    drawn: &mut [OfAttempt],
    keys: &[K],
) -> Vec<Option<Box<Nonce>>> {
    let (mut out, mut from) = (Vec::with_capacity(drawn.len()), 0);
    for a in 0..drawn.len() {
        let count = p.panels[1] * At::new(p, source, a).sends(1, me) as usize;
        out.push(Some(fresh(&mut drawn[a], &keys[from..from + count])));
        from += count;
    }
    out
}

/// Minus the m planes of the scaled masks of the count kits of slot s.
fn unmasked(kits: &[OfKit], (slots, s): (usize, usize), m: usize, count: usize) -> Zeroizing<Vec<u64>> {
    let mut sum = Zeroizing::new(vec![0u64; m * count]);
    for i in 0..m * count {
        sum[i] = (kits[slots * (i % count) + s].scaled[i / count] as u64).wrapping_neg();
    }
    sum
}

fn add_plain(sum: &mut [u64], drawn: &[u64], weight: u64) {
    for k in 0..sum.len() {
        sum[k] = sum[k].wrapping_add(drawn[k].wrapping_mul(weight));
    }
}

/// Adds a lifted bit under its weight.
fn add_lift(run: &Run, lift: &Lift, weight: u64, sum: &mut [u64]) {
    let drawn = run.wide(lift.drawn);
    match (lift.square, lift.kept) {
        (Some(x), Some(p)) => {
            lifts::add_even(sum, drawn, run.public_wide(x), Some(run.public_bits(p)), weight)
        }
        (Some(x), None) => lifts::add_even(sum, drawn, run.public_wide(x), None, weight),
        (None, _) => add_plain(sum, drawn, weight),
    }
}

/// The same for all bits of the kits of a slot.
fn add_lifts(run: &Run, l: &Kits, sum: &mut [u64]) {
    for i in 0..l.circle.len() + l.low.len() {
        let (lift, weight) = batch::weighed(l, i);
        add_lift(run, &lift, weight, sum);
    }
}

/// Forms the Commit of a member and the salt of its leaf, and appends the leaf.
fn commit_to(
    place: &mut Option<Box<Nonce>>,
    (group, at, me): (&Group, &At, usize),
    coins: &[u8; 64],
    leaves: &mut Vec<Digest>,
) {
    let Some(n) = place else { return };
    if at.sends(1, me) {
        let (first, second) = (at.part(&group.profile, 0, me, &n.x), at.part(&group.profile, 1, me, &n.x));
        n.message = at.form(group, me, (&first, &second, &n.drawn.mask), &n.keys);
        let index = (at.index as u16).to_le_bytes();
        hash::oracle("frazil-robust/salt", &[coins, &at.rid, &index, &[me as u8]]).squeeze(&mut n.salt[..]);
        leaves.push(at.leaf(me, &n.salt[..], &n.message));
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

/// Kit y, with no mask yet.
fn kit(p: &Profile, m: usize, (layout, source, run): (&Layout, &Source, &Run), y: usize) -> Kit {
    let (l, at, mut bits) = (&layout.kits[source.slot(y)], y / source.slots, vec![0; p.cells()]);
    for j in 0..p.cells() {
        bits[j] = point(run.bits(l.verdicts[j]), m, at);
    }
    Kit { mask: 0, bits, told: layout.told(source, run, y) }
}

/// Moves a kit out, with its mask.
fn masked(modulus: &Modulus, from: &mut Kit, mask: u64) -> Box<(Kit, Mark)> {
    let mask = modulus.add(mask, modulus.scaled(from.told.shown as u64, 1 << CIRCLE));
    Box::new((Kit { mask, bits: core::mem::take(&mut from.bits), told: from.told }, Mark::Free))
}

/// Writes plane c of a nonce and of minus its r.
fn lay(place: &Option<Box<Nonce>>, c: usize, x: &mut [u64], minus: &mut [u64]) {
    let Some(n) = place else { return };
    x.copy_from_slice(&n.x[BOTH * c..][..BOTH]);
    for i in 0..256 {
        minus[i] = n.drawn.r[256 * c + i].wrapping_neg();
    }
}

/// The reply with zeros from byte cut on.
fn blanked(reply: &[u8], cut: usize) -> Vec<u8> {
    let mut out = reply.to_vec();
    for i in cut..out.len() {
        out[i] = 0;
    }
    out
}

/// e_u of all attempts.
fn all_shown(opening: &Opening, source: &Source, run: &Run, count: usize) -> Vec<Vec<u32>> {
    let mut out = Vec::with_capacity(count);
    for a in 0..count {
        out.push(opening.shown(source, run, a));
    }
    out
}

/// Appends what a member sends at its pass.
fn open_one(n: &Nonce, (p, at, me): (&Profile, &At, usize), audited: bool, out: &mut Vec<u8>) {
    if audited && at.sends(1, me) {
        let (first, second) = (at.part(p, 0, me, &n.x), at.part(p, 1, me, &n.x));
        let (centres, mask) = ([first.to_vec(), second.to_vec()], n.drawn.mask.clone());
        Opened { salt: *n.salt, keys: n.keys.to_vec(), centres, mask }.put(out);
    } else if at.sends(1, me) {
        out.extend_from_slice(&n.salt[..]);
        out.extend_from_slice(&n.message);
    }
}

/// The same, if the nonce is held.
fn open_at(
    place: &Option<Box<Nonce>>,
    (p, at, me): (&Profile, &At, usize),
    audited: bool,
    out: &mut Vec<u8>,
) -> bool {
    let Some(n) = place else { return false };
    open_one(n, (p, at, me), audited, out);
    true
}

/// The attempt that waits for its commitment.
fn waiting(place: &Option<Box<Nonce>>, modulus: &Modulus, shown: Vec<u32>) -> Option<Box<Ready>> {
    let Some(n) = place else { return None };
    let (lanes, mut u) = (n.drawn.lanes.clone(), n.drawn.u.clone());
    for i in 0..u.len() {
        u[i] = modulus.add(u[i], modulus.scaled(shown[i] as u64, 1 << 17));
    }
    Some(Box::new(Ready { data: Attempt { lanes, u, shown }, w: Vec::new(), d: [0; 64], mark: Mark::Sent }))
}

/// Takes the commitment of an attempt that waits for it. False if the bytes hold no such values.
fn take_one(place: &mut Option<Box<Ready>>, name: &Name, bytes: &[u8]) -> bool {
    let Some(ready) = place else { return true };
    if ready.mark != Mark::Sent {
        return true;
    }
    let Ok(values) = wire::take_values(bytes, PLACES[1], 14) else { return false };
    for i in 0..values.len() {
        ready.w.push(values[i] as u16);
    }
    (ready.d, ready.mark) = (view::attempt(name, bytes), Mark::Free);
    true
}

/// Marks sums that were sent as public.
fn sent(sums: &[Sums]) {
    for i in 0..sums.len() {
        ct::open_slice(&sums[i].x[0]);
        ct::open_slice(&sums[i].x[1]);
        ct::open_slice(core::slice::from_ref(&sums[i].mu));
        ct::open_slice(core::slice::from_ref(&sums[i].keys));
    }
}

/// Opens a batch whose tally has failed. After a failed Join nothing opens.
fn opened(run: &mut Run, layout: &Layout, slots: usize) -> Result<Aid, Abort> {
    if run.phase() == Phase::Apart {
        return Ok(Aid::default());
    }
    if run.phase() != Phase::Closed || run.done() != run.plan().rounds() {
        return Err(Abort::Order);
    }
    let aid = Aid::new(layout, slots, run);
    run.open_batch()?;
    Ok(aid)
}

/// The kind of the question that asks for a signed value of a key.
const CLAIM: u8 = 8;

/// Whether share and seeds give their digest again, if the question asks for a signed value.
fn whole(h: &Holder, request: &[u8]) -> bool {
    request.is_empty() || request[0] != CLAIM || h.share.fits(&h.keys)
}

/// A case, the shadow's sheet and what goes beside the case.
type Made = (Vec<u8>, Sheet, Vec<u8>);

impl Ahead {
    fn of(source: Source, stage: Stage) -> Ahead {
        let (nonces, kits, audited) = (Vec::new(), Zeroizing::new(Vec::new()), Vec::new());
        let (digest, last) = ([0; 64], [0; 64]);
        Ahead { source, stage, digest, last, nonces, kits, audited, late: None, single: false, proved: false }
    }

    /// Tests the request, names the batch and gives the commit of Join.
    pub fn join(h: &mut Holder, salt: Salt, request: &[u8]) -> Result<(Ahead, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let request = Request::decode(request)?;
            request.admits(&h.keys, &salt)?;
            if request.outsiders != 0 {
                return Err(Abort::Order);
            }
            let source = Source::new(h.group(), Birth::of(&request, &[]))?;
            let (layout, plan) = Layout::new(&h.group().profile, &h.keys.terms, &source)?;
            if h.crew.preparers != request.preparers {
                h.crew = Crew::new(&h.keys, &h.share.group().kid, request.preparers)?;
            }
            let (coins, asked) = (Zeroizing::new(h.signer.coins()), (&request, &[][..]));
            #[cfg(feature = "lab")]
            let (run, out) =
                Run::start_firm_without(&h.keys, &h.crew, salt, asked, (plan, h.without.1), &coins)?;
            #[cfg(not(feature = "lab"))]
            let (run, out) = Run::start_firm(&h.keys, &h.crew, salt, asked, plan, &coins)?;
            Ok((Ahead::of(source, Stage::Batch(Box::new(run), layout)), out))
        })
    }

    /// Takes a reply in the batch or the run, and gives the next message, which is empty after a failed tally and at
    /// the end of a batch with no attempt. Kits and coins enter the stock at ready, and attempts outside the audited
    /// set at the pass of the run, with the mark Sent. A refusal ends the batch, but not in Passed or Dead.
    pub fn step(&mut self, h: &mut Holder, stock: &mut Stock, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let stage = core::mem::replace(&mut self.stage, Stage::Over);
            let out = match stage {
                Stage::Batch(run, layout) => self.in_batch(h, stock, (run, layout), reply),
                Stage::Run(run, opening) => self.in_run(h, stock, (run, opening), reply),
                other => {
                    self.stage = other;
                    return Err(Abort::Order);
                }
            };
            if out.is_err() {
                self.end(stock);
            }
            out
        })
    }

    /// Erases all, as at abandon, at a timeout and at the end of the audit.
    pub fn end(&mut self, stock: &mut Stock) {
        if let Some(b) = stock.batch(&self.digest) {
            stock.0[b].waits = false;
        }
        (self.stage, self.nonces) = (Stage::Over, Vec::new());
        self.kits.zeroize();
        stock.sweep();
    }

    fn in_batch(
        &mut self,
        h: &mut Holder,
        stock: &mut Stock,
        (mut run, layout): (Box<Run>, Layout),
        reply: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let phase = run.phase();
        if phase == Phase::Locked {
            return self.ready(h, stock, (&mut run, &layout), reply);
        }
        let taken = run.take(&h.keys, reply);
        let failed = tested(&taken) && matches!(run.phase(), Phase::Apart | Phase::Closed);
        let mut out = Vec::new();
        if !failed || (phase != Phase::Joining && phase != Phase::Working) {
            taken?;
            if phase == Phase::Joining && run.phase() == Phase::Working {
                self.draw(h);
            }
            self.cover(h, &mut run, &layout);
            out = run.send(&h.keys)?;
        }
        if run.phase() == Phase::Locked && !self.nonces.is_empty() {
            self.form(h.keys.terms.small().m, &run, &layout)?;
            out.extend_from_slice(&self.root(h));
        }
        self.stage = Stage::Batch(run, layout);
        Ok(out)
    }

    /// Takes the last reply of the batch.
    fn ready(
        &mut self,
        h: &mut Holder,
        stock: &mut Stock,
        (run, layout): (&mut Run, &Layout),
        reply: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let digest = run.finish(reply)?;
        if stock.batch(&digest[..8]).is_some() && h.holds(rule::NEW_BATCH) {
            return Err(Abort::Used);
        }
        self.digest = digest;
        self.hold(h, stock, run, layout);
        self.open(h, stock)
    }

    /// Forms nonce number a.
    fn form_one(&mut self, m: usize, (run, layout): (&Run, &Layout), a: usize) -> Result<(), Abort> {
        let mut rho = read(run, &layout.reads(&self.source, a), m);
        let out = describe(&mut self.nonces[a], (layout, &self.source, run), (a, m), &rho);
        rho.zeroize();
        out
    }

    /// Forms all nonces.
    fn form(&mut self, m: usize, run: &Run, layout: &Layout) -> Result<(), Abort> {
        let mut result = Ok(());
        for a in 0..self.nonces.len() {
            if result.is_ok() {
                result = self.form_one(m, (run, layout), a);
            }
        }
        result
    }

    /// Draws the sources in several forms, and the own keys for Commit.
    fn draw(&mut self, h: &Holder) {
        let (p, s) = (&h.group().profile, &self.source);
        let (attempts, kits) = (upto(s.order.attempts), upto(s.order.kits));
        let (mut drawn, kits) = draw::items(&h.keys, p, (&s.rid, s.slots), &attempts, &kits);
        let keys = sources::expand(&h.keys, &s.rid, &own_keys(p, s, h.me()), &[]);
        self.nonces = nonces(p, s, h.me(), &mut drawn, &keys.own_k);
        self.kits = kits;
    }

    /// Gives o less the low part of the coin and the scaled mask for slot s, in its round.
    fn cover_slot(&self, m: usize, run: &mut Run, l: &Kits, s: usize) {
        if run.phase() == Phase::Working && run.done() == run.plan().ready(l.covered) {
            let mut sum = unmasked(&self.kits, (self.source.slots, s), m, run.plan().count(l.covered));
            add_lifts(run, l, &mut sum);
            run.give_wide(l.covered, core::mem::take(&mut sum));
        }
    }

    /// The same for all slots.
    fn cover(&self, h: &Holder, run: &mut Run, layout: &Layout) {
        let m = h.keys.terms.small().m;
        for s in 0..layout.kits.len() {
            self.cover_slot(m, run, &layout.kits[s], s);
        }
    }

    /// Forms each Commit and its leaf, and gives the root.
    fn root(&mut self, h: &mut Holder) -> Digest {
        let (coins, mut leaves) =
            (Zeroizing::new(h.signer.coins()), Zeroizing::new(Vec::with_capacity(self.nonces.len())));
        let (group, me) = (h.group(), h.me());
        for a in 0..self.nonces.len() {
            let at = At::new(&group.profile, &self.source, a);
            commit_to(&mut self.nonces[a], (group, &at, me), &coins, &mut leaves);
        }
        ct::open(commit::root(&self.source.rid, me, &leaves))
    }

    /// Puts kits and coins into the stock.
    fn hold(&mut self, h: &Holder, stock: &mut Stock, run: &Run, layout: &Layout) {
        let (p, m, count) = (&h.group().profile, h.keys.terms.small().m, self.source.order.kits);
        let mut kits = Vec::with_capacity(count);
        for y in 0..count {
            kits.push(kit(p, m, (layout, &self.source, run), y));
        }
        self.stock(stock, kits);
    }

    fn stock(&mut self, stock: &mut Stock, mut made: Vec<Kit>) {
        let (order, modulus) = (self.source.order, Modulus::new(large::P));
        let (mut kits, mut attempts) = (Vec::with_capacity(order.kits), Vec::with_capacity(order.attempts));
        for y in 0..order.kits {
            kits.push(Some(masked(&modulus, &mut made[y], self.kits[y].mask)));
        }
        for _ in 0..order.attempts {
            attempts.push(None);
        }
        let (digest, source, coins) = (self.digest, self.source.clone(), vec![true; order.coins]);
        stock.0.push(Held { digest, source, attempts, kits, coins, waits: true });
        self.kits.zeroize();
    }

    /// Gives the wires of the run for u in a slot.
    fn give(&self, h: &Holder, run: &mut Run, row: Row, slot: usize) {
        let (m, count) = (h.keys.terms.small().m, run.plan().count(row.minus) / 256);
        let (mut x, mut minus) = (vec![0; m * BOTH * count], vec![0; m * 256 * count]);
        for k in 0..m * count {
            let place = &self.nonces[self.source.slots * (k % count) + slot];
            lay(place, k / count, &mut x[BOTH * k..BOTH * (k + 1)], &mut minus[256 * k..256 * (k + 1)]);
        }
        run.give_wide(row.x, x);
        run.give_wide(row.minus, minus);
        run.give_wide(row.key, h.share.points().1[slot].clone());
    }

    /// Starts the run for u.
    fn open(&mut self, h: &mut Holder, stock: &mut Stock) -> Result<Vec<u8>, Abort> {
        if self.nonces.is_empty() {
            self.end(stock);
            return Ok(Vec::new());
        }
        let ((opening, plan), s) = (Opening::new(&h.keys.terms, &self.source)?, &self.source);
        let (name, coins) = (batch::name(h.group(), s, &self.digest), Zeroizing::new(h.signer.coins()));
        #[cfg(feature = "lab")]
        let mut run = Run::open_firm_without(&h.keys, &name, &[s.rid], (plan, h.without.1), &coins)?;
        #[cfg(not(feature = "lab"))]
        let mut run = Run::open_firm(&h.keys, &name, &[s.rid], plan, &coins)?;
        for slot in 0..opening.rows.len() {
            self.give(h, &mut run, opening.rows[slot], slot);
        }
        let out = run.send(&h.keys)?;
        self.stage = Stage::Run(Box::new(run), opening);
        Ok(out)
    }

    fn in_run(
        &mut self,
        h: &Holder,
        stock: &mut Stock,
        (mut run, opening): (Box<Run>, Opening),
        reply: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let (phase, mut out, count) = (run.phase(), Vec::new(), self.nonces.len());
        let bound = run.done() > 0 || h.holds(rule::AUDIT_VIEW);
        let cut = reply.len().saturating_sub(if bound { 0 } else { audit::set_bytes(count) });
        let taken = run.take(&h.keys, &blanked(reply, cut));
        if !tested(&taken) || phase != Phase::Working || run.phase() != Phase::Closed {
            taken?;
            if run.done() == 1 && phase == Phase::Working {
                self.mark(h, run.appended(), &reply[cut..])?;
            }
            if run.has_passed(opening.check) {
                let shown = all_shown(&opening, &self.source, &run, count);
                self.last = run.views()[run.done()];
                return self.pass(h, stock, shown);
            }
            out = run.send(&h.keys)?;
        }
        self.stage = Stage::Run(run, opening);
        Ok(out)
    }

    /// Takes the audited set from the bytes that the chain holds.
    fn mark(&mut self, h: &Holder, bound: &[u8], loose: &[u8]) -> Result<(), Abort> {
        if h.holds(rule::AUDIT_VIEW) {
            self.audited = audit::take_set(self.nonces.len(), bound)?;
        } else {
            self.audited = audit::take_set(self.nonces.len(), loose)?;
        }
        Ok(())
    }

    /// Bytes that the pass may send.
    fn room(&self, h: &Holder) -> usize {
        let (p, mut len) = (&h.group().profile, 0);
        for a in 0..self.nonces.len() {
            len += Opened::bytes(p, &At::new(p, &self.source, a), h.me());
        }
        len
    }

    /// The pass for attempt a. False if its nonce is missing.
    fn pass_one(
        &mut self,
        (h, modulus): (&Holder, &Modulus),
        held: &mut Held,
        (a, shown): (usize, Vec<u32>),
        out: &mut Vec<u8>,
    ) -> bool {
        let p = &h.group().profile;
        let (at, audited) = (At::new(p, &self.source, a), audit::has(&self.audited, a));
        if !open_at(&self.nonces[a], (p, &at, h.me()), audited, out) {
            return false;
        }
        if !audited || !h.holds(rule::AUDITED) {
            held.attempts[a] = waiting(&self.nonces[a], modulus, shown);
        }
        if !audited {
            self.nonces[a] = None;
        }
        true
    }

    /// Commit outside the audited set, and (A1) in it.
    fn pass(&mut self, h: &Holder, stock: &mut Stock, mut shown: Vec<Vec<u32>>) -> Result<Vec<u8>, Abort> {
        let Some(b) = stock.batch(&self.digest) else { return Err(Abort::Used) };
        let (mut out, modulus, mut good) = (Vec::with_capacity(self.room(h)), Modulus::new(large::P), true);
        for a in 0..self.nonces.len() {
            if good {
                let these = (a, core::mem::take(&mut shown[a]));
                good = self.pass_one((h, &modulus), &mut stock.0[b], these, &mut out);
            }
        }
        if !good {
            out.zeroize();
            return Err(Abort::Order);
        }
        #[cfg(feature = "lab")]
        self.unmask(h, &mut out);
        (stock.0[b].waits, self.stage) = (false, Stage::Passed);
        ct::open_slice(&out);
        Ok(out)
    }

    /// The points of all keys of the audited attempts.
    fn points(&self, h: &Holder) -> sources::Expanded {
        let mut wants = Vec::new();
        for i in 0..self.audited.len() {
            wants.extend_from_slice(&At::new(&h.group().profile, &self.source, self.audited[i]).keys());
        }
        sources::expand(&h.keys, &self.source.rid, &wants, &[])
    }

    /// (A2), once.
    pub fn sums(&mut self, h: &Holder, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (mut late, mut out) = ([0; 32], Vec::new());
            if !matches!(self.stage, Stage::Passed) || self.late.is_some() || self.audited.is_empty() {
                return Err(Abort::Order);
            }
            if request.len() != 32 {
                return Err(Abort::Malformed);
            }
            late.copy_from_slice(request);
            self.late = Some(late);
            let sums = self.summed(h, &late)?;
            out.reserve(sums.len() * Sums::bytes(&h.group().profile));
            for i in 0..sums.len() {
                sums[i].put(&mut out);
            }
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// The sums on these bytes for an audited attempt, from the points of its keys.
    fn sums_of(&self, p: &Profile, attempt: usize, late: &[u8], keys: &[K]) -> Option<Sums> {
        let Some(n) = &self.nonces[attempt] else { return None };
        Some(Weights::new(p, &self.last, attempt, late).sums(&n.x, &n.drawn.mask, keys))
    }

    /// The same for all of them.
    fn summed(&self, h: &Holder, late: &[u8]) -> Result<Vec<Sums>, Abort> {
        let (p, keys, mut out) = (&h.group().profile, self.points(h), Vec::with_capacity(self.audited.len()));
        let (each, mut good) = (p.panels[1] * (p.panels[1] + 1) / 2, true);
        for i in 0..self.audited.len() {
            if good {
                match self.sums_of(p, self.audited[i], late, &keys.k[each * i..each * (i + 1)]) {
                    Some(sums) => out.push(sums),
                    None => good = false,
                }
            }
        }
        if good { Ok(out) } else { Err(Abort::Order) }
    }

    /// Appends the description of a nonce, if it is held.
    fn put_described(&self, attempt: usize, out: &mut Vec<u8>) {
        if let Some(Some(n)) = self.nonces.get(attempt) {
            out.extend_from_slice(&n.described);
        }
    }

    /// The descriptions of these nonces, in a row.
    pub fn described(&self, these: &[usize]) -> Vec<u8> {
        let mut out = Vec::new();
        for i in 0..these.len() {
            self.put_described(these[i], &mut out);
        }
        out
    }

    /// Whether it holds this nonce with this description.
    pub fn describes(&self, attempt: usize, text: &[u8]) -> bool {
        match self.nonces.get(attempt) {
            Some(Some(n)) => n.described[..] == *text,
            _ => false,
        }
    }

    /// A copy of the planes of a nonce. Order unless it is held.
    pub fn nonce(&self, attempt: usize) -> Result<Zeroizing<Vec<u64>>, Abort> {
        match self.nonces.get(attempt) {
            Some(Some(n)) => Ok(Zeroizing::new(n.x.to_vec())),
            _ => Err(Abort::Order),
        }
    }

    /// The points of all single keys of the audited attempts, once and after (A2).
    pub fn keys(&mut self, h: &Holder, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let now = matches!(self.stage, Stage::Passed) && self.late.is_some() && !self.single;
            if !now || !request.is_empty() {
                return Err(Abort::Order);
            }
            let keys = self.points(h);
            let mut out = Vec::with_capacity(32 * keys.k.len());
            for i in 0..keys.k.len() {
                keys.k[i].encode(&mut out);
            }
            self.single = true;
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Takes the commitments into a batch, up to the first refusal.
    fn take_all(&self, held: &mut Held, body: &[u8]) -> bool {
        let (mut at, mut good) = (0, true);
        for a in 0..self.source.order.attempts {
            if !audit::has(&self.audited, a) {
                let name = Name { batch: self.digest, index: a };
                good = good && take_one(&mut held.attempts[a], &name, &body[at..at + COMMITMENT]);
                at += COMMITMENT;
            }
        }
        good
    }

    /// Takes the commitments of the attempts outside the audited set, in order, and ends the audit.
    pub fn take(&mut self, stock: &mut Stock, body: &[u8]) -> Result<(), Abort> {
        if !matches!(self.stage, Stage::Passed) {
            return Err(Abort::Order);
        }
        if body.len() != COMMITMENT * (self.source.order.attempts - self.audited.len()) {
            return Err(Abort::Malformed);
        }
        if let Some(b) = stock.batch(&self.digest)
            && !self.take_all(&mut stock.0[b], body)
        {
            return Err(Abort::Malformed);
        }
        self.end(stock);
        Ok(())
    }

    /// The case on the sums of (A2).
    fn on_sums(&self, h: &Holder) -> Result<Made, Abort> {
        let Some(late) = self.late else { return Err(Abort::Order) };
        let sums = self.summed(h, &late)?;
        sent(&sums);
        let (beside, of) = (self.described(&self.audited), (h.group(), &h.keys.terms, h.me()));
        let (case, shadow) =
            case::sums(of, (&self.source, &self.last, &late), (&self.audited, &beside), &sums)?;
        Ok((case, shadow, beside))
    }

    /// The case on the points of single keys.
    fn on_keys(&self, h: &Holder) -> Result<Made, Abort> {
        let keys = self.points(h);
        ct::open_slice(&keys.k);
        let (case, shadow) =
            case::keys((h.group(), &h.keys.terms, h.me()), &self.source, &self.audited, &keys.k)?;
        Ok((case, shadow, Vec::new()))
    }

    /// One of these, after the pass.
    fn on_audit(&self, h: &Holder, request: &[u8]) -> Result<Made, Abort> {
        if request.len() == 1 && request[0] == case::AUDIT {
            self.on_sums(h)
        } else if request.len() == 1 && request[0] == case::KEYS && self.single {
            self.on_keys(h)
        } else {
            Err(Abort::Order)
        }
    }

    /// The case on the run for u.
    fn on_run(&self, h: &Holder, run: &Run, request: &[u8]) -> Result<Made, Abort> {
        if request.len() != 1 || request[0] != case::CHECK {
            return Err(Abort::Order);
        }
        let beside = self.described(&upto(self.nonces.len()));
        let (case, mut rows) = case::check(&h.keys.terms, (&self.source, &self.digest), &beside, run)?;
        Ok((case, rows.sheet(h.me(), None, run)?, beside))
    }

    /// The case on a claim in a dead batch.
    fn on_dead(&self, h: &Holder, (run, own): (&Run, &Own), request: &[u8]) -> Result<Made, Abort> {
        if request.is_empty() || request[0] != case::BASIC {
            return Err(Abort::Order);
        }
        let (mut r, plan) = (Reader(1), run.plan());
        let row = case::row(&self.source, plan, request, &mut r)?;
        r.end(request)?;
        let (claim, last) = (run.basic(&h.keys, own, row)?, case::last(plan, run.views()));
        let (case, shadow) = case::basic((&h.keys.terms, h.me()), (&self.source, plan, &last), row, &claim)?;
        Ok((case, shadow, Vec::new()))
    }

    /// The case that a request calls for.
    fn case(&self, h: &Holder, request: &[u8]) -> Result<Made, Abort> {
        match &self.stage {
            Stage::Passed => self.on_audit(h, request),
            Stage::Run(run, _) => self.on_run(h, run, request),
            Stage::Dead(run, own) => self.on_dead(h, (run, own), request),
            _ => Err(Abort::Order),
        }
    }

    /// An account on what it has sent in the batch, the run or the audit. It gives one for a batch.
    pub fn account(&mut self, h: &mut Holder, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            if self.proved {
                return Err(Abort::Used);
            }
            if !request.is_empty() && request[0] == case::BASIC {
                self.kill()?;
            }
            let (case, shadow, beside) = self.case(h, request)?;
            self.proved = true;
            case::prove(h, (&case, &beside), shadow, Some(self))
        })
    }

    /// A question in a dead batch.
    pub fn question(&mut self, h: &mut Holder, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.kill()?;
            if !whole(h, request) {
                return Err(Abort::Test);
            }
            let Stage::Dead(run, own) = &mut self.stage else { return Err(Abort::Order) };
            run.claim(&h.keys, (&mut h.signer, &h.share.group().kid), own, request)
        })
    }

    /// Opens a batch whose tally has failed, and erases its nonces.
    fn kill(&mut self) -> Result<(), Abort> {
        match core::mem::replace(&mut self.stage, Stage::Over) {
            Stage::Batch(run, layout) => self.bury(run, layout),
            other => {
                self.stage = other;
                Ok(())
            }
        }
    }

    fn bury(&mut self, mut run: Box<Run>, layout: Layout) -> Result<(), Abort> {
        match opened(&mut run, &layout, self.source.slots) {
            Ok(aid) => {
                let kits = Zeroizing::new(core::mem::take(&mut *self.kits));
                (self.stage, self.nonces) = (Stage::Dead(run, Own { aid, kits }), Vec::new());
                Ok(())
            }
            Err(why) => {
                self.stage = Stage::Batch(run, layout);
                Err(why)
            }
        }
    }
}

#[cfg(feature = "lab")]
impl Ahead {
    /// Takes what a trusted party deals in place of batch and run, and gives the root, Commit and (A1).
    pub fn dealt(h: &mut Holder, stock: &mut Stock, from: crate::ideal::Dealt) -> (Ahead, Vec<u8>) {
        Ahead::dealt_with(h, stock, from, &mut |_| {})
    }

    /// Appends the points of r of the audited attempts, without the rule MASK_OF_U.
    fn unmask(&self, h: &Holder, out: &mut Vec<u8>) {
        let open = self.nonces.iter().flatten().filter(|_| !h.holds(rule::MASK_OF_U));
        open.for_each(|n| wire::put_wide(out, &n.drawn.r, 17));
    }

    /// The same, where a cheater changes its nonces before the root.
    pub fn dealt_with(
        h: &mut Holder,
        stock: &mut Stock,
        from: crate::ideal::Dealt,
        bend: &mut dyn FnMut(&mut Nonce),
    ) -> (Ahead, Vec<u8>) {
        let mut out = Ahead::of(from.told.source.clone(), Stage::Over);
        (out.digest, out.last, out.audited) = (from.told.digest, from.told.last, from.told.audited.clone());
        out.draw(h);
        out.nonces.iter_mut().flatten().zip(from.x).for_each(|(n, x)| n.x = Zeroizing::new(x));
        out.nonces.iter_mut().flatten().for_each(|n| bend(n));
        let root = out.root(h);
        let kit = |(bits, told): (Vec<u8>, &crate::items::Told)| Kit { mask: 0, bits, told: *told };
        out.stock(stock, from.bits.into_iter().zip(&from.told.kits).map(kit).collect());
        let sent = out.pass(h, stock, from.told.shown).unwrap();
        (out, [&root[..], &sent].concat())
    }
}
