//! A batch of attempts: its program, and the values that a preparer computes between its rounds.
use crate::Abort;
use crate::key::Share;
use crate::noise::Noise;
use crate::order::Name;
use crate::pool::Held;
use crate::pool::Item;
use crate::profile::CORE;
use crate::profile::Kind;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::rule;
use crate::view::Limits;
use mldsa::Matrix;
use mldsa::Q;
use mldsa::ring;
use nunatak_cores::batch;
use nunatak_cores::batch::Secret;
use nunatak_cores::circuit::Builder;
use nunatak_cores::circuit::Gates;
use nunatak_cores::key::SLOTS;
use nunatak_cores::key::slot;
use nunatak_cores::layout;
use nunatak_cores::layout::Fresh;
use nunatak_cores::layout::Origin;
use nunatak_cores::layout::Slot;
use nunatak_cores::layout::Tags;
use nunatak_cores::profile::Profile as Cores;
use nunatak_cores::profile::Roles;
use nunatak_cores::values;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::k;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Cut;
use seed_engine::program::Family;
use seed_engine::program::Parties;
use seed_engine::program::Place;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::small::Small;
use zeroize::Zeroize;

const STACK: usize = 1 << 17;
/// 1 / 16 modulo q.
const SIXTEENTH: u32 = 7856641;

/// A preparer's part of the blocks of one stage.
pub struct Block {
    /// The signers of its batch.
    pub signers: Set,
    /// Its stage.
    pub stage: usize,
    /// The points of xi'.
    pub points: Vec<u32>,
    /// By place, the planes of the top four digits, of the middle digits and of the products of their pairs.
    pub bits: Vec<Vec<u64>>,
}

impl Drop for Block {
    fn drop(&mut self) {
        self.points.zeroize();
        self.bits.zeroize();
    }
}

/// A signer's part of an attempt.
pub struct Attempt {
    /// Whether a signer has listed it as void.
    pub void: bool,
    /// The reply J'.
    pub difference: Vec<u32>,
    /// By place, the planes of the four digits of W.
    pub w: Vec<Vec<u64>>,
    /// y_j modulo q.
    pub y: Vec<u32>,
    /// In the first kind the points of the masks of tags, signer by signer.
    pub zeta: Vec<(F, K)>,
    /// Its private replies.
    pub shown: (F, K),
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.w.zeroize();
        self.y.zeroize();
        self.zeta.zeroize();
        self.shown.zeroize();
    }
}

/// What a preparer holds when a batch passes.
pub struct Made {
    /// The last digest.
    pub digest: Digest,
    /// The new blocks, with their indexes.
    pub blocks: Vec<(usize, Block)>,
    /// The attempts, at a signer.
    pub attempts: Vec<Attempt>,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    signers: Set,
    from: Vec<Vec<Origin>>,
    /// The count of new blocks.
    new: usize,
    /// The wires of each slot.
    pub slots: Vec<Slot>,
    /// The place of the difference, its reply and the bits for void attempts.
    pub difference: (Place, Public, Public),
    tags: Vec<Tags>,
}

/// For each attempt and part its origin, and the counts of new and of carried blocks.
fn origins(names: &[Vec<Option<Name>>], stages: usize) -> (Vec<Vec<Origin>>, usize, usize) {
    let (mut from, mut new, mut old) = (Vec::new(), 0, 0);
    for k in 0..names.len() {
        let mut items = vec![Origin::Carried(k, k)];
        for part in 1..1 + stages {
            if names[k][part].is_some() {
                items.push(Origin::Carried(old, old));
                old += 1;
            } else {
                items.push(Origin::New(new));
                new += 1;
            }
        }
        from.push(items);
    }
    (from, new, old)
}

/// The new blocks of a slot, if there are any.
fn fresh(b: &mut Builder, c: &Cores, roles: &Roles, new: usize, s: usize) -> Option<Fresh> {
    if new > 0 { Some(layout::fresh(b, c, roles, new, false, s)) } else { None }
}

/// Step 1 in one slot.
fn inputs(b: &mut Builder, c: &Cores, roles: &Roles, count: usize, new: usize, old: usize, s: usize) -> Slot {
    let (mut l, all) = (Slot::new(c, s), members(roles.signers));
    b.program.turn_to(s);
    l.blocks = fresh(b, c, roles, new, s);
    for _ in 0..if old > 0 { 4 + c.middle + c.middle / 2 } else { 0 } {
        l.carried[1].push(b.program.given(Ring::Bit, old * l.counts[1], 0, 0));
    }
    for i in 0..4 * (c.f + 1) {
        let lanes = count * c.stages * l.counts[1];
        l.dithers.push(b.program.source(Family::Known(all[i / 4], 0), Ring::Bit, lanes));
    }
    l
}

/// Step 4 in one slot. It gives the round after W stands.
fn above(b: &mut Builder, c: &Cores, from: &[Vec<Origin>], l: &mut Slot, round: usize) -> usize {
    let mut last = 0;
    layout::top(b, c, from, l, round);
    for e in 0..4 {
        b.program.output(l.w[e]);
        last = last.max(b.ready(l.w[e]) + 1);
    }
    last
}

/// Step 5.
fn tagged(b: &mut Builder, p: &Profile, signers: Set, count: usize, last: usize) -> Vec<Tags> {
    let (all, mut tags) = (members(signers), Vec::new());
    for v in 0..if p.kind == Kind::First { p.t } else { 0 } {
        let residues = b.program.loose(Ring::F, count, all[v], b.wide, last);
        tags.push(Tags { residues, bits: b.program.loose(Ring::K, count, all[v], b.wide, last) });
    }
    tags
}

impl Layout {
    /// The layout and the plan. Order if the sets are not admitted or the profile does not fit the terms.
    pub fn new(
        p: &Profile,
        terms: &Terms,
        (signers, preparers, turn): (Set, Set, usize),
        names: &[Vec<Option<Name>>],
    ) -> Result<(Layout, Plan), Abort> {
        let (c, count) = (&p.cores, names.len());
        let Some(roles) = p.roles(signers, preparers, turn) else { return Err(Abort::Order) };
        if !p.valid() || !p.fits(terms) || count == 0 {
            return Err(Abort::Order);
        }
        let ((from, new, old), narrow) = (origins(names, c.stages), roles.panel(c.f + 1, c.f));
        let parties = Parties { preparers, outsiders: 0, wide: preparers, narrow, folds: c.slots == 1 };
        #[cfg(feature = "sealed")]
        let parties = p.panels(parties, signers);
        let (mut b, mut slots) =
            (Builder { program: Program::new(terms, parties), wide: preparers }, Vec::new());
        #[cfg(feature = "sealed")]
        p.guard(&mut b.program, signers);
        for s in 0..c.slots {
            slots.push(inputs(&mut b, c, &roles, count, new, old, s));
        }
        let offset = (1 << (c.cell_bits - 5)) + p.t as u32 / 2;
        let cut = Cut { group: CORE, bits: c.cell_bits, kept: c.middle + 4, offset };
        // The cells leave after the dealers' inputs.
        let round = 1 + (new > 0) as usize;
        let (difference, mut last) = (b.program.cut(signers, count * CORE, cut, round), round + 1);
        for s in 0..c.slots {
            b.program.turn_to(s);
            last = last.max(above(&mut b, c, &from, &mut slots[s], round));
        }
        b.program.turn_to(0);
        let tags = tagged(&mut b, p, signers, count, last);
        Ok((Layout { signers, from, new, slots, difference, tags }, b.program.finish()?))
    }
}

/// A preparer's state. It holds copies of what it reads from carried items. Vectors run over all attempts.
pub struct Batch {
    run: Run,
    layout: Layout,
    rank: Option<usize>,
    core: Secret<u32>,
    carried: Vec<Secret<Vec<u64>>>,
    y: Secret<u32>,
    low: Secret<u32>,
}

/// The number of a party among the signers.
fn rank_of(signers: Set, me: usize) -> Option<usize> {
    if (signers >> me) & 1 == 1 { Some((signers & ((1 << me) - 1)).count_ones() as usize) } else { None }
}

/// Those of the places that hold blocks, or those that hold nonces.
fn of_kind(items: &[Held], places: &[usize], blocks: bool) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..places.len() {
        if matches!(items[places[i]].item, Item::Block(_)) == blocks {
            out.push(places[i]);
        }
    }
    out
}

/// Zeros for the planes of these wires.
fn room(plan: &Plan, wires: &[Wire], m: usize) -> Secret<Vec<u64>> {
    let mut out = Secret::new(Vec::new());
    for i in 0..wires.len() {
        out.push(vec![0; m * plan.count(wires[i]).div_ceil(64)]);
    }
    out
}

/// Copies the lanes of a slot from each vector of carried block number x.
fn gathered(parts: &mut [Vec<u64>], l: &Slot, all: &[Vec<u64>], x: usize, m: usize) {
    for b in 0..all.len() {
        values::gather_bits(&mut parts[b], x * l.counts[1], &all[b], 0, m, &l.runs[1]);
    }
}

/// Copies the bits of carried block number x, and its points to their places.
fn copied(slots: &[Slot], item: &Item, x: usize, m: usize, bits: &mut [Secret<Vec<u64>>], to: &mut [u32]) {
    if let Item::Block(block) = item {
        for s in 0..slots.len() {
            gathered(&mut bits[s], &slots[s], &block.bits, x, m);
        }
        to.copy_from_slice(&block.points);
    }
}

/// The points and the bits of all carried blocks, which lie at these places.
fn taken(
    c: &Cores,
    layout: &Layout,
    plan: &Plan,
    items: &[Held],
    blocks: &[usize],
    m: usize,
) -> (Secret<u32>, Vec<Secret<Vec<u64>>>) {
    let (count, n, mut bits) = (layout.from.len(), c.block(), Vec::new());
    let mut core = Secret::new(vec![0; count * CORE]);
    for s in 0..layout.slots.len() {
        bits.push(room(plan, &layout.slots[s].carried[1], m));
    }
    for i in 0..count * c.stages {
        if let Origin::Carried(x, _) = layout.from[i / c.stages][1 + i % c.stages] {
            copied(&layout.slots, &items[blocks[x]].item, x, m, &mut bits, &mut core[i * n..(i + 1) * n]);
        }
    }
    (core, bits)
}

/// The seed of the noise for attempt k.
fn seed(share: &Share, limits: &Limits, fresh: &[u8; 48], rid: &Digest, k: usize) -> Digest {
    let me = [share.me as u8];
    #[cfg(feature = "sealed")]
    if share.group.profile.sealed && limits.holds(rule::NOISE) {
        return share.seed(rid, k);
    }
    if limits.holds(rule::NOISE) {
        hash::digest("serac/noise", &[fresh, &share.own[..], &me, rid, &[k as u8]])
    } else {
        hash::digest("serac/noise", &[&share.own[..], &me])
    }
}

/// Appends y_j and y'_j for an attempt on this nonce.
fn noised(noise: &Noise, seed: &Digest, item: &Item, y: &mut Vec<u32>, low: &mut Vec<u32>) {
    if let Item::Nonce(nonce, _) = item {
        noise.draw(seed, &nonce.share, y, low);
    }
}

/// Step 2, for count attempts on the nonces at these places.
fn noises(
    share: &Share,
    noise: &Noise,
    limits: &Limits,
    fresh: &[u8; 48],
    rid: &Digest,
    items: &[Held],
    nonces: &[usize],
    count: usize,
) -> (Secret<u32>, Secret<u32>) {
    let (mut y, mut low) =
        (Secret::new(Vec::with_capacity(count * NONCE)), Secret::new(Vec::with_capacity(count * CORE)));
    for k in 0..count {
        let mut seed = seed(share, limits, fresh, rid, k);
        noised(noise, &seed, &items[nonces[k]].item, &mut y, &mut low);
        seed.zeroize();
    }
    (y, low)
}

/// Enters the bits that this party deals in a slot, and writes the points of the new blocks at the places of the slot.
fn dealt(run: &mut Run, c: &Cores, l: &Slot, sums: &mut [u32]) {
    if let Some(new) = &l.blocks {
        batch::deal(run, new);
        values::scatter(sums, c.block(), &l.runs[1], &batch::summed(run, c, new, &l.runs[1]));
    }
}

/// Gives the bits of the carried blocks in a slot.
fn carry(run: &mut Run, wires: &[Wire], bits: &mut [Vec<u64>]) {
    for i in 0..wires.len() {
        run.give_bits(wires[i], core::mem::take(&mut bits[i]));
    }
}

/// The 256 elements of F that the transform of xi' fills, beside zeros.
fn elements(points: &[u32]) -> Secret<F> {
    let (mut second, mut out) = ([[0; 256]; 6], Secret::new(Vec::with_capacity(SLOTS)));
    second.as_flattened_mut().copy_from_slice(points);
    ring::vector_ntt(&mut second, 6);
    for s in 0..SLOTS {
        out.push(slot(&[[0; 256]; 5], &second, s));
    }
    second.zeroize();
    out
}

/// The points of the tags over F, signer by signer.
fn residue_tags(keys: &[F], signers: &[usize], core: &[u32]) -> Vec<Vec<F>> {
    let (count, mut forms) = (core.len() / CORE, Vec::new());
    for _ in 0..signers.len() {
        forms.push(Vec::with_capacity(count));
    }
    for k in 0..count {
        let all = elements(&core[CORE * k..CORE * (k + 1)]);
        for v in 0..signers.len() {
            forms[v].push(F::dot(&keys[SLOTS * signers[v]..][..SLOTS], &all));
        }
    }
    forms
}

/// Writes the dither u'_j of signer number j at the places of a slot.
fn dither(run: &Run, c: &Cores, l: &Slot, j: usize, out: &mut [u32]) {
    let mut part = Secret::new(vec![0; run.plan().count(l.dithers[0])]);
    for e in 0..4 {
        values::add_plane(&mut part, run.known_bits(l.dithers[4 * j + e]), 1 << e);
    }
    values::scatter(out, c.block(), &l.runs[1], &part);
}

/// Half a cell at the first signer, where the rounding of J' leans.
fn centre(p: &Profile, j: usize) -> u32 {
    let (c, half) = (&p.cores, (Q as i32 - 1) >> (p.cores.cell_bits + 1));
    let lean = (p.t % 2) as i32 - (c.middle + 4 < c.cell_bits) as i32;
    ring::from_signed(half * lean * (j == 0) as i32)
}

/// The term of one attempt, from the dither in out.
fn term(a: &Matrix, y: &[u32], low: &[u32], core: &[u32], weight: u32, centre: u32, out: &mut [u32]) {
    let (mut v, mut w) = ([[0; 256]; 5], [[0; 256]; 6]);
    v.as_flattened_mut().copy_from_slice(y);
    a.times(&v, &mut w);
    for l in 0..CORE {
        let part = ring::mul(ring::sub(out[l], ring::mul(weight, core[l])), SIXTEENTH);
        out[l] = ring::add(ring::add(part, low[l]), ring::add(w[l / 256][l % 256], centre));
    }
    v.zeroize();
    w.zeroize();
}

/// Gives the low bits of J' in a slot.
fn digits(run: &mut Run, c: &Cores, l: &Slot, reply: &[u32]) {
    let mut planes = values::planes(&values::gather(reply, c.block(), &l.runs[1]), c.middle);
    for i in 0..c.middle {
        run.give_public(l.j[i], core::mem::take(&mut planes[i]));
    }
}

/// The points of the 24 elements of K that W fills in each attempt, on one slot.
fn packed(run: &Run, e: Small, w: &[Wire], count: usize) -> Secret<K> {
    let (z, mut out) = (K::powers(e), Secret::new(Vec::with_capacity(24 * count)));
    for i in 0..24 * count {
        out.push(k::pack(&z, e.m, run.bits(w[i % 24 / 6]), 24 * count, 24 * (i / 24) + 4 * (i % 6)));
    }
    out
}

/// The points of the tags over K under one key.
fn bit_tags(key: &[K], packed: &[K]) -> Vec<K> {
    let mut out = Vec::with_capacity(packed.len() / 24);
    for k in 0..packed.len() / 24 {
        out.push(K::dot(key, &packed[24 * k..][..24]));
    }
    out
}

/// Writes what new block number x keeps at the places of a slot.
fn kept(run: &Run, l: &Slot, x: usize, m: usize, bits: &mut [Vec<u64>]) {
    if let Some(new) = &l.blocks {
        for b in 0..new.kept.len() {
            values::scatter_bits(&mut bits[b], 0, run.bits(new.kept[b]), x * new.places, m, &l.runs[1]);
        }
    }
}

/// The planes of digit e of W in attempt k.
fn digit(run: &Run, c: &Cores, slots: &[Slot], k: usize, e: usize) -> Vec<u64> {
    let (m, n) = (c.small().m, c.block());
    let mut planes = vec![0; m * CORE / 64];
    for i in 0..c.slots * c.stages {
        let (l, stage) = (&slots[i / c.stages], i % c.stages);
        let from = (k * c.stages + stage) * l.counts[1];
        values::scatter_bits(&mut planes, stage * n, run.bits(l.w[e]), from, m, &l.runs[1]);
    }
    planes
}

/// The points of the masks of all tags in attempt k.
fn masks(run: &Run, tags: &[Tags], k: usize) -> Vec<(F, K)> {
    let mut out = Vec::with_capacity(tags.len());
    for v in 0..tags.len() {
        out.push((run.f(tags[v].residues.1)[k], run.k(tags[v].bits.1)[k]));
    }
    out
}

/// The private replies to signer number j in attempt k, or zeros.
fn shown(run: &Run, tags: &[Tags], k: usize, j: usize) -> (F, K) {
    if tags.is_empty() {
        (F::ZERO, K::ZERO)
    } else {
        (run.private_f(tags[j].residues.0)[k], run.private_k(tags[j].bits.0)[k])
    }
}

impl Batch {
    /// Builds the program, names the batch, draws the noise and gives the message of Join. places lists the named items
    /// that this party holds, in the order of the request, after its tests.
    pub fn start(
        share: &Share,
        keys: &Keys,
        noise: &Noise,
        limits: &Limits,
        salt: Salt,
        request: &Request,
        signers: Set,
        turn: usize,
        names: &[Vec<Option<Name>>],
        items: &[Held],
        places: &[usize],
        fresh: &[u8; 48],
    ) -> Result<(Batch, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (p, m, rank) = (&share.group.profile, keys.terms.small().m, rank_of(signers, share.me));
            let (layout, plan) = Layout::new(p, &keys.terms, (signers, request.preparers, turn), names)?;
            let (core, carried) = taken(&p.cores, &layout, &plan, items, &of_kind(items, places, true), m);
            let (run, out) = Run::start(keys, salt, request, &[], plan)?;
            let (each, nonces) = (rank.is_some() as usize * names.len(), of_kind(items, places, false));
            let (y, low) = noises(share, noise, limits, fresh, &run.rid(), items, &nonces, each);
            Ok((Batch { run, layout, rank, core, carried, y, low }, out))
        })
    }

    /// Takes a reply, and gives the next message.
    pub fn step(&mut self, share: &Share, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.run.take(keys, reply)?;
            self.work(share)?;
            self.run.send(keys)
        })
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    fn work(&mut self, share: &Share) -> Result<(), Abort> {
        let done = self.run.done();
        if done == 0 {
            self.joined(share);
        }
        if done == self.run.plan().round(self.layout.difference.0) {
            self.rounded(&share.group.profile.cores);
        }
        if !self.layout.tags.is_empty() && done + 1 == self.run.plan().round(self.layout.tags[0].bits.0) {
            self.run.settle()?;
            self.tag_bits(share);
        }
        Ok(())
    }

    /// After Join: the new blocks, the carried bits, the term of the difference and the tags over F.
    fn joined(&mut self, share: &Share) {
        let c = &share.group.profile.cores;
        let mut sums = Secret::new(vec![0; self.layout.new * c.block()]);
        for s in 0..c.slots {
            dealt(&mut self.run, c, &self.layout.slots[s], &mut sums);
            carry(&mut self.run, &self.layout.slots[s].carried[1], &mut self.carried[s]);
        }
        batch::place(&self.layout.from, 1, c.block(), &sums, &mut self.core);
        if let Some(j) = self.rank {
            let terms = self.terms(share, j);
            self.run.hand_residues(self.layout.difference.0, terms);
        }
        if !self.layout.tags.is_empty() {
            self.tag_residues(share);
        }
    }

    /// A y_j + y'_j + u'_j / 16 - L_j xi' / 16, and the centre. It erases y'_j.
    fn terms(&mut self, share: &Share, j: usize) -> Vec<u32> {
        let (p, mut out) = (&share.group.profile, vec![0; self.core.len()]);
        let (weight, centre) = (fq::lagrange(self.layout.signers, share.me), centre(p, j));
        for s in 0..if j <= p.cores.f { p.cores.slots } else { 0 } {
            dither(&self.run, &p.cores, &self.layout.slots[s], j, &mut out);
        }
        for k in 0..out.len() / CORE {
            let (from, to, y) = (CORE * k, CORE * (k + 1), &self.y[NONCE * k..NONCE * (k + 1)]);
            let (low, core) = (&self.low[from..to], &self.core[from..to]);
            term(&share.group.a, y, low, core, weight, centre, &mut out[from..to]);
        }
        self.low.zeroize();
        out
    }

    /// The tags over F.
    fn tag_residues(&mut self, share: &Share) {
        let mut forms = residue_tags(&share.tags.0, &members(self.layout.signers), &self.core);
        for v in 0..forms.len() {
            self.run.hand_f(self.layout.tags[v].residues.0, core::mem::take(&mut forms[v]));
        }
    }

    /// After the reply J'.
    fn rounded(&mut self, c: &Cores) {
        let reply = self.run.public_residues(self.layout.difference.1).to_vec();
        for s in 0..c.slots {
            digits(&mut self.run, c, &self.layout.slots[s], &reply);
        }
    }

    /// The tags over K, on one slot.
    fn tag_bits(&mut self, share: &Share) {
        let (e, signers) = (share.group.profile.cores.small(), members(self.layout.signers));
        let all = packed(&self.run, e, &self.layout.slots[0].w, self.layout.from.len());
        for v in 0..signers.len() {
            let forms = bit_tags(&share.tags.1[24 * signers[v]..][..24], &all);
            self.run.hand_k(self.layout.tags[v].bits.0, forms);
        }
    }

    /// Takes the reply to Verdict.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<Made, Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            let p = &share.group.profile;
            Ok(Made { digest, blocks: self.blocks(&p.cores), attempts: self.attempts(p) })
        })
    }

    fn blocks(&self, c: &Cores) -> Vec<(usize, Block)> {
        let mut out = Vec::new();
        for i in 0..self.layout.from.len() * c.stages {
            if let Origin::New(x) = self.layout.from[i / c.stages][1 + i % c.stages] {
                out.push((i, self.block(c, i, x)));
            }
        }
        out
    }

    fn block(&self, c: &Cores, i: usize, x: usize) -> Block {
        let (m, n) = (c.small().m, c.block());
        let mut bits = vec![vec![0; m * n / 64]; 4 + c.middle + c.middle / 2];
        for s in 0..c.slots {
            kept(&self.run, &self.layout.slots[s], x, m, &mut bits);
        }
        let points = self.core[i * n..(i + 1) * n].to_vec();
        Block { signers: self.layout.signers, stage: i % c.stages, points, bits }
    }

    fn attempts(&self, p: &Profile) -> Vec<Attempt> {
        let mut out = Vec::with_capacity(self.layout.from.len());
        if let Some(j) = self.rank {
            for k in 0..self.layout.from.len() {
                out.push(self.attempt(p, k, j));
            }
        }
        out
    }

    fn attempt(&self, p: &Profile, k: usize, j: usize) -> Attempt {
        let (l, run, mut w) = (&self.layout, &self.run, Vec::new());
        for e in 0..4 {
            w.push(digit(run, &p.cores, &l.slots, k, e));
        }
        Attempt {
            void: batch::void(run.public_bits(l.difference.2), p.t, l.from.len(), k),
            difference: run.public_residues(l.difference.1)[CORE * k..CORE * (k + 1)].to_vec(),
            w,
            y: self.y[NONCE * k..NONCE * (k + 1)].to_vec(),
            zeta: masks(run, &l.tags, k),
            shown: shown(run, &l.tags, k, j),
        }
    }
}

/// For each attempt, whether it is void and the reply J', after the replies to Verdict.
pub fn seen(p: &Profile, layout: &Layout, relay: &Relay) -> Vec<(bool, Vec<u32>)> {
    let (count, all, mut out) = (layout.from.len(), relay.public_residues(layout.difference.1), Vec::new());
    for k in 0..count {
        let void = batch::void(relay.public_bits(layout.difference.2), p.t, count, k);
        out.push((void, all[CORE * k..CORE * (k + 1)].to_vec()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use seed_engine::keys::Long;

    #[test]
    fn the_cells_follow_the_inputs_of_new_blocks() {
        for (t, n, f) in [(2, 3, 1), (3, 4, 1), (5, 9, 4), (9, 13, 4)] {
            let p = Profile::row(t, n, f, 2).unwrap();
            let terms = Terms { n, f, holders: [0; 64], long: Long::Aes, slots: p.cores.slots };
            let old = |index| Some(Name { batch: [1; 64], index });
            for (names, round) in
                [([old(0), None, None], 2), ([old(0), old(1), None], 2), ([old(0), old(1), old(2)], 1)]
            {
                let (l, plan) =
                    Layout::new(&p, &terms, ((1 << t) - 1, (1 << n) - 1, 0), &[names.to_vec()]).unwrap();
                assert_eq!(plan.round(l.difference.0), round);
            }
        }
    }
}
