//! A batch: the values that a preparer computes between the rounds of the program that an order fixes.
use crate::Abort;
use crate::items::Attempt;
use crate::items::Holds;
use crate::items::Item;
use crate::items::Made;
use crate::items::Order;
use crate::items::Seen;
use crate::items::held;
use crate::key::Group;
use crate::key::SLOTS;
use crate::key::Share;
use crate::key::slot;
use crate::layout::Fresh;
use crate::layout::Layout;
use crate::layout::Masks;
use crate::layout::Origin;
use crate::layout::Piece;
use crate::layout::Slot;
use crate::pool::Held;
use crate::profile::CORE;
use crate::profile::Form;
use crate::profile::G;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::profile::Roles;
use crate::profile::Runs;
use crate::values;
use mldsa::Matrix;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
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
use seed_engine::program::Place;
use seed_engine::program::Plan;
use seed_engine::program::SUMS;
use seed_engine::program::Wire;
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::roots;
use seed_engine::run::Run;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// 1 / 8 and 1 / 16 modulo q.
const EIGHTH: u32 = 7332865;
const SIXTEENTH: u32 = 7856641;
const _: () = assert!(8 * EIGHTH % Q == 1 && 16 * SIXTEENTH % Q == 1);

/// A secret vector.
pub type Secret<T> = Zeroizing<Vec<T>>;

/// A preparer's state in a batch. It holds copies of what it reads from carried items. Vectors run over all attempts.
pub struct Batch {
    run: Run,
    layout: Layout,
    /// Its number among the signers.
    rank: Option<usize>,
    /// The points of xi and xi'.
    nonce: Secret<u32>,
    core: Secret<u32>,
    /// The bits of the carried nonces and blocks, slot by slot, until Join has passed.
    carried: Vec<[Secret<Vec<u64>>; 2]>,
    g: Vec<u8>,
    /// u_j, m_j modulo q, and m'_j modulo q until the term is formed.
    own: Secret<u8>,
    mask: Secret<u32>,
    low: Secret<u32>,
    /// The points of m_0, and of P until the side of the ties is given.
    joint: Secret<u32>,
    shared: Secret<u32>,
    /// D or J.
    difference: Vec<u32>,
}

fn polys<const N: usize>(v: &[u32]) -> [Poly; N] {
    let mut out = [[0; 256]; N];
    for i in 0..N {
        out[i].copy_from_slice(&v[256 * i..256 * (i + 1)]);
    }
    out
}

/// Adds A v to a vector of 1,536 places.
fn add_times(a: &Matrix, v: &[Poly; 5], to: &mut [u32]) {
    let mut out = [[0; 256]; 6];
    a.times(v, &mut out);
    for l in 0..CORE {
        to[l] = ring::add(to[l], out[l / 256][l % 256]);
    }
    out.zeroize();
}

/// Adds A (g / 8 - G + c_0) for public g, with c_0 by place or none.
fn add_rounding(a: &Matrix, g: &[u8], centres: &[u32], to: &mut [u32]) {
    let mut v = [[0; 256]; 5];
    for l in 0..NONCE {
        v[l / 256][l % 256] = ring::add(ring::mul(g[l] as u32, EIGHTH), centres[l]);
    }
    add_times(a, &v, to);
}

/// D or J of all attempts, from the reply to the difference.
fn differences(group: &Group, reply: &[u32], g: &[u8]) -> Vec<u32> {
    let (p, mut out) = (&group.profile, reply.to_vec());
    if p.form == Form::Coarse {
        for l in 0..out.len() {
            out[l] <<= p.cell_bits - p.middle - 4;
        }
        return out;
    }
    let ((first, second), mut centres) = (p.places(), Vec::with_capacity(NONCE));
    for l in 0..NONCE {
        centres.push(ring::reduce_signed(first[l].centres.0 - G));
    }
    for k in 0..out.len() / CORE {
        add_rounding(&group.a, &g[NONCE * k..], &centres, &mut out[CORE * k..]);
        for l in 0..CORE {
            out[CORE * k + l] =
                ring::add(out[CORE * k + l], ring::reduce_signed(G / 2 - second[l].centres.1));
        }
    }
    out
}

/// Copies the values of the new items of one kind to their places among all attempts.
pub fn place<T: Copy>(from: &[Vec<Origin>], side: usize, places: usize, new: &[T], to: &mut [T]) {
    let parts = if side == 0 { 1 } else { from[0].len() - 1 };
    for i in 0..from.len() * parts {
        if let Origin::New(x) = from[i / parts][side + i % parts] {
            to[i * places..(i + 1) * places].copy_from_slice(&new[x * places..(x + 1) * places]);
        }
    }
}

/// The count of new nonces.
fn new_nonces(layout: &Layout) -> usize {
    let mut count = 0;
    for k in 0..layout.from.len() {
        if let Origin::New(_) = layout.from[k][0] {
            count += 1;
        }
    }
    count
}

/// Bit l of a vector.
fn bit(words: &[u64], l: usize) -> u8 {
    ((words[l / 64] >> (l % 64)) & 1) as u8
}

/// Writes g of count new nonces at the places of a slot, from its three digits there.
fn rounding(l: &Slot, count: usize, low: &[u64], middle: &[u64], high: &[u64], new: &mut [u8]) {
    let mut part = vec![0u8; count * l.counts[0]];
    for i in 0..part.len() {
        part[i] = bit(low, i) | bit(middle, i) << 1 | bit(high, i) << 2;
    }
    values::scatter(new, NONCE, &l.runs[0], &part);
}

/// Whether a signer has listed attempt k as void.
pub fn void(listed: &[u64], signers: usize, count: usize, k: usize) -> bool {
    let mut any = 0;
    for s in 0..if listed.is_empty() { 0 } else { signers } {
        any |= listed[(s * count + k) / 64] >> ((s * count + k) % 64);
    }
    any & 1 == 1
}

/// a(1 / X).
fn conjugate(a: &[u32]) -> Poly {
    let mut out = [a[0]; 256];
    for i in 1..256 {
        out[i] = ring::sub(0, a[256 - i]);
    }
    out
}

/// Appends minus the transpose of A times public weights, over 8.
fn transposed(a: &Matrix, weights: &[u32], out: &mut Vec<u32>) {
    let mut hat = [[0; 256]; 6];
    for r in 0..6 {
        hat[r] = conjugate(&weights[256 * r..]);
        ring::ntt(&mut hat[r]);
    }
    for s in 0..5 {
        let mut wide = [0u64; 256];
        for r in 0..6 {
            for i in 0..256 {
                wide[i] += a.rows[r][s][i] as u64 * hat[r][i] as u64;
            }
        }
        let mut sum = [0; 256];
        for i in 0..256 {
            sum[i] = ring::mul(ring::reduce(wide[i]), Q - EIGHTH);
        }
        ring::intt(&mut sum);
        out.extend_from_slice(&conjugate(&sum));
    }
}

/// The stream for a piece of attempt k.
fn stream(share: &Share, rid: &Digest, k: usize, side: usize) -> Stream {
    #[cfg(feature = "sealed")]
    if share.group.profile.sealed {
        let place = [share.me as u8, k as u8, side as u8];
        return hash::prf(&share.own, "nunatak-cores/sealed-piece", &[&share.group.kid, rid, &place]);
    }
    hash::prf(&share.own, "nunatak-cores/piece", &[rid, &[k as u8, side as u8]])
}

/// Draws v for each place of a vector, appends it to sum, and appends the number whose bits are entered.
fn draw(mut stream: Stream, odd: u32, count: usize, sum: &mut Vec<u32>, bits: &mut Vec<u32>) {
    let mut block = [0u8; 136];
    let (range, end) = ((odd as usize).next_power_of_two() as u32, sum.len() + count);
    while sum.len() < end {
        stream.squeeze(&mut block);
        for i in 0..136 {
            let v = block[i] as u32 & (range - 1);
            if ct::open(v < odd) && sum.len() < end {
                let last = ((range / 2 - 1).wrapping_sub(v) >> 31).wrapping_neg();
                sum.push(v);
                bits.push(v.wrapping_sub(last & (odd - range / 2)) | (last & (range / 2)));
            }
        }
    }
    block.zeroize();
}

/// What Join copies from the carried items, at the places of their attempts.
struct Taken {
    nonce: Secret<u32>,
    core: Secret<u32>,
    g: Vec<u8>,
    own: Secret<u8>,
    /// The bits of the nonces and of the blocks, slot by slot.
    bits: Vec<[Secret<Vec<u64>>; 2]>,
    /// The name of each listed batch, and g of each carried nonce.
    rids: Vec<Digest>,
    listed: Vec<Vec<u8>>,
}

impl Taken {
    /// Zeros, with room for the bits of the given wires.
    fn new(layout: &Layout, plan: &Plan, batches: usize, m: usize) -> Taken {
        let (count, mut bits) = (layout.from.len(), Vec::new());
        for s in 0..layout.slots.len() {
            let carried = &layout.slots[s].carried;
            bits.push([room(plan, &carried[0], m), room(plan, &carried[1], m)]);
        }
        Taken {
            nonce: Secret::new(vec![0; count * NONCE]),
            core: Secret::new(vec![0; count * CORE]),
            g: vec![0; count * NONCE],
            own: Secret::new(vec![0; count * NONCE]),
            bits,
            rids: vec![[0; 64]; batches],
            listed: Vec::new(),
        }
    }

    /// Copies the bits of carried item number x of its kind.
    fn bits_of(&mut self, layout: &Layout, item: &Item, side: usize, x: usize, m: usize) {
        for s in 0..layout.slots.len() {
            let (runs, to) = (&layout.slots[s].runs[side], x * layout.slots[s].counts[side]);
            gathered(&mut self.bits[s][side], to, &item.bits, m, runs);
        }
    }

    /// Copies the values of an item, which serves this part of attempt k.
    fn values_of(&mut self, item: &Item, k: usize, part: usize) {
        let places = item.points.len();
        if part == 0 {
            self.nonce[k * NONCE..(k + 1) * NONCE].copy_from_slice(&item.points);
            self.g[k * NONCE..(k + 1) * NONCE].copy_from_slice(&item.g);
            self.own[k * NONCE..k * NONCE + item.own.len()].copy_from_slice(&item.own);
            self.listed.push(item.g.clone());
        } else {
            self.core[k * CORE + (part - 1) * places..k * CORE + part * places].copy_from_slice(&item.points);
        }
    }

    /// Notes the name of an item's batch at the place of its last digest.
    fn name_of(&mut self, batches: &[Digest], batch: &Digest, rid: &Digest) {
        for b in 0..batches.len() {
            if batches[b] == *batch {
                self.rids[b] = *rid;
            }
        }
    }
}

/// Copies the lanes of a slot from each vector of an item.
fn gathered(parts: &mut [Vec<u64>], to: usize, all: &[Vec<u64>], m: usize, runs: &Runs) {
    for i in 0..all.len() {
        values::gather_bits(&mut parts[i], to, &all[i], 0, m, runs);
    }
}

/// Zeros for the planes of these wires.
fn room(plan: &Plan, wires: &[Wire], m: usize) -> Secret<Vec<u64>> {
    let mut out = Secret::new(Vec::new());
    for i in 0..wires.len() {
        out.push(vec![0; m * plan.count(wires[i]).div_ceil(64)]);
    }
    out
}

/// The number of a party among the signers.
fn rank_of(signers: Set, me: usize) -> Option<usize> {
    let (all, mut rank) = (members(signers), None);
    for j in 0..all.len() {
        if all[j] == me {
            rank = Some(j);
        }
    }
    rank
}

/// Whether carried item number all has a place and the form of this part.
fn placed<T: Holds>(
    p: &Profile,
    items: &[T],
    places: &[usize],
    all: usize,
    part: usize,
    vectors: usize,
    m: usize,
    rank: Option<usize>,
) -> bool {
    let size = if part == 0 { NONCE } else { p.block() };
    all < places.len() && fits(items[places[all]].item(), part, size, vectors, m, rank)
}

/// The count of carried items, or None unless each has a place and the form of its part.
fn carried<T: Holds>(
    p: &Profile,
    layout: &Layout,
    items: &[T],
    places: &[usize],
    m: usize,
    rank: Option<usize>,
) -> Option<usize> {
    let (mut used, mut good) = (0, true);
    for i in 0..layout.from.len() * (1 + p.stages) {
        let (k, part) = (i / (1 + p.stages), i % (1 + p.stages));
        if let Origin::Carried(_, all) = layout.from[k][part] {
            let vectors = layout.slots[0].carried[(part > 0) as usize].len();
            good &= placed(p, items, places, all, part, vectors, m, rank);
            used += 1;
        }
    }
    if good { Some(used) } else { None }
}

/// Copies all carried items.
fn take<T: Holds>(
    layout: &Layout,
    plan: &Plan,
    order: &Order,
    items: &[T],
    places: &[usize],
    m: usize,
) -> Taken {
    let (batches, parts) = (order.batches(), layout.from[0].len());
    let mut out = Taken::new(layout, plan, batches.len(), m);
    for i in 0..layout.from.len() * parts {
        let (k, part) = (i / parts, i % parts);
        if let (Origin::Carried(x, all), Some(name)) = (layout.from[k][part], order.attempts[k][part]) {
            let item = items[places[all]].item();
            out.name_of(&batches, &name.batch, &item.rid);
            out.bits_of(layout, item, (part > 0) as usize, x, m);
            out.values_of(item, k, part);
        }
    }
    out
}

impl Batch {
    /// Builds the program, names the batch and gives the message of Join. places lists the carried items in the order
    /// of the request, which the caller has tested against its memory. fresh serves unsealed coarse masks.
    pub fn start(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        items: &[Held],
        places: &[usize],
        fresh: &[u8; 48],
    ) -> Result<(Batch, Vec<u8>), Abort> {
        ct::wiped!(STACK, { Batch::begin(share, keys, salt, request, order, items, places, fresh, 0) })
    }

    /// The same on a list of the carried items, with some rules of the engine left out.
    #[cfg(feature = "lab")]
    pub fn start_without(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        carried: &[&Item],
        fresh: &[u8; 48],
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let places: Vec<usize> = (0..carried.len()).collect();
        Batch::begin(share, keys, salt, request, order, carried, &places, fresh, rules)
    }

    fn begin<T: Holds>(
        share: &Share,
        keys: &Keys,
        salt: Salt,
        request: &Request,
        order: &Order,
        items: &[T],
        places: &[usize],
        fresh: &[u8; 48],
        rules: u64,
    ) -> Result<(Batch, Vec<u8>), Abort> {
        let (p, count, m) = (&share.group.profile, order.attempts.len(), keys.terms.small().m);
        let (layout, plan) = Layout::new(p, &keys.terms, request.preparers, order)?;
        let rank = rank_of(order.signers, share.me);
        let Some(used) = carried(p, &layout, items, places, m, rank) else { return Err(Abort::Used) };
        if used != places.len() || request.kid != share.group.kid || keys.me != share.me {
            return Err(Abort::Order);
        }
        let Taken { nonce, core, g, own, bits, rids, listed } = take(&layout, &plan, order, items, places, m);
        #[cfg(feature = "lab")]
        let (run, out) = Run::start_without(keys, salt, request, &held(&rids, &listed), plan, rules)?;
        #[cfg(not(feature = "lab"))]
        let (run, out) = Run::start(keys, salt, request, &held(&rids, &listed), plan)?;
        let _ = rules;
        let Some((mask, low)) = own_masks(share, &run.rid(), fresh, count, rank) else {
            return Err(Abort::Test);
        };
        let (joint, shared, difference) = (Secret::new(Vec::new()), Secret::new(Vec::new()), Vec::new());
        let carried = bits;
        Ok((
            Batch { run, layout, rank, nonce, core, carried, g, own, mask, low, joint, shared, difference },
            out,
        ))
    }

    /// Takes a reply, and gives the next message.
    pub fn step(&mut self, share: &Share, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            self.run.take(keys, reply)?;
            self.work(share)?;
            self.run.send(keys)
        })
    }

    /// The same, with a call before this party computes its values (false) and one after it (true).
    #[cfg(feature = "lab")]
    pub fn step_with(
        &mut self,
        share: &Share,
        keys: &Keys,
        reply: &[u8],
        hook: &mut dyn FnMut(bool, &Layout, &mut Run),
    ) -> Result<Vec<u8>, Abort> {
        self.run.take(keys, reply)?;
        hook(false, &self.layout, &mut self.run);
        self.work(share)?;
        hook(true, &self.layout, &mut self.run);
        self.run.send(keys)
    }

    /// Whether Verdict was sent.
    pub fn waits_for_verdict(&self) -> bool {
        self.run.waits_for_verdict()
    }

    /// What the next round needs. A failed public test stops the run.
    fn work(&mut self, share: &Share) -> Result<(), Abort> {
        let done = self.run.done();
        if done == 0 {
            self.joined(share);
        }
        self.before_sum(share, done)?;
        self.after_sum(share, done);
        if done + 1 == self.run.plan().round(self.layout.tags[0].bits.0) {
            self.run.settle()?;
            self.bit_tags(share);
        }
        Ok(())
    }

    /// The terms of the difference, in the round before its place.
    fn before_sum(&mut self, share: &Share, done: usize) -> Result<(), Abort> {
        if done + 1 != self.run.plan().round(self.layout.difference.0) {
            return Ok(());
        }
        if share.group.profile.form == Form::Coarse {
            self.round();
            self.coarse_terms(share);
            return Ok(());
        }
        let result = self.exact_terms(share);
        if result.is_err() {
            self.run.stop();
        }
        result
    }

    /// The sides and factors of the ties, and the digits of J'.
    fn after_sum(&mut self, share: &Share, done: usize) {
        let exact = share.group.profile.form == Form::Exact;
        if exact && done == self.run.plan().round(self.layout.difference.0) {
            self.sides(&share.group.profile);
        }
        if exact && Some(done) == self.run.plan().weights_ready() {
            self.factors(share);
        }
        if done == self.run.plan().ready_public(self.layout.slots[0].j[0]) {
            self.round();
            self.cells(share);
        }
    }

    /// Reads D or J, and gives the low bits of J'.
    fn cells(&mut self, share: &Share) {
        let (p, reply) = (&share.group.profile, self.run.public_residues(self.layout.difference.1));
        self.difference = differences(&share.group, reply, &self.g);
        let index = nearest(p, reply, &self.difference);
        for s in 0..p.slots {
            let l = &self.layout.slots[s];
            let mut digits = values::planes(&values::gather(&index, p.block(), &l.runs[1]), p.middle);
            for i in 0..p.middle {
                self.run.give_public(l.j[i], core::mem::take(&mut digits[i]));
            }
        }
    }

    /// Gives the sides of the ties of the difference.
    fn sides(&mut self, p: &Profile) {
        let reply = self.run.public_residues(self.layout.difference.1);
        for l in 0..reply.len() {
            self.shared[l] = ring::sub(reply[l], self.shared[l]);
        }
        for s in 0..p.slots {
            if let Some(ties) = &self.layout.slots[s].ties {
                let part = values::gather(&self.shared, p.block(), &self.layout.slots[s].runs[1]);
                self.run.give_residues(ties.side, part);
            }
        }
        self.shared.zeroize();
    }

    /// Gives the factors of the numbers V_j.
    fn factors(&mut self, share: &Share) {
        let (p, slots) = (&share.group.profile, &self.layout.slots);
        let (mut factors, mut weights) = (vec![Vec::new(); p.slots], vec![0; self.core.len()]);
        for t in 0..SUMS {
            for s in 0..p.slots {
                read_weights(&self.run, p, &slots[s], t, &mut weights);
            }
            let mut all = Vec::with_capacity(self.nonce.len());
            for k in 0..weights.len() / CORE {
                transposed(&share.group.a, &weights[CORE * k..], &mut all);
            }
            for s in 0..p.slots {
                factors[s].push(values::gather(&all, NONCE, &slots[s].runs[0]));
            }
        }
        for s in 0..p.slots {
            if let Some(ties) = &slots[s].ties {
                self.run.give_factors(ties.factors, core::mem::take(&mut factors[s]));
            }
        }
    }

    /// Reads g of the new nonces.
    fn round(&mut self) {
        let (run, count) = (&self.run, new_nonces(&self.layout));
        let mut all = vec![0u8; count * NONCE];
        for s in 0..self.layout.slots.len() {
            let l = &self.layout.slots[s];
            if let Some(new) = &l.nonces {
                let (low, middle) = (run.public_bits(new.g[0]), run.public_bits(new.g[1]));
                rounding(l, count, low, middle, run.public_bits(new.g[2]), &mut all);
            }
        }
        place(&self.layout.from, 0, NONCE, &all, &mut self.g);
    }

    /// Enters the dealt bits of the new items of one kind and gives the carried bits. It gives the points of the new
    /// items.
    fn items(&mut self, p: &Profile, side: usize, places: usize) -> Secret<u32> {
        let mut sums = Secret::new(Vec::new());
        for s in 0..p.slots {
            let l = &self.layout.slots[s];
            if let Some(new) = l.new_items(side) {
                deal(&mut self.run, new);
                let part = summed(&self.run, p, new, &l.runs[side]);
                if s == 0 {
                    sums = Secret::new(vec![0; part.len() / new.places * places]);
                }
                values::scatter(&mut sums, places, &l.runs[side], &part);
            }
            for i in 0..l.carried[side].len() {
                self.run.give_bits(l.carried[side][i], core::mem::take(&mut self.carried[s][side][i]));
            }
        }
        sums
    }

    /// After Join: the new items, the carried bits, the own dithers and pieces, and the tags over F.
    fn joined(&mut self, share: &Share) {
        let p = &share.group.profile;
        let sums = self.items(p, 0, NONCE);
        place(&self.layout.from, 0, NONCE, &sums, &mut self.nonce);
        let sums = self.items(p, 1, p.block());
        place(&self.layout.from, 1, p.block(), &sums, &mut self.core);
        if let Some(j) = self.rank {
            self.dithers(j);
        }
        if let (Some(j), Form::Exact) = (self.rank, p.form) {
            piece(&mut self.run, share, &self.layout, j, 0, &mut self.mask);
            piece(&mut self.run, share, &self.layout, j, 1, &mut self.low);
        }
        self.residue_tags(share);
    }

    /// The tags over F.
    fn residue_tags(&mut self, share: &Share) {
        let mut forms = residue_forms(share, &self.layout.roles, &self.nonce, &self.core);
        for v in 0..forms.len() {
            if tags_of(share, &self.layout.roles, v) {
                self.run.hand_f(self.layout.tags[v].residues.0, core::mem::take(&mut forms[v]));
            }
        }
    }

    /// Enters the own u_j of carried nonces, and reads those of new ones.
    fn dithers(&mut self, j: usize) {
        let mut old = Secret::new(Vec::with_capacity(self.own.len()));
        for i in 0..self.own.len() {
            if let Origin::Carried(..) = self.layout.from[i / NONCE][0] {
                old.push(self.own[i] as u32);
            }
        }
        for s in 0..self.layout.slots.len() {
            enter_dithers(&mut self.run, &self.layout.slots[s], j, &old);
        }
        if self.run.settle().is_err() {
            return;
        }
        let mut all = Secret::new(vec![0u32; self.own.len() - old.len()]);
        for s in 0..self.layout.slots.len() {
            read_dithers(&self.run, &self.layout.slots[s], j, &mut all);
        }
        for i in 0..self.own.len() {
            if let Origin::New(x) = self.layout.from[i / NONCE][0] {
                self.own[i] = all[x * NONCE + i % NONCE] as u8;
            }
        }
    }

    /// Forms minus A (u_j / 8 + m_j), plus low and u'_j / 16, plus L_j times the shared part, and erases low.
    fn terms(&mut self, share: &Share, j: usize) -> Vec<u32> {
        let weight = fq::lagrange(self.layout.roles.signers, share.me);
        let mut out = vec![0; self.core.len()];
        for s in 0..self.layout.slots.len() {
            let l = &self.layout.slots[s];
            let mut part = Secret::new(vec![0; self.run.plan().count(l.dithers[0])]);
            for e in 0..4 {
                values::add_plane(&mut part, self.run.known_bits(l.dithers[4 * j + e]), 1 << e);
            }
            values::scatter(&mut out, share.group.profile.block(), &l.runs[1], &part);
        }
        for l in 0..out.len() {
            let own = ring::add(ring::mul(out[l], SIXTEENTH), self.low[l]);
            out[l] = ring::add(own, ring::mul(weight, self.shared[l]));
        }
        for k in 0..out.len() / CORE {
            let mut v = [[0; 256]; 5];
            for l in 0..NONCE {
                let part = ring::mul(self.own[NONCE * k + l] as u32, Q - EIGHTH);
                v[l / 256][l % 256] = ring::sub(part, self.mask[NONCE * k + l]);
            }
            add_times(&share.group.a, &v, &mut out[CORE * k..]);
            v.zeroize();
        }
        self.low.zeroize();
        out
    }

    /// Adds A (xi / 8 - m_0) - xi' / 16 to the points of the shared part.
    fn share_part(&mut self, share: &Share) {
        for l in 0..self.core.len() {
            self.shared[l] = ring::sub(self.shared[l], ring::mul(self.core[l], SIXTEENTH));
        }
        for k in 0..self.core.len() / CORE {
            let mut v = [[0; 256]; 5];
            for l in 0..NONCE {
                v[l / 256][l % 256] = ring::mul(self.nonce[NONCE * k + l], EIGHTH);
            }
            for l in 0..if self.joint.is_empty() { 0 } else { NONCE } {
                v[l / 256][l % 256] = ring::sub(v[l / 256][l % 256], self.joint[NONCE * k + l]);
            }
            add_times(&share.group.a, &v, &mut self.shared[CORE * k..]);
            v.zeroize();
        }
    }

    fn exact_terms(&mut self, share: &Share) -> Result<(), Abort> {
        let (p, count) = (&share.group.profile, self.layout.from.len());
        self.shared = Secret::new(vec![0; self.core.len()]);
        if p.masks[1].trailing_zeros() > 0 {
            self.joint = Secret::new(vec![0; self.nonce.len()]);
        }
        let mut state = Ok(());
        for s in 0..p.slots {
            if state.is_ok() {
                let l = &self.layout.slots[s];
                state = joint_part(&self.run, p, l, count, &mut self.joint, &mut self.shared);
            }
        }
        state?;
        self.share_part(share);
        if let Some(j) = self.rank {
            let terms = self.terms(share, j);
            self.run.hand_residues(self.layout.difference.0, terms);
        }
        Ok(())
    }

    fn coarse_terms(&mut self, share: &Share) {
        if let Some(j) = self.rank {
            self.shared = Secret::new(vec![0; self.core.len()]);
            self.share_part(share);
            let (mut terms, centres) = (self.terms(share, j), vec![Q - G as u32; NONCE]);
            self.shared.zeroize();
            for k in 0..if j == 0 { terms.len() / CORE } else { 0 } {
                add_rounding(&share.group.a, &self.g[NONCE * k..], &centres, &mut terms[CORE * k..]);
            }
            for l in 0..if j == 0 { terms.len() } else { 0 } {
                terms[l] = ring::add(terms[l], share.group.profile.centre());
            }
            self.run.hand_residues(self.layout.difference.0, terms);
        }
    }

    /// The tags over K. The part of a slot takes the factor of this slot.
    fn bit_tags(&mut self, share: &Share) {
        let (p, count) = (&share.group.profile, self.layout.from.len());
        let (small, words, signers) = (p.small(), p.words(), members(self.layout.roles.signers));
        let (z, all) = (K::powers(small), words[p.slots]);
        let mut packed = Secret::new(Vec::with_capacity(all * count));
        for i in 0..count * p.slots {
            let (k, s) = (i / p.slots, i % p.slots);
            let (l, len) = (&self.layout.slots[s], 4 * (words[s + 1] - words[s]));
            let planes = joined(&self.run, l, small.m, k, p.stages * l.counts[1], len);
            for x in 0..len / 4 {
                packed.push(k::pack(&z, small.m, &planes, len, 4 * x));
            }
        }
        for v in 0..signers.len() {
            if tags_of(share, &self.layout.roles, v) {
                let place = self.layout.tags[v].bits.0;
                let key = &share.bit_tags[all * signers[v]..];
                let forms = bit_forms(&self.run, place, key, &packed, &words, count);
                self.run.hand_k(place, forms);
            }
        }
    }

    /// Takes the reply to Verdict.
    pub fn finish(mut self, share: &Share, reply: &[u8]) -> Result<Made, Abort> {
        ct::wiped!(STACK, {
            let digest = self.run.finish(reply)?;
            Ok(self.made(&share.group.profile, digest))
        })
    }

    /// The new items and, at a signer, the attempts.
    fn made(&self, p: &Profile, digest: Digest) -> Made {
        let (parts, mut items, mut attempts) = (1 + p.stages, Vec::new(), Vec::new());
        for i in 0..self.layout.from.len() * parts {
            if let Origin::New(x) = self.layout.from[i / parts][i % parts] {
                items.push((i, self.item(p, i / parts, i % parts, x)));
            }
        }
        if let Some(j) = self.rank {
            for k in 0..self.layout.from.len() {
                attempts.push(self.attempt(p, k, j));
            }
        }
        Made { digest, items, attempts }
    }

    fn item(&self, p: &Profile, k: usize, part: usize, x: usize) -> Item {
        let (rid, signers, preparers) =
            (self.run.rid(), self.layout.roles.signers, self.layout.roles.preparers);
        if part > 0 {
            let (n, g, own) = (p.block(), Vec::new(), Vec::new());
            let points = self.core[CORE * k + n * (part - 1)..CORE * k + n * part].to_vec();
            let bits = kept(&self.run, p, &self.layout, 1, x, n);
            return Item { rid, signers, preparers, part, points, bits, g, own };
        }
        let (points, g) =
            (self.nonce[NONCE * k..NONCE * (k + 1)].to_vec(), self.g[NONCE * k..NONCE * (k + 1)].to_vec());
        let (mut bits, mut own) = (Vec::new(), Vec::new());
        if self.rank.is_some() {
            own = self.own[NONCE * k..NONCE * (k + 1)].to_vec();
        }
        if p.form == Form::Exact {
            bits = kept(&self.run, p, &self.layout, 0, x, NONCE);
        }
        Item { rid, signers, preparers, part, points, bits, g, own }
    }

    fn attempt(&self, p: &Profile, k: usize, j: usize) -> Attempt {
        let (l, m, run) = (&self.layout, p.small().m, &self.run);
        let (mut w, mut mask, mut joint) = (Vec::new(), Vec::with_capacity(NONCE), Vec::new());
        let (mut zeta, mut bit_zeta) = (Vec::with_capacity(p.t()), Vec::with_capacity(p.t()));
        for e in 0..4 {
            let mut planes = vec![0; m * CORE / 64];
            for i in 0..p.slots * p.stages {
                let (slot, stage) = (&l.slots[i / p.stages], i % p.stages);
                let from = (k * p.stages + stage) * slot.counts[1];
                values::scatter_bits(
                    &mut planes,
                    stage * p.block(),
                    run.bits(slot.w[e]),
                    from,
                    m,
                    &slot.runs[1],
                );
            }
            w.push(planes);
        }
        for v in 0..p.t() {
            zeta.push(run.f(l.tags[v].residues.1)[k]);
            bit_zeta.push(run.k(l.tags[v].bits.1)[k]);
        }
        for i in 0..NONCE {
            mask.push(ring::centre(self.mask[NONCE * k + i]));
        }
        if !self.joint.is_empty() {
            joint = self.joint[NONCE * k..NONCE * (k + 1)].to_vec();
        }
        let listed = if let Some(voids) = l.voids { run.public_bits(voids) } else { &[] };
        Attempt {
            void: void(listed, p.t(), l.from.len(), k),
            difference: self.difference[CORE * k..CORE * (k + 1)].to_vec(),
            w,
            zeta,
            bit_zeta,
            shown: (run.private_f(l.tags[j].residues.0)[k], run.private_k(l.tags[j].bits.0)[k]),
            mask,
            joint,
        }
    }
}

/// The bits that new item number x of its kind keeps, by place.
fn kept(run: &Run, p: &Profile, layout: &Layout, side: usize, x: usize, places: usize) -> Vec<Vec<u64>> {
    let (m, mut bits) = (p.small().m, Vec::new());
    for s in 0..p.slots {
        if let Some(new) = layout.slots[s].new_items(side) {
            bits.resize(new.kept.len(), vec![0; m * places / 64]);
            for i in 0..new.kept.len() {
                let (part, runs) = (run.bits(new.kept[i]), &layout.slots[s].runs[side]);
                values::scatter_bits(&mut bits[i], 0, part, x * new.places, m, runs);
            }
        }
    }
    bits
}

/// J', from the reply to the difference and from D or J.
fn nearest(p: &Profile, reply: &[u32], difference: &[u32]) -> Vec<u32> {
    let mut index = reply.to_vec();
    for l in 0..if p.form == Form::Exact { index.len() } else { 0 } {
        index[l] = values::grid(difference[l], p.middle).0;
    }
    index
}

/// Writes the weights of sum t at the places of a slot.
fn read_weights(run: &Run, p: &Profile, l: &Slot, t: usize, weights: &mut [u32]) {
    if let Some(ties) = &l.ties {
        values::scatter(weights, p.block(), &l.runs[1], &run.weights(ties.tie)[t]);
    }
}

/// Whether this party sends at the places of the tags of signer number v.
fn tags_of(share: &Share, roles: &Roles, v: usize) -> bool {
    (roles.panel(2 * share.group.profile.f + 1, v) >> share.me) & 1 == 1
}

/// The 256 elements <xi, xi'> of one attempt.
fn elements(nonce: &[u32], core: &[u32]) -> Secret<F> {
    let (mut first, mut second, mut out) = (polys::<5>(nonce), polys::<6>(core), Vec::with_capacity(SLOTS));
    ring::vector_ntt(&mut first, 5);
    ring::vector_ntt(&mut second, 6);
    for s in 0..SLOTS {
        out.push(slot(&first, &second, s));
    }
    first.zeroize();
    second.zeroize();
    Secret::new(out)
}

/// The forms of the tags over F, signer by signer, where this party sends them.
fn residue_forms(share: &Share, roles: &Roles, nonce: &[u32], core: &[u32]) -> Vec<Vec<F>> {
    let (count, signers, mut forms) = (nonce.len() / NONCE, members(roles.signers), Vec::new());
    for _ in 0..signers.len() {
        forms.push(Vec::with_capacity(count));
    }
    for k in 0..count {
        let slots = elements(&nonce[NONCE * k..], &core[CORE * k..]);
        for v in 0..signers.len() {
            if tags_of(share, roles, v) {
                forms[v].push(F::dot(&share.tags[SLOTS * signers[v]..][..SLOTS], &slots));
            }
        }
    }
    forms
}

/// Writes the points of m_0 and m'_0 at the places of a slot.
fn joint_part(
    run: &Run,
    p: &Profile,
    l: &Slot,
    count: usize,
    joint: &mut [u32],
    shared: &mut [u32],
) -> Result<(), Abort> {
    if let Some(masks) = &l.masks
        && let Some((a, squares)) = masks.joint
    {
        let (first, second) = (count * l.counts[0], count * p.stages * l.counts[1]);
        let (all, digits) = (p.joint_bits(first, second), p.masks[1].trailing_zeros() as usize);
        let bits = roots::bits(run.residues(a), run.public_residues(squares), all)?;
        let (mut m, mut m2) = (Secret::new(vec![0; first]), Secret::new(vec![0; second]));
        weigh(&mut m, &bits[..digits * first], p.masks[0] as u32);
        weigh(&mut m2, &bits[digits * first..all], p.masks[2] as u32);
        values::scatter(joint, NONCE, &l.runs[0], &m);
        values::scatter(shared, p.block(), &l.runs[1], &m2);
    }
    Ok(())
}

/// Room for the own masks, which the coarse form fills at once. None if ExpandS runs out of bytes.
fn own_masks(
    share: &Share,
    rid: &Digest,
    fresh: &[u8],
    count: usize,
    rank: Option<usize>,
) -> Option<(Secret<u32>, Secret<u32>)> {
    let count = if rank.is_some() { count } else { 0 };
    let (mut mask, mut low) =
        (Secret::new(Vec::with_capacity(count * NONCE)), Secret::new(Vec::with_capacity(count * CORE)));
    let good =
        share.group.profile.form == Form::Exact || masks(share, rid, fresh, count, &mut mask, &mut low);
    if good { Some((mask, low)) } else { None }
}

/// Enters the bits of the own u_j of the carried nonces in a slot.
fn enter_dithers(run: &mut Run, l: &Slot, j: usize, old: &[u32]) {
    let count = if l.carried[0].is_empty() { 0 } else { 3 };
    let part = Secret::new(values::gather(old, NONCE, &l.runs[0]));
    let mut digits = values::planes(&part, count);
    for e in 0..count {
        run.enter_bits(l.carried[0][3 * j + e], core::mem::take(&mut digits[e]));
    }
}

/// Reads the own u_j of the new nonces in a slot.
fn read_dithers(run: &Run, l: &Slot, j: usize, all: &mut [u32]) {
    if let Some(new) = &l.nonces {
        let mut part = Secret::new(vec![0; run.plan().count(new.kept[0])]);
        for e in 0..3 {
            values::add_plane(&mut part, run.known_bits(new.kept[3 * j + e]), 1 << e);
        }
        values::scatter(all, NONCE, &l.runs[0], &part);
    }
}

/// The planes of the four digits of W of attempt k in a slot, joined.
fn joined(run: &Run, l: &Slot, m: usize, k: usize, lanes: usize, len: usize) -> Secret<u64> {
    let (mut planes, mut runs) = (vec![0; m * len], Vec::new());
    runs.push((0, lanes));
    for e in 0..4 {
        values::gather_bits(&mut planes, e * lanes, run.bits(l.w[e]), k * lanes, m, &runs);
    }
    Secret::new(planes)
}

/// The forms of the tags over K under one key, attempt by attempt.
fn bit_forms(run: &Run, place: Place, key: &[K], packed: &[K], words: &[usize], count: usize) -> Vec<K> {
    let (slots, mut forms, mut factors) = (words.len() - 1, Vec::with_capacity(count), Vec::new());
    for s in 0..slots {
        factors.push(run.slot_factor(place, s));
    }
    for k in 0..count {
        let (mut form, at) = (K::ZERO, words[slots] * k);
        for s in 0..slots {
            let part = K::dot(&key[words[s]..words[s + 1]], &packed[at + words[s]..at + words[s + 1]]);
            form = form.plus(&part.times(&factors[s]));
        }
        forms.push(form);
        form.zeroize();
    }
    forms
}

/// Whether an item has the form of this part.
fn fits(item: &Item, part: usize, places: usize, vectors: usize, m: usize, rank: Option<usize>) -> bool {
    let mut good = item.part == part && item.points.len() == places && item.bits.len() == vectors;
    for i in 0..item.bits.len() {
        good &= item.bits[i].len() == m * places / 64;
    }
    good && (part > 0 || (item.g.len() == NONCE && item.own.len() == if rank.is_some() { NONCE } else { 0 }))
}

/// The seed of the masks of attempt k.
fn seed(share: &Share, rid: &Digest, fresh: &[u8], k: usize) -> Digest {
    #[cfg(feature = "sealed")]
    if share.group.profile.sealed {
        let (mut out, place) = ([0; 64], [share.me as u8, k as u8]);
        hash::prf(&share.own, "nunatak-cores/seed", &[&share.group.kid, rid, &place]).squeeze(&mut out);
        return out;
    }
    hash::digest("nunatak-cores/masks", &[fresh, &share.own[..], &[share.me as u8], rid, &[k as u8]])
}

/// m_j and m'_j of the coarse form. False with chance under 2^-247.
fn masks(
    share: &Share,
    rid: &Digest,
    fresh: &[u8],
    count: usize,
    mask: &mut Vec<u32>,
    low: &mut Vec<u32>,
) -> bool {
    let mut good = true;
    for k in 0..count {
        let mut seed = seed(share, rid, fresh, k);
        let (mut first, mut second) = ([[0; 256]; 5], [[0; 256]; 6]);
        good &= mldsa::sample::expand_s(mldsa::Set::MlDsa65, &seed, &mut first, &mut second);
        for i in 0..5 {
            mask.extend_from_slice(&first[i]);
        }
        for i in 0..6 {
            low.extend_from_slice(&second[i]);
        }
        seed.zeroize();
        first.zeroize();
        second.zeroize();
    }
    ct::open(good)
}

/// The digits of the words of residues. Bits 23 and up hold the arc.
fn digits_of(xi: &[u32], count: usize) -> Secret<Vec<u64>> {
    let mut both = Secret::new(vec![0; xi.len()]);
    for l in 0..xi.len() {
        both[l] = values::preimage(xi[l]) | (xi[l].wrapping_neg() << 23);
    }
    Secret::new(values::planes(&both, count))
}

/// Enters the bits of summand i, if this party knows it.
fn deal_one(run: &mut Run, new: &Fresh, i: usize) {
    if run.known_residues(new.xi[i]).is_empty() {
        return;
    }
    let mut digits = digits_of(run.known_residues(new.xi[i]), 23 + new.top);
    if i < new.inputs.len() {
        for b in 0..22 + new.top {
            run.enter_bits(new.inputs[i][b], core::mem::take(&mut digits[b + (b > 22) as usize]));
        }
    } else {
        for d in 0..new.digits + new.top {
            run.enter_bits(new.set[d], core::mem::take(&mut digits[23 - new.digits + d]));
        }
    }
}

/// Enters the bits of each summand that this party knows.
pub fn deal(run: &mut Run, new: &Fresh) {
    for i in 0..new.xi.len() {
        deal_one(run, new, i);
    }
}

/// The points of E xi, by place in the slot.
pub fn summed(run: &Run, p: &Profile, new: &Fresh, runs: &Runs) -> Secret<u32> {
    let (matrix, lanes, mut at) = (p.chain().matrix().0, run.residues(new.xi[0]).len(), 0);
    let mut out = Secret::new(vec![0; lanes / new.groups * new.places]);
    for r in 0..matrix.len() {
        let mut line = Secret::new(vec![0; lanes]);
        for i in 0..new.xi.len() {
            let (xi, sign) = (run.residues(new.xi[i]), matrix[r][i]);
            for l in 0..if sign == 0 { 0 } else { lanes } {
                line[l] = if sign > 0 { ring::add(line[l], xi[l]) } else { ring::sub(line[l], xi[l]) };
            }
        }
        for x in 0..lanes / new.groups {
            out[x * new.places + at..][..runs[r].1].copy_from_slice(&line[x * new.groups..][..runs[r].1]);
        }
        at += runs[r].1;
    }
    out
}

/// Enters the v of a piece at the places of a slot, and adds its v'.
fn piece_in(run: &mut Run, piece: &Piece, runs: &Runs, each: usize, bits: &[u32], sum: &mut [u32]) {
    let part = Secret::new(values::gather(bits, each, runs));
    let mut digits = values::planes(&part, piece.inputs.len());
    for i in 0..piece.inputs.len() {
        run.enter_bits(piece.inputs[i], core::mem::take(&mut digits[i]));
    }
    let mut part = Secret::new(values::gather(sum, each, runs));
    for i in 0..piece.random.len() {
        values::add_plane(&mut part, run.known_bits(piece.random[i]), piece.odd << i);
    }
    values::scatter(sum, each, runs, &part);
}

/// The piece of signer number j for m (side 0) or m' (side 1).
fn piece_of(masks: &Masks, j: usize, side: usize) -> &Piece {
    if side == 0 { &masks.pieces[j].0 } else { &masks.pieces[j].1 }
}

/// Draws and enters the v of a piece of signer number j for all attempts, and gives the piece.
fn piece(run: &mut Run, share: &Share, layout: &Layout, j: usize, side: usize, sum: &mut Vec<u32>) {
    let (p, count, rid) = (&share.group.profile, layout.from.len(), run.rid());
    let (places, each) = if side == 0 { (NONCE, NONCE) } else { (CORE, p.block()) };
    let (mut bits, width) = (Secret::new(Vec::with_capacity(count * places)), p.masks[2 * side] as u32);
    let odd = width >> width.trailing_zeros();
    for k in 0..count {
        draw(stream(share, &rid, k, side), odd, places, sum, &mut bits);
    }
    for s in 0..p.slots {
        if let Some(masks) = &layout.slots[s].masks {
            piece_in(run, piece_of(masks, j, side), &layout.slots[s].runs[side], each, &bits, sum);
        }
    }
}

/// Adds width times the number whose digits are vectors of shared bits, lowest first.
fn weigh(to: &mut [u32], bits: &[u32], width: u32) {
    for i in 0..bits.len() {
        let (l, d) = (i % to.len(), i / to.len());
        to[l] = ring::add(to[l], ring::mul(bits[i], width << d));
    }
}

/// The coordinator's state in a batch.
pub struct Watch {
    relay: Relay,
    layout: Layout,
    rid: Digest,
    g: Vec<u8>,
    refused: bool,
}

impl Watch {
    /// rids holds the name of each listed batch, and g the rounding of each carried nonce in the order of the request.
    pub fn new(
        group: &Group,
        terms: &Terms,
        request: &Request,
        order: &Order,
        rids: &[Digest],
        g: &[Vec<u8>],
    ) -> Result<Watch, Abort> {
        let (layout, plan) = Layout::new(&group.profile, terms, request.preparers, order)?;
        let (mut all, mut good) = (vec![0; NONCE * order.attempts.len()], true);
        for k in 0..order.attempts.len() {
            if let Origin::Carried(x, _) = layout.from[k][0] {
                good = good && x < g.len() && g[x].len() == NONCE;
                if good {
                    all[NONCE * k..NONCE * (k + 1)].copy_from_slice(&g[x]);
                }
            }
        }
        if !good {
            return Err(Abort::Used);
        }
        let rid = request.name(&held(rids, g));
        Ok(Watch { relay: Relay::new(plan, &rid), layout, rid, g: all, refused: false })
    }

    /// The name of the batch.
    pub fn rid(&self) -> Digest {
        self.rid
    }

    /// Takes the messages of all preparers, and gives the replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let out = self.relay.round(messages);
        self.refused |= out.is_err();
        out
    }

    /// After the replies to Verdict, what the batch has shown.
    pub fn seen(&self, group: &Group) -> Option<Seen> {
        if self.refused || !self.relay.ended() {
            return None;
        }
        let (l, relay, p, mut g) = (&self.layout, &self.relay, &group.profile, self.g.clone());
        let nonces = new_nonces(l);
        let mut rounded = vec![0u8; nonces * NONCE];
        for s in 0..l.slots.len() {
            if let Some(new) = &l.slots[s].nonces {
                let (low, middle) = (relay.public_bits(new.g[0]), relay.public_bits(new.g[1]));
                rounding(&l.slots[s], nonces, low, middle, relay.public_bits(new.g[2]), &mut rounded);
            }
        }
        place(&l.from, 0, NONCE, &rounded, &mut g);
        let (count, all) = (l.from.len(), differences(group, relay.public_residues(l.difference.1), &g));
        let listed = if let Some(voids) = l.voids { relay.public_bits(voids) } else { &[] };
        let mut seen = Seen { digest: relay.digest(), g: Vec::new(), attempts: Vec::new() };
        for k in 0..count {
            if let Origin::New(_) = l.from[k][0] {
                seen.g.push((k * (1 + p.stages), g[NONCE * k..NONCE * (k + 1)].to_vec()));
            }
            seen.attempts.push((void(listed, p.t(), count, k), all[CORE * k..CORE * (k + 1)].to_vec()));
        }
        Some(seen)
    }
}
