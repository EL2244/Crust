//! The coordinator's part of a batch. Messages come and go in the rising order of the targets.
use crate::Abort;
use crate::bundle;
use crate::fp;
use crate::hash;
use crate::hash::Digest;
use crate::large;
use crate::prime;
use crate::program::Cut;
use crate::program::Kind;
use crate::program::Plan;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Step;
use crate::store::Data;
use crate::wire;
use mldsa::keccak::Xof;
use mldsa::ring;

#[cfg(feature = "firm")]
pub(crate) mod firm;
#[cfg(feature = "sealed")]
mod sealed;

/// The state of the coordinator.
pub struct Relay {
    plan: Plan,
    targets: Vec<usize>,
    g: Digest,
    /// The next step: 0 for Join, then the rounds, then Verdict.
    next: usize,
    publics: Vec<Data>,
    #[cfg(feature = "firm")]
    pub(crate) desk: firm::Desk,
    #[cfg(feature = "sealed")]
    bare: bool,
}

/// Adds a part in the ring to a sum, which is empty at first. Bits and elements of K add byte by byte.
struct Sum {
    bytes: Vec<u8>,
    values: Vec<u32>,
    wide: Vec<u64>,
}

impl Sum {
    fn new(ring: Ring, count: usize) -> Sum {
        let mut out = Sum { bytes: Vec::new(), values: Vec::new(), wide: Vec::new() };
        match ring {
            Ring::Bit | Ring::K => out.bytes = vec![0; ring.bytes(count)],
            Ring::Residue | Ring::Short => out.values = vec![0; count],
            Ring::F => out.values = vec![0; 11 * count],
            Ring::P26 => out.values = vec![0; 26 * count],
            Ring::Z(_) | Ring::P | Ring::Large => out.wide = vec![0; count],
            Ring::Large6 => out.wide = vec![0; 6 * count],
            Ring::L(_) => out.wide = vec![0; 256 * count],
            Ring::Six => out.wide = vec![0; 6 * count],
        }
        out
    }

    fn add(&mut self, ring: Ring, count: usize, part: &[u8]) -> Result<(), Abort> {
        match ring {
            Ring::Bit => return add_bits(&mut self.bytes, count, part),
            Ring::K => add_bytes(&mut self.bytes, part),
            Ring::Residue => add_residues(&mut self.values, &wire::take_ring(part, false, count)?),
            Ring::F => add_residues(&mut self.values, &wire::take_ring(part, true, count)?),
            Ring::Z(n) | Ring::L(n) => {
                let values = wire::take_wide(part, self.wide.len(), n)?;
                add_numbers(&mut self.wide, &values);
            }
            Ring::Short | Ring::P26 => {
                let values = fp::take(part, self.values.len())?;
                add_short(&mut self.values, &values);
            }
            Ring::P => add_primes(&mut self.wide, &prime::take_ring(part, false, count)?),
            Ring::Six => add_primes(&mut self.wide, &prime::take_ring(part, true, count)?),
            Ring::Large | Ring::Large6 => {
                let values = large::take(part, self.wide.len())?;
                add_large(&mut self.wide, &values);
            }
        }
        Ok(())
    }

    fn encode(self, ring: Ring) -> Vec<u8> {
        let mut out = Vec::new();
        match ring {
            Ring::Bit | Ring::K => return self.bytes,
            Ring::Residue => wire::put_ring(&mut out, &self.values, false),
            Ring::F => wire::put_ring(&mut out, &self.values, true),
            Ring::Z(n) | Ring::L(n) => wire::put_wide(&mut out, &self.wide, n),
            Ring::Short | Ring::P26 => wire::put_values(&mut out, &self.values, 10),
            Ring::P => prime::put_ring(&mut out, &self.wide, false),
            Ring::Six => prime::put_ring(&mut out, &self.wide, true),
            Ring::Large | Ring::Large6 => wire::put_wide(&mut out, &self.wide, 49),
        }
        out
    }
}

fn add_bits(sum: &mut [u8], count: usize, part: &[u8]) -> Result<(), Abort> {
    if !count.is_multiple_of(8) && part[count / 8] >> (count % 8) != 0 {
        return Err(Abort::Malformed);
    }
    add_bytes(sum, part);
    Ok(())
}

fn add_bytes(sum: &mut [u8], part: &[u8]) {
    for i in 0..part.len() {
        sum[i] ^= part[i];
    }
}

fn add_residues(sum: &mut [u32], values: &[u32]) {
    for i in 0..values.len() {
        sum[i] = ring::add(sum[i], values[i]);
    }
}

fn add_numbers(sum: &mut [u64], values: &[u64]) {
    for i in 0..values.len() {
        sum[i] = sum[i].wrapping_add(values[i]);
    }
}

fn add_short(sum: &mut [u32], values: &[u32]) {
    for i in 0..values.len() {
        sum[i] = fp::add(sum[i], values[i]);
    }
}

fn add_primes(sum: &mut [u64], values: &[u64]) {
    for i in 0..values.len() {
        sum[i] = prime::add(sum[i], values[i]);
    }
}

fn add_large(sum: &mut [u64], values: &[u64]) {
    for i in 0..values.len() {
        sum[i] = large::add(sum[i], values[i]);
    }
}

/// The rank of a sender, and the first byte of its part of a place.
type Part = (usize, usize);

/// Adds the cells of one sender, which follow its list of void bits, and notes this list from bit at on.
fn add_cells(sum: &mut [u32], voids: &mut [u64], at: usize, cut: Cut, part: &[u8]) -> Result<(), Abort> {
    let groups = sum.len() / cut.group;
    let skip = wire::bytes(groups, 1);
    let list = wire::take_bits(&part[..skip], groups)?;
    let values = wire::take_values(&part[skip..], sum.len(), cut.bits)?;
    wire::copy_bits(voids, at, &list, 0, groups);
    for i in 0..sum.len() {
        sum[i] += values[i];
    }
    Ok(())
}

/// The sums of the cells of all senders, and their void bits.
fn all_cells(
    step: &Step,
    cut: Cut,
    messages: &[Vec<u8>],
    parts: &[Part],
) -> Result<(Vec<u32>, Vec<u64>), Abort> {
    let (groups, len) = (step.count / cut.group, step.sent());
    let mut sum = vec![cut.offset + ((1 << (cut.bits - cut.kept)) >> 1); step.count];
    let mut voids = vec![0; (groups * parts.len()).div_ceil(64)];
    for s in 0..parts.len() {
        let (j, at) = parts[s];
        add_cells(&mut sum, &mut voids, s * groups, cut, &messages[j][at..at + len])?;
    }
    Ok((sum, voids))
}

/// Rounds the sums of the cells to the bits of the reply.
fn round_cells(sum: &mut [u32], cut: Cut) {
    for i in 0..sum.len() {
        sum[i] = (sum[i] >> (cut.bits - cut.kept)) & ((1 << cut.kept) - 1);
    }
}

/// Hands the lists of void bits, of len bytes each, to the chain and to all but their senders.
fn pass_lists(messages: &[Vec<u8>], parts: &[Part], len: usize, chain: &mut Xof, replies: &mut [Vec<u8>]) {
    for s in 0..parts.len() {
        let (j, at) = parts[s];
        chain.absorb(&messages[j][at..at + len]);
        for v in 0..replies.len() {
            if v != j {
                replies[v].extend_from_slice(&messages[j][at..at + len]);
            }
        }
    }
}

/// The sum of the parts of all senders.
fn summed(step: &Step, messages: &[Vec<u8>], parts: &[Part]) -> Result<Vec<u8>, Abort> {
    let (ring, count, len) = (step.ring, step.count, step.sent());
    let mut sum = Sum::new(ring, count);
    for s in 0..parts.len() {
        let (j, at) = parts[s];
        sum.add(ring, count, &messages[j][at..at + len])?;
    }
    Ok(sum.encode(ring))
}

/// The parts of a place, and the first bytes after them.
fn parts(step: &Step, targets: &[usize], at: &mut [usize]) -> Vec<Part> {
    let mut out = Vec::new();
    for j in 0..targets.len() {
        if (step.senders >> targets[j]) & 1 == 1 {
            out.push((j, at[j]));
            at[j] += step.sent();
        }
    }
    out
}

/// What a round has formed so far.
struct Round {
    at: Vec<usize>,
    chain: Xof,
    opened: Vec<Vec<u8>>,
    replies: Vec<Vec<u8>>,
    parts: Vec<Xof>,
}

/// The reply of a cut place. Its lists go to the chain and to the replies first.
fn cut_reply(
    step: &Step,
    cut: Cut,
    messages: &[Vec<u8>],
    parts: &[Part],
    round: &mut Round,
    publics: &mut [Data],
) -> Result<Vec<u8>, Abort> {
    let ((mut values, voids), mut bytes) = (all_cells(step, cut, messages, parts)?, Vec::new());
    let len = wire::bytes(step.count / cut.group, 1);
    round_cells(&mut values, cut);
    pass_lists(messages, parts, len, &mut round.chain, &mut round.replies);
    wire::put_values(&mut bytes, &values, cut.kept);
    keep(publics, step.voids, Data::Words(voids));
    keep(publics, step.public, Data::Residues(values));
    Ok(bytes)
}

/// The values from a bundle, or the sum of the parts.
fn opened_or_summed(
    step: &Step,
    messages: &[Vec<u8>],
    parts: &[Part],
    opened: &mut Vec<u8>,
) -> Result<Vec<u8>, Abort> {
    if step.packed.is_some() { Ok(core::mem::take(opened)) } else { summed(step, messages, parts) }
}

/// The reply of any other place.
fn whole_reply(
    step: &Step,
    messages: &[Vec<u8>],
    parts: &[Part],
    opened: &mut Vec<u8>,
    publics: &mut [Data],
) -> Result<Vec<u8>, Abort> {
    let bytes = opened_or_summed(step, messages, parts, opened)?;
    if step.mask.is_none() {
        keep(publics, step.public, Data::decode(step.ring, step.count, &bytes)?);
    }
    Ok(bytes)
}

/// Hands the reply of a place to the targets that get it.
fn pass_sum(step: &Step, targets: &[usize], reply: &[u8], replies: &mut [Vec<u8>]) {
    for v in 0..targets.len() {
        if step.replied(targets[v]) > 0 {
            replies[v].extend_from_slice(reply);
        }
    }
}

impl Relay {
    /// For a plan and the name of its batch.
    pub fn new(plan: Plan, rid: &Digest) -> Relay {
        let mut publics = Vec::with_capacity(plan.publics.len());
        for _ in 0..plan.publics.len() {
            publics.push(Data::None);
        }
        Relay {
            targets: plan.targets(),
            plan,
            g: *rid,
            next: 0,
            publics,
            #[cfg(feature = "firm")]
            desk: firm::Desk::default(),
            #[cfg(feature = "sealed")]
            bare: false,
        }
    }

    /// For a run with the name g_0. Its first messages are those of round 1.
    pub fn open(plan: Plan, name: &Digest) -> Relay {
        let mut out = Relay::new(plan, name);
        out.next = 1;
        out
    }

    /// Takes a plan that extends the present one. Order as at Run::grow.
    pub fn grow(&mut self, plan: Plan) -> Result<(), Abort> {
        if self.next == 0 || self.next > self.plan.rounds() + 1 || !plan.extends(&self.plan, self.next - 1) {
            return Err(Abort::Order);
        }
        for _ in self.publics.len()..plan.publics.len() {
            self.publics.push(Data::None);
        }
        self.plan = plan;
        Ok(())
    }

    /// Takes the messages of Join, of a round or of Verdict, in turn, and gives the reply for each target.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (run, end) = (self.plan.run, self.plan.rounds() + 1);
        #[cfg(feature = "firm")]
        if self.plan.is_firm() {
            return Err(Abort::Order);
        }
        if messages.len() != self.targets.len()
            || self.next > end
            || (run && (self.next == 0 || self.next == end))
        {
            return Err(Abort::Order);
        }
        let out = if self.next == 0 {
            self.toward(messages, &[Ring::K], Plan::JOIN)
        } else if self.next <= self.plan.rounds() {
            self.places(messages)
        } else {
            self.toward(messages, &self.plan.rings(), Plan::VERDICT)
        };
        self.next = if out.is_ok() { self.next + 1 } else { usize::MAX };
        out
    }

    /// The ranks of the senders, after a test of all lengths.
    fn senders(&self, messages: &[Vec<u8>], each: usize, join: bool) -> Result<Vec<usize>, Abort> {
        let (t, mut good) = (self.targets.len(), true);
        let mut senders = Vec::with_capacity(t);
        for j in 0..t {
            let sends = join || (self.plan.parties.preparers >> self.targets[j]) & 1 == 1;
            good &= messages[j].len() == sends as usize * each * (t - 1);
            if sends {
                senders.push(j);
            }
        }
        if good { Ok(senders) } else { Err(Abort::Malformed) }
    }

    /// The sums toward each target, for messages with one element of each ring toward each other target.
    fn toward(&self, messages: &[Vec<u8>], rings: &[Ring], join: bool) -> Result<Vec<Vec<u8>>, Abort> {
        let senders = self.senders(messages, Ring::elements(rings), join)?;
        let mut out = vec![Vec::new(); self.targets.len()];
        toward_all(messages, &senders, rings, &mut out)?;
        Ok(out)
    }

    /// Room for the replies, after a test of all lengths.
    fn room(&self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (r, t, mut good) = (self.next, self.targets.len(), true);
        let mut replies = Vec::with_capacity(t);
        for j in 0..t {
            good &= messages[j].len() == self.plan.sent(r, self.targets[j]);
            replies.push(Vec::with_capacity(self.plan.replied(r, self.targets[j])));
        }
        if good { Ok(replies) } else { Err(Abort::Malformed) }
    }

    /// The reply of place number i of the round.
    fn reply(&mut self, i: usize, messages: &[Vec<u8>], round: &mut Round) -> Result<Vec<u8>, Abort> {
        let step = &self.plan.steps[self.plan.rounds[self.next - 1][i]];
        let parts = parts(step, &self.targets, &mut round.at);
        if let Kind::Cut(cut) = step.kind {
            cut_reply(step, cut, messages, &parts, round, &mut self.publics)
        } else {
            whole_reply(step, messages, &parts, &mut round.opened[i], &mut self.publics)
        }
    }

    fn place(&mut self, i: usize, messages: &[Vec<u8>], round: &mut Round) -> Result<(), Abort> {
        let reply = self.reply(i, messages, round)?;
        let step = &self.plan.steps[self.plan.rounds[self.next - 1][i]];
        if step.unseen != 0 {
            round.parts[step.part].absorb(&reply);
        } else if !matches!(step.kind, Kind::Loose(_)) {
            round.chain.absorb(&reply);
        }
        pass_sum(step, &self.targets, &reply, &mut round.replies);
        Ok(())
    }

    fn all_places(&mut self, messages: &[Vec<u8>], round: &mut Round) -> Result<(), Abort> {
        for i in 0..self.plan.rounds[self.next - 1].len() {
            self.place(i, messages, round)?;
        }
        Ok(())
    }

    fn places(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let (r, t, replies) = (self.next, self.targets.len(), self.room(messages)?);
        #[cfg(feature = "sealed")]
        let (plain, sums) = self.unseal(messages);
        #[cfg(feature = "sealed")]
        let messages = if self.plan.guards() == 0 { messages } else { &plain[..] };
        let (first, all) = (self.plan.bundled(r) - self.plan.ring_bundled(r), self.plan.bundled(r));
        let mut opened = bundle::open(&self.plan, r, &messages[..if all > 0 { t } else { 0 }])?;
        bundle::open_rings(&self.plan, r, messages, first, &mut opened)?;
        let (unseen, mut parts) = (self.plan.parts_in(r), Vec::new());
        for i in 0..unseen.len() {
            parts.push(hash::part(r, &self.g, i));
        }
        let mut round = Round { at: vec![all; t], chain: hash::chain(r, &self.g), opened, replies, parts };
        self.all_places(messages, &mut round)?;
        round.parts.reverse();
        for i in 0..unseen.len() {
            if let Some(part) = round.parts.pop() {
                let h = part.digest64();
                round.chain.absorb(&h);
                for v in 0..t {
                    if (unseen[i] >> self.targets[v]) & 1 == 1 {
                        round.replies[v].extend_from_slice(&h);
                    }
                }
            }
        }
        if self.plan.verdict_in(r).is_some() {
            let (rings, mut tails, mut all) =
                (self.plan.rings_in(r), Vec::with_capacity(t), Vec::with_capacity(t));
            for j in 0..t {
                tails.push(messages[j][round.at[j]..].to_vec());
                all.push(j);
            }
            toward_all(&tails, &all, &rings, &mut round.replies)?;
        }
        #[cfg(feature = "sealed")]
        sealed::append(&sums, &mut round.replies);
        self.g = hash::close(round.chain).0;
        Ok(round.replies)
    }

    /// Whether the replies to Verdict were given. After a malformed message it stays false, and round refuses.
    pub fn ended(&self) -> bool {
        self.next == self.plan.rounds() + 2
    }

    /// The plan.
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    /// The digest of the last round so far.
    pub fn digest(&self) -> Digest {
        self.g
    }

    /// All public vectors so far.
    #[cfg(feature = "firm")]
    pub(crate) fn publics(&self) -> &[Data] {
        &self.publics
    }

    /// A public reply of bits.
    pub fn public_bits(&self, p: Public) -> &[u64] {
        self.publics[p.0].words()
    }

    /// A public reply modulo 2^n or P.
    pub fn public_wide(&self, p: Public) -> &[u64] {
        self.publics[p.0].wide()
    }

    /// A public reply of residues, or the values of a cut reply.
    pub fn public_residues(&self, p: Public) -> &[u32] {
        self.publics[p.0].residues()
    }
}

fn keep(publics: &mut [Data], p: Option<Public>, data: Data) {
    if let Some(p) = p {
        publics[p.0] = data;
    }
}

/// The sum in one ring toward the target with rank v. Each message has each bytes for a target, and this ring starts at
/// byte from of them.
fn toward_ring(
    messages: &[Vec<u8>],
    senders: &[usize],
    ring: Ring,
    v: usize,
    each: usize,
    from: usize,
) -> Result<Vec<u8>, Abort> {
    let (mut sum, len) = (Sum::new(ring, 1), ring.bytes(1));
    for s in 0..senders.len() {
        let j = senders[s];
        if j != v {
            let at = each * (v - (j < v) as usize) + from;
            sum.add(ring, 1, &messages[j][at..at + len])?;
        }
    }
    Ok(sum.encode(ring))
}

/// The sums toward the target with rank v.
fn toward_one(messages: &[Vec<u8>], senders: &[usize], rings: &[Ring], v: usize) -> Result<Vec<u8>, Abort> {
    let each = Ring::elements(rings);
    let mut out = Vec::with_capacity(each);
    for i in 0..rings.len() {
        let sum = toward_ring(messages, senders, rings[i], v, each, out.len())?;
        out.extend_from_slice(&sum);
    }
    Ok(out)
}

/// Appends these sums to the reply of each target.
fn toward_all(
    messages: &[Vec<u8>],
    senders: &[usize],
    rings: &[Ring],
    out: &mut [Vec<u8>],
) -> Result<(), Abort> {
    for v in 0..out.len() {
        let sums = toward_one(messages, senders, rings, v)?;
        out[v].extend_from_slice(&sums);
    }
    Ok(())
}
