//! Check: a group of five lanes tests claims that are linear in the slots of a session. Names (K9, omega, Lin) are those
//! of section 6 of specs/glaze-lasting.md.
use crate::draws::mod_p;
use crate::error::{Abort, check};
use crate::pairs::{Digest, TAG, draw_p};
use crate::ring;
use crate::samples::{self, On};
use crate::session::{LANES, Message, Session, WIPE, hashed};
use crate::store::{Loaded, Write};
use crate::zq::{self, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;

/// The number of the step in tags.
const STEP: u8 = 12;

/// The claim that the sum of factor times slot over the terms is the value.
#[derive(Clone)]
pub struct Claim {
    /// Slots with their factors.
    pub terms: Vec<(usize, Fp)>,
    /// The value.
    pub value: Fp,
}

/// Bytes of the message to one verifier, with its tag.
pub const BYTES: usize = zq::bytes(LANES) + 64 + TAG;

/// A call whose messages have left.
pub struct Call {
    /// The hash of vw, group and claims.
    context: Digest,
    /// The matrix of beta, and for each lane the weights on the share.
    beta: Vec<Vec<Zq>>,
    lasting: Vec<Vec<Zq>>,
    /// For each lane, what the party adds to the sum of all omega, and t less its own part of the claims.
    own: Secret<Vec<Zq>>,
    class: Secret<Vec<Fp>>,
    /// The joined keys of the group, partner by partner.
    keys: Secret<Vec<Zq>>,
}

/// A call whose incoming messages have passed the tests of tag and range.
pub struct Read {
    call: Call,
    messages: Vec<Message>,
}

/// A call whose digit tests are made.
pub struct Tested {
    sums: Secret<Vec<Zq>>,
    class: Secret<Vec<Fp>>,
    failed: Secret<[u64; 1]>,
}

#[cfg(feature = "lab")]
impl Tested {
    /// For tests: a call whose digit tests passed, with these sums and classes.
    pub fn of(sums: Vec<Zq>, class: Vec<Fp>) -> Tested {
        Tested { sums: Secret::new(sums), class: Secret::new(class), failed: Secret::new([0]) }
    }
}

/// The hash of vw, group and claims, if each slot lies below n.
pub fn context(vw: &Digest, group: usize, claims: &[Claim], n: usize) -> Option<Digest> {
    let (mut bytes, mut fits) = (Vec::new(), claims.len() < 1 << 16);
    for i in 0..claims.len() {
        let terms = &claims[i].terms;
        fits &= terms.len() < 1 << 16;
        bytes.extend_from_slice(&(terms.len() as u16).to_le_bytes());
        for j in 0..terms.len() {
            fits &= terms[j].0 < n;
            bytes.extend_from_slice(&(terms[j].0 as u16).to_le_bytes());
            bytes.extend_from_slice(&terms[j].1.value().to_le_bytes()[..6]);
        }
        bytes.extend_from_slice(&claims[i].value.value().to_le_bytes()[..6]);
    }
    let mut x = Xof::labelled(b"glaze-lasting/check");
    x.absorb_string(vw);
    x.absorb_string(&[group as u8]);
    x.absorb_string(&bytes);
    if fits { Some(x.digest64()) } else { None }
}

/// The lanes: the weights on slots and the weighted value of each, and then beta.
fn lanes(context: &Digest, claims: &[Claim], n: usize) -> (Vec<Vec<Fp>>, Vec<Fp>, Vec<Zq>) {
    let mut s = Xof::labelled(b"glaze-lasting/lanes").with(context).finish();
    let (mut weights, mut values) = (vec![vec![Fp::ZERO; n]; LANES], vec![Fp::ZERO; LANES]);
    for l in 0..LANES {
        for i in 0..claims.len() {
            let (x, terms) = (draw_p(&mut s), &claims[i].terms);
            values[l] = values[l] + x * claims[i].value;
            for j in 0..terms.len() {
                weights[l][terms[j].0] = weights[l][terms[j].0] + x * terms[j].1;
            }
        }
    }
    let mut beta = Vec::with_capacity(LANES);
    for _ in 0..LANES {
        beta.push(Zq::draw(&mut s));
    }
    (weights, values, beta)
}

/// The matrix of the product with beta modulo X^l - X - 4, by columns: column m holds beta X^m.
pub(crate) fn powers(beta: &[Zq]) -> Vec<Vec<Zq>> {
    let (l, mut out) = (beta.len(), vec![beta.to_vec()]);
    for m in 1..l {
        let (top, mut next) = (out[m - 1][l - 1], vec![Zq::ZERO; l]);
        next[1..].copy_from_slice(&out[m - 1][..l - 1]);
        next[0] = top * Zq::from_u64(4);
        next[1] += top;
        out.push(next);
    }
    out
}

/// Lane l of x + beta x', for a list that begins with x and then x'.
pub(crate) fn joined(beta: &[Vec<Zq>], both: &[Zq], l: usize) -> Zq {
    let mut out = both[l];
    for m in 0..beta.len() {
        out += beta[m][l] * both[beta.len() + m];
    }
    out
}

impl Call {
    /// The sums of the five claims on joined tags or keys: those of the group, and those on the share.
    fn sums(&self, fresh: &[Zq], weight: Zq, lasting: &[Zq]) -> Secret<Vec<Zq>> {
        let mut out = Secret::new(vec![Zq::ZERO; LANES]);
        for l in 0..LANES {
            out[l] = joined(&self.beta, fresh, l) + weight * zq::dot(&self.lasting[l], lasting);
        }
        out
    }

    /// The same on the keys of the k-th partner, less its joined digit times what it sent.
    fn due(&self, k: usize, weight: Zq, on: &On, sent: &[Zq]) -> Secret<Vec<Zq>> {
        let (keys, digit) = (&self.keys[2 * LANES * k..2 * LANES * (k + 1)], samples::digit_q(&on.digits));
        let mut out = self.sums(keys, weight, &on.joined);
        for l in 0..LANES {
            out[l] -= digit * sent[l];
        }
        out
    }
}

/// Adds what a partner sent, lane by lane.
fn add(sums: &mut [Zq], sent: &[Zq]) {
    for l in 0..LANES {
        sums[l] += sent[l];
    }
}

impl Session {
    /// Whether a group is unspent.
    pub fn unspent(&self, group: usize) -> bool {
        group < self.plan.groups && self.spent >> group & 1 == 0
    }

    /// The part of a list on the places toward one verifier that belongs to a group.
    fn of_group<'a>(&self, all: &'a [Zq], group: usize) -> &'a [Zq] {
        &all[self.plan.first(group)..self.plan.first(group + 1)]
    }

    /// The call with its weights, and Lin of <a, lambda x> for each lane.
    fn call(&self, group: usize, context: Digest, claims: &[Claim]) -> (Call, Secret<Vec<Zq>>) {
        let (n, pads) = (self.slots.len(), self.toward(self.pairs.place, group));
        let (weights, values, beta) = lanes(&context, claims, n);
        let (own, class) = (Secret::new(Vec::with_capacity(LANES)), Secret::new(values));
        let mut keys = Secret::new(Vec::with_capacity(2 * LANES * self.keys.len()));
        for k in 0..self.keys.len() {
            keys.extend_from_slice(self.of_group(&self.keys[k].joined, group));
        }
        let mut call = Call { context, beta: powers(&beta), lasting: Vec::new(), own, class, keys };
        let mut keyed = Secret::new(Vec::with_capacity(LANES));
        for l in 0..LANES {
            let (phi, mut g) = (ring::functional(&weights[l]), Vec::with_capacity(n));
            for i in 0..n {
                g.push(Zq::from_i64(phi[i]));
            }
            keyed.push(zq::dot(&g, &self.keyed));
            call.own.push(joined(&call.beta, pads, l) + zq::dot(&g, &self.rest));
            call.class[l] = call.class[l] - Fp::dot(&weights[l], &self.slots);
            let mut back = self.vectors.adjoint(&g);
            for i in 0..back.len() {
                back[i] = -back[i];
            }
            call.lasting.push(back);
        }
        (call, keyed)
    }

    /// Spends the group, erases its values, tags, keys and pads, and gives messages. The call keeps a copy of its keys.
    pub fn check(
        &mut self,
        loaded: &Loaded,
        group: usize,
        claims: &[Claim],
        vw: &Digest,
    ) -> Result<(Call, Vec<u8>), Abort> {
        ct::wiped!(WIPE, {
            check(Abort::State, self.ready() && self.unspent(group))?;
            self.admitted(loaded)?;
            let context = context(vw, group, claims, self.slots.len()).ok_or(Abort::State)?;
            self.spent |= 1 << group;
            let (call, keyed) = self.call(group, context, claims);
            let (others, weight, mut out) = (self.others(), self.weights[self.pairs.place], Vec::new());
            for k in 0..others.len() {
                let (partner, mut sent) = (self.pairs.set[others[k]], [Zq::ZERO; LANES]);
                for l in 0..LANES {
                    sent[l] = joined(&call.beta, self.of_group(&self.held[k], group), l) - keyed[l];
                }
                let tags = self.of_group(&self.tags[k].joined, group);
                let sums = call.sums(tags, weight, &loaded.toward(partner).0.joined);
                let mut message = Vec::with_capacity(BYTES);
                zq::pack(&sent, &mut message);
                let hash = hashed(&context, [self.pairs.party(), partner], &message, &sums);
                message.extend_from_slice(&hash);
                self.pairs.hand(others[k], STEP, &context, &message, &mut out);
            }
            self.erase(self.plan.first(group), self.plan.first(group + 1));
            ct::open_slice(&out);
            Ok((call, out))
        })
    }

    /// The messages of the other members in rising order: tags and ranges. No digit is read.
    pub fn read_check(&self, loaded: &Loaded, call: Call, messages: &[u8]) -> Result<Read, Abort> {
        ct::wiped!(1 << 12, {
            self.admitted(loaded)?;
            Ok(Read { messages: self.read(STEP, &call.context, messages, LANES)?, call })
        })
    }

    /// The digit tests and the marks, in one act with the caller's own digit tests: more holds a verdict for each
    /// partner in rising order, which is 0 for a pass.
    pub fn test(&self, loaded: &mut Loaded, read: Read, more: &[u64]) -> Result<(Tested, Write), Abort> {
        ct::wiped!(WIPE, {
            self.admitted(loaded)?;
            let (call, others, partners) = (read.call, self.others(), self.partners());
            check(Abort::State, more.len() == partners.len())?;
            let (mut sums, mut any) = (Secret::new(call.own.to_vec()), Secret::new([0u64]));
            let (mut failed, own) = (Secret::new(more.to_vec()), self.pairs.party());
            for k in 0..partners.len() {
                let (on, (sent, bytes, hash)) = (loaded.toward(partners[k]).1, &read.messages[k]);
                let due = call.due(k, self.weights[others[k]], on, sent);
                add(&mut sums, sent);
                failed[k] |= samples::differ(&hashed(&call.context, [partners[k], own], bytes, &due), hash);
                any[0] |= failed[k];
            }
            Ok((Tested { sums, class: call.class, failed: any }, loaded.mark(&partners, &failed)))
        })
    }

    /// Once the marks are written: the verdicts and K9.
    pub fn accept(&self, loaded: &Loaded, tested: Tested) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            self.passed(loaded, tested.failed[0])?;
            let bound = self.constants().lane_bound.mul_u64(self.pairs.len() as u64 - 1);
            let (mut over, mut off) = (0, 0);
            for l in 0..tested.sums.len() {
                let lw = tested.sums[l].centred();
                over |= lw.above(bound);
                off |= (mod_p(lw) - tested.class[l]).value();
            }
            check(Abort::LaneBound, over == 0)?;
            check(Abort::LaneClass, off == 0)
        })
    }
}
