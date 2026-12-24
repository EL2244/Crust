//! Check: a group of lanes tests claims that are linear in the slots of a session.
use crate::code::{self, Columns, Grouped, Table};
use crate::columns::{self, Keys, Verifier};
use crate::draws::mod_p;
use crate::error::{Abort, check};
use crate::pairs::{Digest, TAG, draw_p};
use crate::params::{COLUMNS, FREE, GAPS, LANE_BOUND, WIDTH};
use crate::ring;
use crate::session::{Session, WIPE, scaled};
use crate::store::{Loaded, Write};
use crate::zq::{self, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use zeroize::Zeroize;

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

/// Residues of a message: omega, the differences of two covers, and two openings.
const fn count(lanes: usize) -> usize {
    lanes + 2 * GAPS + 2 * FREE
}

/// Bytes of the message to one verifier, with its tag.
pub fn bytes(lanes: usize) -> usize {
    zq::bytes(count(lanes)) + 64 + TAG
}

/// A call whose messages have left.
pub struct Call {
    group: usize,
    /// The hash of vw, group and claims.
    context: Digest,
    /// For each lane, the rows of weights on the share and on the fresh rows from row first on.
    lasting: Vec<Grouped>,
    fresh: Vec<Table>,
    first: usize,
    /// For each lane, what the party adds to the sum of all omega, and t less its own part of the claims.
    own: Secret<Vec<Zq>>,
    class: Secret<Vec<Fp>>,
}

/// A call whose columns are tested.
pub struct Tested {
    sums: Secret<Vec<Zq>>,
    class: Secret<Vec<Fp>>,
    failed: Secret<[u64; 1]>,
}

#[cfg(feature = "lab")]
impl Tested {
    /// For tests: a call whose columns passed, with these sums and classes.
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
fn lanes(context: &Digest, claims: &[Claim], lanes: usize, n: usize) -> (Vec<Vec<Fp>>, Vec<Fp>, Vec<Zq>) {
    let mut s = Xof::labelled(b"glaze-lasting/lanes").with(context).finish();
    let (mut weights, mut values) = (vec![vec![Fp::ZERO; n]; lanes], vec![Fp::ZERO; lanes]);
    for l in 0..lanes {
        for i in 0..claims.len() {
            let (x, terms) = (draw_p(&mut s), &claims[i].terms);
            values[l] = values[l] + x * claims[i].value;
            for j in 0..terms.len() {
                weights[l][terms[j].0] = weights[l][terms[j].0] + x * terms[j].1;
            }
        }
    }
    let mut beta = Vec::with_capacity(lanes);
    for _ in 0..lanes {
        beta.push(Zq::draw(&mut s));
    }
    (weights, values, beta)
}

/// The matrix of the product with beta modulo X^l - X - 4, by columns: column m holds beta X^m.
fn powers(beta: &[Zq]) -> Vec<Vec<Zq>> {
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

/// Lane l of x + beta x', for a list that holds x and then x'.
fn joined(beta: &[Vec<Zq>], both: &[Zq], l: usize) -> Zq {
    let mut out = both[l];
    for m in 0..beta.len() {
        out += beta[m][l] * both[beta.len() + m];
    }
    out
}

/// xi and then xi', from the second hash on omega and the differences.
fn second(context: &Digest, prover: usize, verifier: usize, sent: &[Zq], lanes: usize) -> Vec<Zq> {
    let (mut x, mut bytes) = (Xof::labelled(b"glaze-lasting/second"), Vec::new());
    zq::pack(sent, &mut bytes);
    x.absorb_string(context);
    x.absorb_string(&[prover as u8, verifier as u8]);
    x.absorb_string(&bytes);
    let (mut s, mut out) = (x.finish(), Vec::with_capacity(2 * lanes));
    for _ in 0..2 * lanes {
        out.push(Zq::draw(&mut s));
    }
    out
}

/// The cover plus the lanes under these factors.
fn combined(cover: Columns, factors: &[Zq], lanes: &[Columns]) -> Columns {
    let mut out = cover;
    for l in 0..lanes.len() {
        out = scaled(factors[l], &lanes[l], &out);
    }
    out
}

/// What the hash in a message must cover: digit R less the keys, for both openings.
fn expected(verifier: &Verifier, covers: &Keys, xi: &[Zq], sent: &[Zq], keys: &[Columns]) -> [Columns; 2] {
    let (lanes, mut due) = (keys.len(), [[Zq::ZERO; COLUMNS]; 2]);
    for e in 0..2 {
        let (factors, at) = (&xi[lanes * e..lanes * (e + 1)], lanes + 2 * GAPS + FREE * e);
        let r = code::complete(&sent[at..at + FREE], zq::dot(factors, &sent[..lanes]));
        due[e] = verifier.expected(&r, &combined(covers.keys.row(e), factors, keys));
    }
    due
}

impl Call {
    /// For each lane, weight times the sum over lasting rows.
    fn over_lasting(&self, weight: Zq, table: &Table) -> Vec<Columns> {
        let mut out = code::dots(&self.lasting, table);
        for l in 0..out.len() {
            out[l] = scaled(weight, &out[l], &[Zq::ZERO; COLUMNS]);
        }
        out
    }

    /// The same with the sum over fresh rows.
    fn with_fresh(&self, mut sums: Vec<Columns>, table: &Table) -> Vec<Columns> {
        for l in 0..sums.len() {
            sums[l] = scaled(Zq::ONE, &code::dot(&self.fresh[l], table, self.first), &sums[l]);
        }
        sums
    }
}

impl Session {
    /// Whether a group is unspent.
    pub fn unspent(&self, group: usize) -> bool {
        group < self.plan.groups && self.spent >> group & 1 == 0
    }

    /// The call with its weights, the matrix of beta, and Lin of <a, lambda x> for each lane.
    fn call(&self, group: usize, context: Digest, claims: &[Claim]) -> (Call, Vec<Vec<Zq>>, Secret<Vec<Zq>>) {
        let (count, n, at) = (self.plan.lanes, self.slots.len(), self.plan.first(group));
        let (weights, values, beta) = lanes(&context, claims, count, n);
        let (beta, first, pads) = (powers(&beta), at / WIDTH, self.toward(self.pairs.place, group));
        let (own, class) = (Secret::new(Vec::with_capacity(count)), Secret::new(values));
        let mut call = Call { group, context, lasting: Vec::new(), fresh: Vec::new(), first, own, class };
        let mut keyed = Secret::new(Vec::with_capacity(count));
        for l in 0..count {
            let (phi, mut g) = (ring::functional(&weights[l]), Vec::with_capacity(n));
            for i in 0..n {
                g.push(Zq::from_i64(phi[i]));
            }
            keyed.push(zq::dot(&g, &self.keyed));
            call.own.push(joined(&beta, pads, l) + zq::dot(&g, &self.rest));
            call.class[l] = call.class[l] - Fp::dot(&weights[l], &self.slots);
            let mut back = self.vectors.adjoint(&g);
            for i in 0..back.len() {
                back[i] = -back[i];
            }
            call.lasting.push(code::encode_grouped(&back));
            let mut fresh = vec![Zq::ZERO; at % WIDTH + 2 * count];
            fresh[at % WIDTH + l] = Zq::ONE;
            for m in 0..count {
                fresh[at % WIDTH + count + m] = beta[m][l];
            }
            call.fresh.push(code::encode(&fresh));
        }
        (call, beta, keyed)
    }

    /// omega toward the member at this place, with room for the rest of the message.
    fn omega(&self, beta: &[Vec<Zq>], keyed: &[Zq], place: usize, group: usize) -> Vec<Zq> {
        let (held, mut sent) = (self.held(place, group), Vec::with_capacity(count(self.plan.lanes)));
        for l in 0..self.plan.lanes {
            sent.push(joined(beta, &held, l) - keyed[l]);
        }
        sent
    }

    /// Appends the message to partner k, which begins with omega, and erases the covers toward it.
    fn hand(
        &mut self,
        loaded: &Loaded,
        call: &Call,
        lasting: &[Columns],
        k: usize,
        mut sent: Vec<Zq>,
        out: &mut Vec<u8>,
    ) {
        let (other, lanes, group) = (self.others()[k], self.plan.lanes, call.group);
        let (partner, weight) = (self.pairs.set[other], self.weights[self.pairs.place]);
        for e in 0..2 {
            self.fresh[k].put_cover(self.plan.cover(group, e), Zq::ZERO, &mut sent);
        }
        ct::open_slice(&sent);
        let (xi, fresh) = (second(&call.context, self.pairs.party(), partner, &sent, lanes), &self.fresh[k]);
        let mut values = call.with_fresh(lasting.to_vec(), &fresh.values);
        let mut tags = call.over_lasting(weight, &loaded.toward(partner).0.tags);
        tags = call.with_fresh(tags, &fresh.tags);
        let mut sums = [[Zq::ZERO; COLUMNS]; 2];
        for e in 0..2 {
            let (place, factors) = (self.plan.cover(group, e), &xi[lanes * e..lanes * (e + 1)]);
            sent.extend_from_slice(&combined(fresh.values.row(place), factors, &values)[..FREE]);
            sums[e] = combined(fresh.tags.row(place), factors, &tags);
        }
        let mut message = Vec::with_capacity(bytes(lanes));
        zq::pack(&sent, &mut message);
        message.extend_from_slice(&columns::hash(&call.context, self.pairs.party(), partner, &sums));
        self.pairs.hand(other, STEP, &call.context, &message, out);
        values.zeroize();
        tags.zeroize();
        for e in 0..2 {
            self.fresh[k].values.erase(self.plan.cover(group, e));
            self.fresh[k].tags.erase(self.plan.cover(group, e));
        }
    }

    /// Spends the group, and gives the messages to the other members in rising order.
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
            let (call, beta, keyed) = self.call(group, context, claims);
            let (others, weight) = (self.others(), self.weights[self.pairs.place]);
            let (mut lasting, mut out) = (call.over_lasting(weight, &loaded.rows), Vec::new());
            for k in 0..others.len() {
                let sent = self.omega(&beta, &keyed, others[k], group);
                self.hand(loaded, &call, &lasting, k, sent, &mut out);
            }
            lasting.zeroize();
            ct::open_slice(&out);
            Ok((call, out))
        })
    }

    /// The keys on the two covers of a group, from partner k.
    fn covers(&self, loaded: &Loaded, k: usize, group: usize, differences: &[Zq]) -> Keys {
        let mut data = Secret::new(vec![Zq::ZERO; 2 * COLUMNS]);
        for e in 0..2 {
            let mut row = self.keys[k].keys.row(self.plan.cover(group, e));
            for c in 0..COLUMNS {
                data[2 * c + e] = row[c];
            }
            row.zeroize();
        }
        let mut keys = Keys { keys: Table { rows: 2, data } };
        for e in 0..2 {
            let verifier = loaded.toward(self.partners()[k]).1;
            verifier.take_cover(&mut keys, e, &differences[GAPS * e..GAPS * (e + 1)]);
        }
        keys
    }

    /// 0 just if both openings of partner k pass the column test.
    fn opened(&self, loaded: &Loaded, call: &Call, k: usize, sent: &[Zq], hash: &[u8]) -> u64 {
        let (other, lanes, own) = (self.others()[k], self.plan.lanes, self.pairs.party());
        let (partner, cut) = (self.pairs.set[other], lanes + 2 * GAPS);
        let verifier = loaded.toward(partner).1;
        let xi = second(&call.context, partner, own, &sent[..cut], lanes);
        let covers = self.covers(loaded, k, call.group, &sent[lanes..cut]);
        let mut keys = call.over_lasting(self.weights[other], &verifier.keys);
        keys = call.with_fresh(keys, &self.keys[k].keys);
        let due = expected(verifier, &covers, &xi, sent, &keys);
        let failed = columns::differ(&columns::hash(&call.context, partner, own, &due), hash);
        keys.zeroize();
        failed
    }

    /// Erases the keys on the covers of a group from partner k.
    fn forget(&mut self, k: usize, group: usize) {
        for e in 0..2 {
            self.keys[k].keys.erase(self.plan.cover(group, e));
        }
    }

    /// The messages of the other members in rising order: tags and ranges, then all column tests and the marks.
    pub fn test(
        &mut self,
        loaded: &mut Loaded,
        call: Call,
        messages: &[u8],
    ) -> Result<(Tested, Write), Abort> {
        ct::wiped!(WIPE, {
            self.admitted(loaded)?;
            let (lanes, partners) = (self.plan.lanes, self.partners());
            let messages = self.read(STEP, &call.context, messages, bytes(lanes), count(lanes))?;
            let (mut sums, mut any) = (Secret::new(call.own.to_vec()), Secret::new([0u64]));
            let mut failed = Secret::new(vec![0u64; partners.len()]);
            for k in 0..partners.len() {
                failed[k] = self.opened(loaded, &call, k, &messages[k].0, &messages[k].1);
                any[0] |= failed[k];
                for l in 0..lanes {
                    sums[l] += messages[k].0[l];
                }
                self.forget(k, call.group);
            }
            Ok((Tested { sums, class: call.class, failed: any }, loaded.mark(&partners, &failed)))
        })
    }

    /// Once the marks are written: the verdicts and K9.
    pub fn accept(&self, loaded: &Loaded, tested: Tested) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            self.passed(loaded, tested.failed[0])?;
            let (bound, mut over, mut off) = (LANE_BOUND.mul_u64(self.pairs.len() as u64 - 1), 0, 0);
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
