//! The steps of the lasting engine in one session with levers: Upload, Project, the early test and Multiply. The caller
//! runs the channel and the toss, folds the sums of samples into the digest, and calls each step once and in order. A
//! digest named before is the one on which the senders made the messages of a reply. Names of tests and values (K2,
//! K4, ct) are those of section 6 of specs/glaze-lasting.md, and ds that of proofs/glaze-lasting-levers.md.
use crate::beside;
use crate::check::{joined, powers};
use crate::class::{Class, Constants};
use crate::draws::{Draws, mod_p, near};
use crate::error::{Abort, WipedVec, check};
use crate::inner::{self, Label, Part, Use, inner};
use crate::matrix::Matrix;
use crate::pairs::{Digest, Pairs, TAG};
use crate::params::{COLUMNS, DEGREE, ERROR, MOST_GROUPS, MOST_PARTIES, TOSSED, product_bits};
use crate::ring::{self, Vectors};
use crate::samples::{self, Counters, Table};
use crate::store::{Load, Loaded, Write};
use crate::zq::{self, FOLD, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::ntt;
use moulin_core::secret::Secret;
use moulin_mpc::channel::Landed;
use moulin_mpc::engine::Data;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::{Field, Route, Vector, len, read_long, write_long};
use zeroize::Zeroizing;

/// Bytes of the stack that a step overwrites when it ends.
pub(crate) const WIPE: usize = 1 << 16;
/// The numbers of the steps in tags.
const UPLOAD: u8 = 1;
const EARLY: u8 = 5;
/// Lanes of a group.
pub(crate) const LANES: usize = 5;
/// Lanes of the early test.
const CLAIMS: usize = 3;
/// Bits of Q.
const WIDTH: u32 = 132;
/// The stage after the reply to Multiply, and that of a session that has failed.
const READY: u8 = 8;
const ENDED: u8 = u8::MAX;

/// What a task fixes of a session.
#[derive(Clone)]
pub struct Plan {
    /// The class.
    pub class: Class,
    /// Samples of the engine, with 256 slots each.
    pub samples: usize,
    /// The pairs of samples that Multiply takes: all squares in order, and then the crosses, rising.
    pub products: Vec<[usize; 2]>,
    /// The first of the last samples.
    pub last: usize,
    /// Groups of Check.
    pub groups: usize,
}

impl Plan {
    /// Whether the plan keeps the caps and names no pair twice.
    fn fits(&self) -> bool {
        let (n, p) = (self.samples, &self.products);
        let mut fits = 0 < n && DEGREE * n <= self.class.constants().slots && self.last <= n;
        fits &= self.groups <= MOST_GROUPS && n <= p.len() && 2 * p.len() <= 5 * n;
        for e in 0..p.len() {
            fits &= if e < n { p[e] == [e, e] } else { p[e][0] < p[e][1] && p[e][1] < n };
            fits &= e <= n || p[e - 1] < p[e];
        }
        fits
    }

    fn rows(&self) -> usize {
        self.class.constants().rows
    }

    /// The first place of a group. The places toward one verifier hold y, zeta and zeta' of the early test, two
    /// masks, and then the values of the groups.
    pub(crate) fn first(&self, group: usize) -> usize {
        self.rows() + 2 * CLAIMS + TOSSED + 2 * LANES * group
    }

    /// Handed places toward one verifier.
    fn handed(&self) -> usize {
        self.first(self.groups) - self.rows()
    }

    /// The pads toward one member: two lists for the early test, and two for each group.
    fn pads(&self) -> usize {
        2 * CLAIMS + 2 * LANES * self.groups
    }

    /// Bits of a coefficient of a sample.
    fn bits(&self) -> u32 {
        WIDTH - self.class.constants().cut
    }
}

/// The steps that send fields of the channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// The samples of y (listed).
    Listed,
    /// z (summed).
    Project,
    /// The claims and the column test (handed).
    Early,
}

/// The fields of a step.
pub fn fields(step: Step, plan: &Plan) -> Vec<Field> {
    let c = plan.class.constants();
    let field = match step {
        Step::Listed => Field::new(Route::Listed, &[Vector::bytes(samples::bytes::<Zq>(c.rows))]),
        Step::Project => Field::new(Route::Summed, &[Vector::integers(c.rows, c.z_bits)]),
        Step::Early => Field::new(Route::Handed, &[Vector::bytes(zq::bytes(CLAIMS + TOSSED) + 64 + TAG)]),
    };
    vec![field]
}

/// So many elements with coefficients of so many bits.
fn elements(count: usize, bits: u32) -> Vector {
    Vector::integers(DEGREE * count, bits)
}

/// Bits of a number up to top.
fn width(top: usize) -> u32 {
    top.ilog2() + 1
}

/// How many of the numbers below count fall to this rank.
fn ranked(count: usize, signers: usize, rank: usize) -> usize {
    (count + signers - 1 - rank) / signers
}

/// cb.
fn carry_bits(signers: usize) -> u32 {
    product_bits(signers) - 43
}

/// The sums before the last samples, and those of the last samples.
fn sum_forms(plan: &Plan, signers: usize) -> [Vector; 2] {
    [elements(plan.last, plan.bits()), elements(plan.samples - plan.last, plan.bits() + width(signers - 1))]
}

fn quotient_form(plan: &Plan, signers: usize, rank: usize) -> Vector {
    elements(ranked(plan.last, signers, rank), width(signers - 1))
}

fn carry_form(plan: &Plan, signers: usize, rank: usize) -> Vector {
    elements(ranked(plan.products.len(), signers, rank), width(signers))
}

/// Bytes of the samples that a party sends.
pub fn sent_samples(plan: &Plan) -> usize {
    len(&[elements(plan.samples, plan.bits())])
}

/// Bytes of the sums of samples, which all parties get.
pub fn summed(plan: &Plan, signers: usize) -> usize {
    len(&sum_forms(plan, signers))
}

/// Bytes of the quotients for a rank.
pub fn quotients(plan: &Plan, signers: usize, rank: usize) -> usize {
    len(&[quotient_form(plan, signers, rank)])
}

/// Bytes of the top bits of the products that a party sends.
pub fn sent_bits(plan: &Plan, signers: usize) -> usize {
    len(&[elements(plan.products.len(), carry_bits(signers))])
}

/// Bytes of the carries for a rank.
pub fn carries(plan: &Plan, signers: usize, rank: usize) -> usize {
    len(&[carry_form(plan, signers, rank)])
}

/// Sums over the integers of lists of one form.
struct Adder {
    form: Vector,
    sums: Vec<u128>,
}

impl Adder {
    fn new(form: Vector) -> Adder {
        Adder { form, sums: vec![0; form.count] }
    }

    fn take(&mut self, bytes: &[u8]) -> bool {
        if bytes.len() != len(&[self.form]) {
            return false;
        }
        let values = read_long(self.form, bytes);
        for i in 0..values.len() {
            self.sums[i] += values[i];
        }
        true
    }
}

/// The elements of a list by rank, each rank's as one list of so many bits.
fn by_rank(values: &[u128], signers: usize, bits: u32) -> Vec<Vec<u8>> {
    let (mut held, mut out) = (vec![Vec::new(); signers], vec![Vec::new(); signers]);
    for e in 0..values.len() / DEGREE {
        held[e % signers].extend_from_slice(&values[DEGREE * e..DEGREE * (e + 1)]);
    }
    for rank in 0..signers {
        write_long(Vector::integers(held[rank].len(), bits), &mut out[rank], &held[rank]);
    }
    out
}

/// The coordinator's part of Upload.
pub struct Sums {
    adder: Adder,
    forms: [Vector; 2],
    signers: usize,
}

impl Sums {
    /// Empty sums.
    pub fn new(plan: &Plan, signers: usize) -> Sums {
        Sums {
            adder: Adder::new(elements(plan.samples, plan.bits())),
            forms: sum_forms(plan, signers),
            signers,
        }
    }

    /// Adds the samples of one party. A refusal changes nothing.
    pub fn take(&mut self, bytes: &[u8]) -> bool {
        self.adder.take(bytes)
    }

    /// The sums, and the quotients by rank.
    pub fn close(self) -> (Vec<u8>, Vec<Vec<u8>>) {
        let (mut sums, [cut, whole]) = (self.adder.sums, self.forms);
        let (mut quotients, mut common) = (Vec::with_capacity(cut.count), Vec::new());
        for i in 0..cut.count {
            quotients.push(sums[i] >> cut.bits);
            sums[i] &= (1 << cut.bits) - 1;
        }
        cut.write_wide(&mut common, &sums[..cut.count]);
        whole.write_wide(&mut common, &sums[cut.count..]);
        (common, by_rank(&quotients, self.signers, width(self.signers - 1)))
    }
}

/// The slots of Q times these carries.
fn carried(carries: &[u128]) -> Vec<Fp> {
    let mut words = Vec::with_capacity(carries.len());
    for i in 0..carries.len() {
        words.push(carries[i] as u64);
    }
    ring::carried(&words)
}

/// The coordinator's part of Multiply.
pub struct Carries {
    adder: Adder,
    signers: usize,
}

impl Carries {
    /// Empty sums.
    pub fn new(plan: &Plan, signers: usize) -> Carries {
        Carries { adder: Adder::new(elements(plan.products.len(), carry_bits(signers))), signers }
    }

    /// Adds the bits of one party. A refusal changes nothing.
    pub fn take(&mut self, bytes: &[u8]) -> bool {
        self.adder.take(bytes)
    }

    /// The slots of Q cy, product by product, and the carries by rank.
    pub fn close(self) -> (Vec<Fp>, Vec<Vec<u8>>) {
        let (mut carries, bits) = (self.adder.sums, self.adder.form.bits);
        for i in 0..carries.len() {
            carries[i] = (2 * carries[i] + self.signers as u128 + (1 << bits)) >> (bits + 1);
        }
        (carried(&carries), by_rank(&carries, self.signers, width(self.signers)))
    }
}

/// The residues of a handed message, their bytes, and the hash.
pub(crate) type Message = (Vec<Zq>, Vec<u8>, Vec<u8>);

/// The parts of a message less its tag, if its count residues lie below Q.
fn message(bytes: &[u8], count: usize) -> Option<Message> {
    let cut = bytes.len() - 64;
    Some((zq::unpack(&bytes[..cut], count)?, bytes[..cut].to_vec(), bytes[cut..].to_vec()))
}

/// The listed and the h handed samples of a partner with its counters, from its entry and its message less the tag.
fn opened(listed: &[u8], message: &[u8], rows: usize, h: usize) -> Option<(Vec<I192>, Counters)> {
    let cut = samples::bytes::<Zq>(h);
    let mut all = samples::unpack::<Zq>(listed, rows)?;
    all.append(&mut samples::unpack::<Zq>(&message[..cut], h)?);
    Some((all, Counters::read(&message[cut..], rows + h)?))
}

/// The context of a tag at Upload, which holds the listed samples of the sender.
pub fn upload_context(digest: &Digest, listed: &[u8]) -> Digest {
    let mut x = Xof::labelled(b"glaze-samples/upload");
    x.absorb_string(digest);
    x.absorb_string(listed);
    x.digest64()
}

/// The hash of a message on its sums.
pub(crate) fn hashed(
    context: &Digest,
    [prover, verifier]: [usize; 2],
    message: &[u8],
    sums: &[Zq],
) -> [u8; 64] {
    let mut bytes = Zeroizing::new(Vec::with_capacity(zq::bytes(sums.len()) + 32));
    zq::pack(sums, &mut bytes);
    samples::hash(context, prover, verifier, message, &bytes)
}

/// Pads of one kind: count of them toward each member, from place from on in its part of each places.
fn padded(pairs: &Pairs, label: &str, sid: &Digest, [each, from, count]: [usize; 3], pads: &mut [Zq]) {
    let mut zero = Secret::new(vec![Zq::ZERO; pairs.len() * count]);
    pairs.add_zero_q(label, &[sid], &mut zero);
    for x in 0..zero.len() {
        pads[each * (x / count) + from + x % count] = zero[x];
    }
}

/// The weights of the early test: by lane chi, G^T chi and the weights on the share, the matrix of beta, and the lanes
/// of the column test.
struct Early {
    chi: Vec<Vec<Zq>>,
    back: Vec<Vec<Zq>>,
    lasting: Vec<Vec<Zq>>,
    beta: Vec<Vec<Zq>>,
    lanes: Vec<Vec<Zq>>,
}

impl Early {
    /// Lane l of chi y + zeta + beta zeta', on values, joined tags or joined keys.
    fn fresh(&self, l: usize, places: &[Zq]) -> Zq {
        let rows = self.chi[l].len();
        zq::dot(&self.chi[l], &places[..rows]) + joined(&self.beta, &places[rows..], l)
    }

    /// The sum of claim l on joined tags or keys.
    fn claim(&self, l: usize, places: &[Zq], weight: Zq, lasting: &[Zq]) -> Zq {
        self.fresh(l, places) + weight * zq::dot(&self.lasting[l], lasting)
    }
}

/// Tags or keys on the places of one ordered pair: by column until the early test, and joined.
pub(crate) struct Macs {
    columns: Option<Table<Zq>>,
    pub(crate) joined: Secret<Vec<Zq>>,
}

impl Macs {
    fn new(columns: Table<Zq>) -> Macs {
        Macs { joined: samples::join_q(&columns), columns: Some(columns) }
    }
}

/// A session with what it sends at Upload.
pub type Uploaded = (Session, Vec<u8>, Vec<u8>, Vec<u8>);

/// One session at a party. It is wiped when it is dropped.
pub struct Session {
    pub(crate) pairs: Pairs,
    pub(crate) plan: Plan,
    load: Load,
    sid: Digest,
    /// The digest after step 3.
    weighed: Digest,
    stage: u8,
    draws: Option<Draws>,
    pub(crate) vectors: Vectors,
    /// The weights of the members, by place.
    pub(crate) weights: Vec<Zq>,
    /// The coefficients of <a, lambda x>, and those of ct less the own ct plus the own pad.
    pub(crate) keyed: Secret<Vec<Zq>>,
    pub(crate) rest: Secret<Vec<Zq>>,
    ct: Vec<Zq>,
    phase: Secret<Vec<i64>>,
    pub(crate) slots: Secret<Vec<Fp>>,
    /// ps, product by product.
    products: Secret<Vec<Fp>>,
    y: Secret<Vec<I192>>,
    /// The own z, and then z less it.
    z: Vec<i128>,
    matrix: Option<Matrix>,
    early: Option<Early>,
    /// The pads toward each member.
    pads: Secret<Vec<Zq>>,
    /// By partner in rising order: the values at the places toward it, the tags on them, and the keys on its places.
    pub(crate) held: Vec<Secret<Vec<Zq>>>,
    pub(crate) tags: WipedVec<Macs>,
    pub(crate) keys: WipedVec<Macs>,
    /// Whether K4 failed in a lane, and whether a digit test failed.
    verdict: Secret<[u64; 2]>,
    /// A bit for each spent group.
    pub(crate) spent: u64,
}

impl Session {
    /// The places of the other members.
    pub(crate) fn others(&self) -> Vec<usize> {
        let mut out = Vec::with_capacity(self.pairs.len());
        for place in 0..self.pairs.len() {
            if place != self.pairs.place {
                out.push(place);
            }
        }
        out
    }

    /// The numbers of the other members.
    pub(crate) fn partners(&self) -> Vec<usize> {
        let mut out = self.others();
        for k in 0..out.len() {
            out[k] = self.pairs.set[out[k]];
        }
        out
    }

    /// Opens a step. The session stays ended unless the step passes.
    fn turn(&mut self, stage: u8) -> Result<(), Abort> {
        let due = self.stage == stage;
        self.stage = ENDED;
        check(Abort::State, due)
    }

    /// Whether Multiply has returned.
    pub(crate) fn ready(&self) -> bool {
        self.stage == READY
    }

    /// The test of store and marks.
    pub(crate) fn admitted(&self, loaded: &Loaded) -> Result<(), Abort> {
        loaded.admits(&self.load, &self.pairs.set)
    }

    /// The verdict of digit tests, which opens only when no write is owed.
    pub(crate) fn passed(&self, loaded: &Loaded, failed: u64) -> Result<(), Abort> {
        let admitted = self.admitted(loaded);
        if matches!(admitted, Ok(()) | Err(Abort::Marked)) {
            check(Abort::Column, failed == 0)?;
        }
        admitted
    }

    /// The pads of a group toward the member at this place: zeta and then zeta'.
    pub(crate) fn toward(&self, place: usize, group: usize) -> &[Zq] {
        let at = self.plan.pads() * place + 2 * CLAIMS + 2 * LANES * group;
        &self.pads[at..at + 2 * LANES]
    }

    /// Erases values, tags and keys at these places, and the pads behind them.
    pub(crate) fn erase(&mut self, from: usize, to: usize) {
        for k in 0..self.held.len() {
            self.held[k][from..to].fill(Zq::ZERO);
            self.tags[k].joined[from..to].fill(Zq::ZERO);
            self.keys[k].joined[from..to].fill(Zq::ZERO);
        }
        let (each, groups) = (self.plan.pads(), self.plan.first(0) - 2 * CLAIMS);
        let first = if from == 0 { 0 } else { from - groups };
        for place in 0..self.pairs.len() {
            self.pads[each * place + first..each * place + to - groups].fill(Zq::ZERO);
        }
    }

    /// The label of the places of a prover.
    fn label(&self, loaded: &Loaded, prover: usize) -> Label {
        Label { setup: loaded.store.sid, prover, run: self.sid, using: Use::Upload }
    }

    pub(crate) fn constants(&self) -> Constants {
        self.plan.class.constants()
    }

    /// Step 1, on the digest after the nonces. It gives the listed samples, the samples of the engine, and one message
    /// for each partner in rising order, after its length.
    pub fn upload(
        loaded: &Loaded,
        pairs: Pairs,
        plan: Plan,
        sid: &Digest,
        digest: &Digest,
        draws: Draws,
    ) -> Result<Uploaded, Abort> {
        ct::wiped!(WIPE, {
            Ok(Session::begun(loaded, pairs, plan, sid, &draws)?.sent(loaded, digest, draws))
        })
    }

    /// The tests of step 1, and all values that the party commits to.
    fn begun(
        loaded: &Loaded,
        pairs: Pairs,
        plan: Plan,
        sid: &Digest,
        draws: &Draws,
    ) -> Result<Session, Abort> {
        let (signers, c) = (pairs.len(), plan.class.constants());
        let sized = loaded.store.threshold <= signers && signers <= MOST_PARTIES;
        check(Abort::Task, plan.fits() && sized && pairs.party() == loaded.store.party)?;
        loaded.admits(&loaded.load_name(), &pairs.set)?;
        let mut weights = Vec::with_capacity(signers);
        for place in 0..signers {
            weights.push(zq::lagrange(&pairs.set, place, 0));
        }
        let (mut pads, each) = (Secret::new(vec![Zq::ZERO; signers * plan.pads()]), plan.pads());
        padded(&pairs, "glaze-levers/early-first", sid, [each, 0, CLAIMS], &mut pads);
        padded(&pairs, "glaze-levers/early-second", sid, [each, CLAIMS, CLAIMS], &mut pads);
        padded(&pairs, "glaze-levers/toward", sid, [each, 2 * CLAIMS, each - 2 * CLAIMS], &mut pads);
        let mut s = Session {
            vectors: Vectors::new(loaded.name(), plan.class, sid, plan.samples, loaded.form().rank()),
            y: draws.chain("y", 0, c.projection, c.rows),
            load: loaded.load_name(),
            sid: *sid,
            weighed: [0; 64],
            stage: 1,
            draws: None,
            keyed: Secret::new(Vec::new()),
            rest: Secret::new(Vec::new()),
            ct: Vec::new(),
            phase: Secret::new(vec![0; DEGREE * plan.samples]),
            slots: Secret::new(Vec::new()),
            products: Secret::new(Vec::new()),
            z: Vec::new(),
            matrix: None,
            early: None,
            held: Vec::with_capacity(signers),
            tags: WipedVec::with_capacity(signers),
            keys: WipedVec::with_capacity(signers),
            verdict: Secret::new([0; 2]),
            spent: 0,
            pairs,
            plan,
            weights,
            pads,
        };
        s.hold(draws);
        Ok(s)
    }

    fn sent(mut self, loaded: &Loaded, digest: &Digest, draws: Draws) -> Uploaded {
        let (sampled, (listed, beside)) = (self.sample(loaded, &draws), self.commit(loaded, digest, &draws));
        self.draws = Some(draws);
        (self, listed, sampled, beside)
    }

    /// The samples without their low bits. It keeps <a, lambda x>, the phase and its slots.
    fn sample(&mut self, loaded: &Loaded, draws: &Draws) -> Vec<u8> {
        let (n, weight, c) = (self.phase.len(), self.weights[self.pairs.place], self.constants());
        self.keyed = self.vectors.inner(&loaded.hat[..loaded.form().keyed()]);
        ring::backward(&mut self.keyed);
        for i in 0..n {
            self.keyed[i] = self.keyed[i] * weight;
        }
        let (mut padded, mut sent) = (Secret::new(self.keyed.to_vec()), vec![0u128; n]);
        self.pairs.add_zero_q("glaze-lasting/sample", &[&self.sid], &mut padded);
        for j in 0..n / DEGREE {
            let noise = draws.chain("nz", j, c.noise, DEGREE);
            for i in 0..DEGREE {
                let sa = (padded[DEGREE * j + i] + Zq::from_big(noise[i])).value();
                let res = ((sa.0[0] & ((1 << c.cut) - 1)) as i64).wrapping_sub(1 << (c.cut - 1));
                self.phase[DEGREE * j + i] = noise[i].low_i64().wrapping_sub(res);
                sent[DEGREE * j + i] = sa.shr(c.cut).low_i128() as u128;
            }
        }
        self.slots = ring::slots(&self.phase);
        ct::open_slice(&sent);
        let mut out = Vec::new();
        elements(self.plan.samples, self.plan.bits()).write_wide(&mut out, &sent);
        out
    }

    /// The values at the places toward each partner.
    fn hold(&mut self, draws: &Draws) {
        let (others, mut masks) = (self.others(), Secret::new(vec![Zq::ZERO; LANES * self.plan.groups]));
        for group in 0..self.plan.groups {
            let g = draws.chain("g", group, self.constants().lane, LANES);
            for l in 0..LANES {
                masks[LANES * group + l] = Zq::from_big(near(g[l], Fp::ZERO));
            }
        }
        for k in 0..others.len() {
            let mut values = Secret::new(Vec::with_capacity(self.plan.first(self.plan.groups)));
            for r in 0..self.y.len() {
                values.push(Zq::from_big(self.y[r]));
            }
            values.extend_from_slice(&self.pads[self.plan.pads() * others[k]..][..2 * CLAIMS]);
            values.extend_from_slice(&draws.uniform_q("cm", self.pairs.set[others[k]], TOSSED));
            for group in 0..self.plan.groups {
                values.extend_from_slice(self.toward(others[k], group));
                for l in 0..LANES {
                    values[self.plan.first(group) + l] += masks[LANES * group + l];
                }
            }
            self.held.push(values);
        }
    }

    /// The listed samples, and toward each partner the handed samples and the counters on all its places.
    fn commit(&mut self, loaded: &Loaded, digest: &Digest, draws: &Draws) -> (Vec<u8>, Vec<u8>) {
        let (others, h, label) = (self.others(), self.plan.handed(), self.label(loaded, self.pairs.party()));
        let rows = self.plan.rows();
        let vectors = inner::Vectors::new(&label, loaded.form().own(), 0, rows + others.len() * h);
        let own = inner(&vectors, &[vectors.all()], &loaded.store.own);
        let noise = draws.chain("er", 0, ERROR, rows);
        let (first, mut listed) = (samples::commit(&own[..rows], &self.held[0][..rows], &noise), Vec::new());
        ct::open_slice(&first.samples);
        samples::pack::<Zq>(&first.samples, &mut listed);
        let (context, mut out) = (upload_context(digest, &listed), Vec::new());
        for k in 0..others.len() {
            let (partner, at) = (self.pairs.set[others[k]], rows + k * h);
            let noise = draws.chain("er", 1 + partner, ERROR, h);
            let sent = samples::commit(&own[at..at + h], &self.held[k][rows..], &noise);
            let mut rests = Secret::new(Vec::with_capacity(rows + h));
            rests.extend_from_slice(&first.rests);
            rests.extend_from_slice(&sent.rests);
            let (parts, long) = (
                [Part { first: 0, count: rows }, Part { first: at, count: h }],
                &loaded.toward(partner).0.long,
            );
            let (counters, tags) = samples::tags::<Zq>(long, &vectors, &parts, &rests, draws, "dt", partner);
            let (mut message, mut tagged) = (Vec::new(), Vec::new());
            ct::open_slice(&sent.samples);
            samples::pack::<Zq>(&sent.samples, &mut message);
            counters.write(&mut message);
            self.pairs.hand(others[k], UPLOAD, &context, &message, &mut tagged);
            beside::put(&tagged, &mut out);
            self.tags.push(Macs::new(tags));
        }
        ct::open_slice(&out);
        (listed, out)
    }

    /// The shares of the slots.
    pub fn slots(&self) -> &[Fp] {
        &self.slots
    }

    /// The messages of all partners, if each tag holds, with count residues and a hash each.
    pub(crate) fn read(
        &self,
        step: u8,
        context: &Digest,
        bytes: &[u8],
        count: usize,
    ) -> Result<Vec<Message>, Abort> {
        let (others, cut) = (self.others(), zq::bytes(count));
        let (size, mut tagged) = (cut + 64 + TAG, true);
        check(Abort::Form, bytes.len() == size * others.len())?;
        for k in 0..others.len() {
            tagged &= self.tagged(others[k], step, context, &bytes[size * k..size * (k + 1)]);
        }
        check(Abort::Tag, tagged)?;
        let (mut out, mut fits) = (Vec::with_capacity(others.len()), true);
        for k in 0..others.len() {
            match message(&bytes[size * k..size * k + cut + 64], count) {
                Some(read) => out.push(read),
                None => fits = false,
            }
        }
        check(Abort::Form, fits)?;
        Ok(out)
    }

    /// Whether the tag of a message from the member at this place holds.
    fn tagged(&self, place: usize, step: u8, context: &Digest, bytes: &[u8]) -> bool {
        self.pairs.handed(place, step, context, bytes).is_some()
    }

    /// The listed and handed samples of each partner with its counters, after all tags and then all ranges.
    fn received(
        &self,
        before: &Digest,
        landed: &Landed,
        at: usize,
        beside: &[u8],
    ) -> Result<Vec<(Vec<I192>, Counters)>, Abort> {
        let (others, h, rows) = (self.others(), self.plan.handed(), self.plan.rows());
        let (spans, cut) = (beside::spans(beside, others.len()).ok_or(Abort::Form)?, samples::bytes::<Zq>(h));
        let (mut long, mut tagged) = (true, true);
        for k in 0..others.len() {
            long &= spans[k].1 - spans[k].0 >= cut + TAG;
        }
        check(Abort::Form, long)?;
        for k in 0..others.len() {
            let context = upload_context(before, landed.entry(at, others[k]));
            tagged &= self.tagged(others[k], UPLOAD, &context, &beside[spans[k].0..spans[k].1]);
        }
        check(Abort::Tag, tagged)?;
        let (mut out, mut fits) = (Vec::with_capacity(others.len()), true);
        for k in 0..others.len() {
            match opened(landed.entry(at, others[k]), &beside[spans[k].0..spans[k].1 - TAG], rows, h) {
                Some(read) => out.push(read),
                None => fits = false,
            }
        }
        check(Abort::Form, fits)?;
        Ok(out)
    }

    /// The elements that the coordinator hands to the own rank, each below bound.
    fn own_rank(form: Vector, bytes: &[u8], bound: usize) -> Result<Vec<u128>, Abort> {
        check(Abort::Form, bytes.len() == len(&[form]))?;
        let (values, mut fits) = (read_long(form, bytes), true);
        for i in 0..values.len() {
            fits &= values[i] < bound as u128;
        }
        check(Abort::Form, fits)?;
        Ok(values)
    }

    /// The ranges of sums and quotients, the moved phase with its slots, and the sum ct.
    fn take_sums(&mut self, sums: &[u8], quotients: &[u8]) -> Result<(), Abort> {
        let (signers, rank, cut) = (self.pairs.len(), self.pairs.place, self.constants().cut);
        let forms = sum_forms(&self.plan, signers);
        check(Abort::Form, sums.len() == len(&forms))?;
        let (low, high) = sums.split_at(len(&forms[..1]));
        let (mut all, mut fits) = (forms[0].read_wide(low), true);
        all.append(&mut forms[1].read_wide(high));
        for i in 0..all.len() {
            fits &= all[i] < (signers as u128) << self.plan.bits();
        }
        check(Abort::Form, fits)?;
        let moves = Session::own_rank(quotient_form(&self.plan, signers, rank), quotients, signers)?;
        for x in 0..moves.len() {
            let at = DEGREE * (rank + signers * (x / DEGREE)) + x % DEGREE;
            self.phase[at] = self.phase[at].wrapping_sub(FOLD as i64 * moves[x] as i64);
        }
        self.slots = ring::slots(&self.phase);
        let half = Zq::from_words((signers as u128) << (cut - 1), 0);
        (self.rest, self.ct) = (Secret::new(Vec::with_capacity(all.len())), Vec::with_capacity(all.len()));
        for i in 0..all.len() {
            self.ct.push(Zq::from_big(I192::from_i128(all[i] as i128).shl(cut)) + half);
            // The own ct less the own pad is <a, lambda x> plus the phase.
            self.rest.push(self.ct[i] - self.keyed[i] - Zq::from_i64(self.phase[i]));
        }
        Ok(())
    }

    /// The reply to step 1: the listed samples in field at, the sums, the own quotients and the messages of the
    /// partners. It tests ranges and tags, and forms the keys.
    #[allow(clippy::too_many_arguments)]
    pub fn uploaded(
        &mut self,
        loaded: &Loaded,
        before: &Digest,
        landed: &Landed,
        at: usize,
        sums: &[u8],
        quotients: &[u8],
        beside: &[u8],
    ) -> Result<(), Abort> {
        ct::wiped!(WIPE, {
            self.turn(1)?;
            self.admitted(loaded)?;
            self.take_sums(sums, quotients)?;
            let (h, rows) = (self.plan.handed(), self.plan.rows());
            let (received, others) = (self.received(before, landed, at, beside)?, self.others());
            for k in 0..others.len() {
                let (prover, rank) = (self.pairs.set[others[k]], loaded.form().own());
                let slice = rows + h * (self.pairs.place - (self.pairs.place > others[k]) as usize);
                let (label, on) = (self.label(loaded, prover), loaded.toward(prover).1);
                let parts = [Part { first: 0, count: rows }, Part { first: slice, count: h }];
                let public = inner::Vectors::over(&label, rank, &parts);
                let keys = samples::keys::<Zq>(
                    &on.digits,
                    &on.long,
                    &public,
                    &parts,
                    &received[k].0,
                    &received[k].1,
                );
                self.keys.push(Macs::new(keys));
            }
            self.stage = 2;
            Ok(())
        })
    }

    /// Step 3, on 64 bytes of toss 1, or on the digest after Upload in a hashed class: K2 and z.
    pub fn project(&mut self, seed: &[u8; 64]) -> Result<Data, Abort> {
        self.project_on(Matrix::read(self.plan.class, seed, DEGREE * self.plan.samples))
    }

    fn project_on(&mut self, matrix: Matrix) -> Result<Data, Abort> {
        ct::wiped!(WIPE, {
            self.turn(2)?;
            check(Abort::Matrix, matrix.short())?;
            let (mut moved, mut over, bits) = (matrix.times(&self.phase), 0, self.constants().z_bits);
            for r in 0..moved.len() {
                moved[r] = moved[r].wrapping_add(self.y[r].low_i128()).wrapping_add(1 << (bits - 1));
                over |= ((moved[r] as u128) >> 64 >> (bits - 64)) as u64;
            }
            check(Abort::OwnProjection, over == 0)?;
            ct::open_slice(&moved);
            let (mut sent, mut out) = (Vec::with_capacity(moved.len()), Vec::new());
            for r in 0..moved.len() {
                sent.push(moved[r] as u128);
                self.z.push(moved[r] - (1 << (bits - 1)));
            }
            Vector::integers(sent.len(), bits).write_wide(&mut out, &sent);
            (self.matrix, self.y, self.stage) = (Some(matrix), Secret::new(Vec::new()), 3);
            Ok(vec![out])
        })
    }

    /// The reply to step 3: K3.
    pub fn projected(&mut self, landed: &Landed, at: usize) -> Result<(), Abort> {
        self.turn(3)?;
        let (sums, signers) = (landed.forms(at)[0].read_wide(landed.common(at)), self.pairs.len());
        let (mut length, c) = (I192::ZERO, self.constants());
        for r in 0..c.rows {
            let z = sums[r] as i128 - ((signers as i128) << (c.z_bits - 1)) - self.z[r];
            self.z[r] = z;
            length = length.add(I192::from_i128(z).mul_i128(z));
        }
        check(Abort::Projection, c.beta_z.mul_u64(signers as u64 - 1).less(length) == 0)?;
        self.stage = 4;
        Ok(())
    }

    /// The weights: chi and beta from the digest, and the lanes of the column test from toss 1.
    fn weigh(&mut self, toss: &[u8; 64], digest: &Digest) -> Result<Early, Abort> {
        let (matrix, rows) = (self.matrix.take().ok_or(Abort::State)?, self.plan.rows());
        let mut s = Xof::labelled(b"glaze-levers/early").with(digest).finish();
        let (mut chi, mut beta) = (vec![vec![Zq::ZERO; rows]; CLAIMS], [Zq::ZERO; CLAIMS]);
        let (mut back, mut lasting) = (Vec::with_capacity(CLAIMS), Vec::with_capacity(CLAIMS));
        for l in 0..CLAIMS {
            Zq::fill(&mut s, &mut chi[l]);
            back.push(matrix.back(&chi[l]));
            let mut weights = self.vectors.adjoint(&back[l]);
            for i in 0..weights.len() {
                weights[i] = -weights[i];
            }
            lasting.push(weights);
        }
        Zq::fill(&mut s, &mut beta);
        let mut s = Xof::labelled(b"glaze-levers/early-columns").with(toss).finish();
        let mut lanes = vec![vec![Zq::ZERO; self.plan.first(self.plan.groups)]; TOSSED];
        for l in 0..TOSSED {
            Zq::fill(&mut s, &mut lanes[l]);
            for m in 0..TOSSED {
                lanes[l][rows + 2 * CLAIMS + m] = if l == m { Zq::ONE } else { Zq::ZERO };
            }
        }
        Ok(Early { chi, back, lasting, beta: powers(&beta), lanes })
    }

    /// Step 5, on 64 bytes of toss 1 and the digest after step 3.
    pub fn early(&mut self, loaded: &Loaded, toss: &[u8; 64], digest: &Digest) -> Result<Data, Abort> {
        ct::wiped!(WIPE, {
            self.turn(4)?;
            self.admitted(loaded)?;
            let (w, others) = (self.weigh(toss, digest)?, self.others());
            let (weight, mut out) = (self.weights[self.pairs.place], Vec::new());
            let mut keyed = [Zq::ZERO; CLAIMS];
            for l in 0..CLAIMS {
                keyed[l] = zq::dot(&w.back[l], &self.keyed);
            }
            for k in 0..others.len() {
                let (partner, columns) = (self.pairs.set[others[k]], self.tags[k].columns.take());
                let mut sums = Secret::new(Vec::with_capacity(TOSSED * COLUMNS + CLAIMS));
                sums.extend_from_slice(&columns.ok_or(Abort::State)?.sums(&w.lanes));
                let mut sent = [Zq::ZERO; CLAIMS + TOSSED];
                for l in 0..CLAIMS {
                    sent[l] = w.fresh(l, &self.held[k]) - keyed[l];
                    sums.push(w.claim(l, &self.tags[k].joined, weight, &loaded.toward(partner).0.joined));
                }
                for l in 0..TOSSED {
                    sent[CLAIMS + l] = zq::dot(&w.lanes[l], &self.held[k]);
                }
                let mut message = Vec::with_capacity(zq::bytes(CLAIMS + TOSSED) + 64);
                zq::pack(&sent, &mut message);
                let hash = hashed(digest, [self.pairs.party(), partner], &message, &sums);
                message.extend_from_slice(&hash);
                self.pairs.hand(others[k], EARLY, digest, &message, &mut out);
            }
            ct::open_slice(&out);
            (self.early, self.weighed, self.stage) = (Some(w), *digest, 5);
            Ok(vec![out])
        })
    }

    /// The reply to step 5: tags and ranges, then all digit tests and the marks.
    pub fn test_early(
        &mut self,
        loaded: &mut Loaded,
        before: &Digest,
        landed: &Landed,
        at: usize,
    ) -> Result<Write, Abort> {
        ct::wiped!(WIPE, {
            self.turn(5)?;
            self.admitted(loaded)?;
            let messages = self.read(EARLY, before, landed.private(at), CLAIMS + TOSSED)?;
            let (w, others, partners) =
                (self.early.take().ok_or(Abort::State)?, self.others(), self.partners());
            let (mut failed, mut off) = (Secret::new(vec![0u64; partners.len()]), [Zq::ZERO; CLAIMS]);
            for l in 0..CLAIMS {
                let own = joined(&w.beta, &self.pads[self.plan.pads() * self.pairs.place..], l);
                off[l] = own + zq::dot(&w.back[l], &self.rest);
                for r in 0..self.z.len() {
                    off[l] -= w.chi[l][r] * Zq::from_i128(self.z[r]);
                }
            }
            for k in 0..partners.len() {
                let (on, (sent, bytes, hash)) = (loaded.toward(partners[k]).1, &messages[k]);
                let columns = self.keys[k].columns.take().ok_or(Abort::State)?;
                let mut due = Secret::new(Vec::with_capacity(TOSSED * COLUMNS + CLAIMS));
                due.extend_from_slice(&columns.expected(&w.lanes, &on.digits, &sent[CLAIMS..]));
                let digit = samples::digit_q(&on.digits);
                for l in 0..CLAIMS {
                    let keys = w.claim(l, &self.keys[k].joined, self.weights[others[k]], &on.joined);
                    due.push(keys - digit * sent[l]);
                    off[l] += sent[l];
                }
                failed[k] =
                    samples::differ(&hashed(before, [partners[k], self.pairs.party()], bytes, &due), hash);
                self.verdict[1] |= failed[k];
            }
            self.erase(0, self.plan.first(0));
            (self.verdict[0], self.stage) = (off[0].any() | off[1].any() | off[2].any(), 6);
            Ok(loaded.mark(&partners, &failed))
        })
    }

    /// The values at the roots of ds - ow for each product, plus the public term at the least member.
    fn crossed(&self, loaded: &Loaded) -> Secret<Vec<Zq>> {
        let (n, weight, pairs) = (self.phase.len(), self.weights[self.pairs.place], &self.plan.products);
        let mut out = self.vectors.bilinear(&loaded.hat[loaded.form().keyed()..], pairs);
        let (mut ct, mut keyed) = (self.ct.clone(), Secret::new(self.keyed.to_vec()));
        let mut phase = Secret::new(Vec::with_capacity(n));
        for i in 0..n {
            phase.push(Zq::from_i64(self.phase[i]));
        }
        ring::forward(&mut ct);
        ring::forward(&mut keyed);
        ring::forward(&mut phase);
        for x in 0..out.len() {
            let (a, b) =
                (DEGREE * pairs[x / DEGREE][0] + x % DEGREE, DEGREE * pairs[x / DEGREE][1] + x % DEGREE);
            let first = if self.pairs.place == 0 { ct[b] } else { Zq::ZERO };
            out[x] = out[x] * weight + ct[a] * (first - keyed[b]) - ct[b] * keyed[a] - phase[a] * phase[b];
        }
        out
    }

    /// Step 6, once the marks are written: the verdicts, K4 and the top bits of the products.
    pub fn multiply(&mut self, loaded: &Loaded) -> Result<Vec<u8>, Abort> {
        ct::wiped!(WIPE, {
            self.turn(6)?;
            self.passed(loaded, self.verdict[1])?;
            check(Abort::Early, self.verdict[0] == 0)?;
            let (draws, bits) = (self.draws.take().ok_or(Abort::State)?, carry_bits(self.pairs.len()));
            let mut x = self.crossed(loaded);
            ring::backward(&mut x);
            let (mut sent, mut kept) =
                (Vec::with_capacity(x.len()), Secret::new(Vec::with_capacity(x.len())));
            for e in 0..self.plan.products.len() {
                let own = &mut x[DEGREE * e..DEGREE * (e + 1)];
                self.pairs.add_zero_q(
                    "glaze-levers/product",
                    &[&(e as u16).to_le_bytes(), &self.weighed],
                    own,
                );
                let mask = draws.chain("pm", e, self.constants().product, DEGREE);
                for i in 0..DEGREE {
                    let whole = own[i] + Zq::from_big(mask[i]);
                    sent.push(ring::top(whole, bits));
                    kept.push(mod_p(whole.value().sub(mask[i])));
                }
            }
            ntt::forward_each(&mut kept);
            for x in 0..kept.len() {
                let ([a, b], slot) = (self.plan.products[x / DEGREE], x % DEGREE);
                kept[x] = kept[x] + self.slots[DEGREE * a + slot] * self.slots[DEGREE * b + slot];
            }
            ct::open_slice(&sent);
            let mut out = Vec::new();
            elements(self.plan.products.len(), bits).write_words(&mut out, &sent);
            (self.products, self.ct, self.phase, self.stage) = (kept, Vec::new(), Secret::new(Vec::new()), 7);
            Ok(out)
        })
    }

    /// The carries of the own rank, from the reply to step 6.
    pub fn multiplied(&mut self, carries: &[u8]) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            self.turn(7)?;
            let (signers, rank) = (self.pairs.len(), self.pairs.place);
            let off =
                carried(&Session::own_rank(carry_form(&self.plan, signers, rank), carries, signers + 1)?);
            for x in 0..off.len() {
                let at = DEGREE * (rank + signers * (x / DEGREE)) + x % DEGREE;
                self.products[at] = self.products[at] - off[x];
            }
            self.stage = READY;
            Ok(())
        })
    }

    /// The shares ps of the products. Before the reply to Multiply no carry is taken off.
    pub fn products(&self) -> &[Fp] {
        &self.products
    }

    /// Erases the shares ps, after their last use.
    pub(crate) fn erase_products(&mut self) {
        self.products.fill(Fp::ZERO);
    }
}

#[cfg(feature = "lab")]
mod lab;
