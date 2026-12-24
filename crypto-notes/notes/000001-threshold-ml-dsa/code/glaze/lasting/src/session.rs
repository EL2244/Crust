//! The steps of the lasting engine in one session: Upload, Project, the early test and Multiply. The caller runs the
//! channel and the tosses, and calls each step once and in order. A digest named before is the one on which the
//! senders made the messages of a reply.
use crate::code::{self, Columns, Grouped, Table};
use crate::columns::{self, Fresh, Keys};
use crate::draws::{Draws, near};
use crate::error::{Abort, check};
use crate::matrix::Matrix;
use crate::pairs::{Digest, Pairs, TAG};
use crate::params::{BETA_Z, COLUMNS, CUT, DEGREE, GAPS, LANE, MASKS, MOST_GROUPS, MOST_PARTIES, MOST_SLOTS};
use crate::params::{NOISE, OPENED, PRODUCT, PROJECTION, SAMPLE_BITS, WIDTH, Z_BITS, product_bits};
use crate::ring::{self, Vectors};
use crate::store::{Load, Loaded, Write};
use crate::zq::{self, Zq};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::Landed;
use moulin_mpc::engine::Data;
use moulin_mpc::ring::I192;
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::{Field, Route, Vector, read_into};
use zeroize::{Zeroize, Zeroizing};

/// Bytes of the stack that a step overwrites when it ends.
pub(crate) const WIPE: usize = 1 << 16;
/// The numbers of the steps in tags.
const UPLOAD: u8 = 1;
const EARLY: u8 = 5;
/// The stage after Multiply, and that of a session that has failed.
const READY: u8 = 8;
const ENDED: u8 = u8::MAX;

/// What a task fixes of a session.
#[derive(Clone)]
pub struct Plan {
    /// For each slot, whether its square opens. The count is a multiple of 256.
    pub opened: Vec<bool>,
    /// Groups of Check.
    pub groups: usize,
    /// Lanes of a group: 5, or 3 on tossed weights.
    pub lanes: usize,
}

impl Plan {
    /// Whether the plan keeps the caps.
    fn fits(&self) -> bool {
        let n = self.opened.len();
        let sized = n > 0 && n % DEGREE == 0 && n <= MOST_SLOTS;
        sized && self.groups <= MOST_GROUPS && (self.lanes == 3 || self.lanes == 5)
    }

    /// The first place of a group among the values of fresh rows.
    pub(crate) fn first(&self, group: usize) -> usize {
        MASKS + 2 * self.lanes * group
    }

    /// Fresh rows.
    pub(crate) fn rows(&self) -> usize {
        self.first(self.groups).div_ceil(WIDTH)
    }

    /// The place of cover e of a group in the stream of a leaf. The cover of the early test follows the rows.
    pub(crate) fn cover(&self, group: usize, e: usize) -> usize {
        self.rows() + 1 + 2 * group + e
    }

    /// The pads toward one member: that of the early test, and two lists for each group.
    fn pads(&self) -> usize {
        1 + 2 * self.lanes * self.groups
    }

    /// The hidden slots that return to this place.
    fn hidden(&self, place: usize, signers: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for slot in 0..self.opened.len() {
            if !self.opened[slot] && slot % signers == place {
                out.push(slot);
            }
        }
        out
    }
}

/// The steps that send fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Samples (summed) and differences (handed).
    Upload,
    /// z (summed).
    Project,
    /// The opening of the early test (handed).
    Early,
    /// The products.
    Multiply,
}

fn samples(plan: &Plan) -> Vector {
    Vector::integers(plan.opened.len(), SAMPLE_BITS)
}

fn products(plan: &Plan, signers: usize) -> Vector {
    let bits = product_bits(signers);
    Vector { count: plan.opened.len(), bits, modulus: 1 << bits }
}

fn handed(bytes: usize) -> Field {
    Field::new(Route::Handed, &[Vector::bytes(bytes + TAG)])
}

/// The fields of a step.
pub fn fields(step: Step, plan: &Plan, signers: usize) -> Vec<Field> {
    match step {
        Step::Upload => {
            vec![Field::new(Route::Summed, &[samples(plan)]), handed(zq::bytes(COLUMNS * plan.rows() + GAPS))]
        }
        Step::Project => vec![Field::new(Route::Summed, &[Vector::integers(MASKS, Z_BITS)])],
        Step::Early => vec![handed(zq::bytes(OPENED) + 64)],
        Step::Multiply => {
            let (mut held, mut hidden) = (Vec::with_capacity(signers), 0);
            for place in 0..signers {
                held.push(plan.hidden(place, signers).len());
                hidden += held[place];
            }
            vec![Field::products(products(plan, signers), plan.opened.len() - hidden, held)]
        }
    }
}

/// The coordinator's part of Multiply: the opened squares, and then the hidden slots of each place.
pub fn hand_out(plan: &Plan, signers: usize, sums: &[u64]) -> Vec<Vec<Fp>> {
    if sums.len() != plan.opened.len() {
        return Vec::new();
    }
    let (slots, mut out) = (ring::decode(sums, product_bits(signers)), vec![Vec::new(); signers + 1]);
    for slot in 0..slots.len() {
        out[if plan.opened[slot] { 0 } else { 1 + slot % signers }].push(slots[slot]);
    }
    out
}

/// a x + y, column by column.
pub(crate) fn scaled(a: Zq, x: &Columns, y: &Columns) -> Columns {
    let mut out = *y;
    for c in 0..COLUMNS {
        out[c] += a * x[c];
    }
    out
}

/// The residues of a handed message, and the bytes after them.
type Message = (Vec<Zq>, Vec<u8>);

/// The weights of the early test: chi, G^T chi, and the rows of weights on the share and on y.
struct Early {
    chi: Vec<Zq>,
    back: Vec<Zq>,
    lasting: [Grouped; 1],
    fresh: Table,
}

/// One session at a party. It is wiped when it is dropped.
pub struct Session {
    pub(crate) pairs: Pairs,
    pub(crate) plan: Plan,
    pub(crate) store: Digest,
    load: Load,
    sid: Digest,
    /// The digest after toss 2.
    tossed: Digest,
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
    squares: Secret<Vec<Fp>>,
    y: Secret<Vec<I192>>,
    /// The own z, and then z less it.
    z: Vec<i128>,
    matrix: Option<Matrix>,
    early: Option<Early>,
    /// The masks Y by group and lane, and the pads toward each member.
    masks: Secret<Vec<Zq>>,
    pads: Secret<Vec<Zq>>,
    /// By partner in rising order.
    pub(crate) fresh: Vec<Fresh>,
    pub(crate) keys: Vec<Keys>,
    /// The sum of the openings less the target, and whether a column test failed.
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

    /// The verdict of column tests, which opens only when no write is owed.
    pub(crate) fn passed(&self, loaded: &Loaded, failed: u64) -> Result<(), Abort> {
        let admitted = self.admitted(loaded);
        if matches!(admitted, Ok(()) | Err(Abort::Marked)) {
            check(Abort::Column, failed == 0)?;
        }
        admitted
    }

    /// The pads of a group toward the member at this place: zeta and then zeta'.
    pub(crate) fn toward(&self, place: usize, group: usize) -> &[Zq] {
        let at = self.plan.pads() * place + 1 + 2 * self.plan.lanes * group;
        &self.pads[at..at + 2 * self.plan.lanes]
    }

    /// The fresh values of a group toward the member at this place: Y + zeta and then zeta'.
    pub(crate) fn held(&self, place: usize, group: usize) -> Secret<Vec<Zq>> {
        let mut out = Secret::new(self.toward(place, group).to_vec());
        for l in 0..self.plan.lanes {
            out[l] += self.masks[self.plan.lanes * group + l];
        }
        out
    }

    /// Step 1, on the digest after the nonces.
    pub fn upload(
        loaded: &Loaded,
        pairs: Pairs,
        plan: Plan,
        sid: &Digest,
        digest: &Digest,
        draws: Draws,
    ) -> Result<(Session, Data), Abort> {
        ct::wiped!(WIPE, {
            let (signers, n) = (pairs.len(), plan.opened.len());
            let sized = loaded.store.threshold <= signers && signers <= MOST_PARTIES;
            check(Abort::Task, plan.fits() && sized && pairs.party() == loaded.store.party)?;
            loaded.admits(&loaded.load_name(), &pairs.set)?;
            let mut weights = Vec::with_capacity(signers);
            for place in 0..signers {
                weights.push(zq::lagrange(&pairs.set, place, 0));
            }
            let mut pads = Secret::new(vec![Zq::ZERO; signers * plan.pads()]);
            pairs.add_zero_q("glaze-lasting/toward", &[sid], &mut pads);
            let mut masks = Secret::new(Vec::with_capacity(plan.lanes * plan.groups));
            for group in 0..plan.groups {
                let g = draws.chain("g", group, LANE, plan.lanes);
                for l in 0..plan.lanes {
                    masks.push(Zq::from_big(near(g[l], Fp::ZERO)));
                }
            }
            let mut s = Session {
                vectors: Vectors::new(loaded.name(), sid, n / DEGREE, loaded.form().rank()),
                y: draws.chain("y", 0, PROJECTION, MASKS),
                store: *loaded.name(),
                load: loaded.load_name(),
                sid: *sid,
                tossed: [0; 64],
                stage: 1,
                draws: None,
                keyed: Secret::new(Vec::new()),
                rest: Secret::new(Vec::new()),
                ct: Vec::new(),
                phase: Secret::new(vec![0; n]),
                slots: Secret::new(Vec::new()),
                squares: Secret::new(Vec::new()),
                z: Vec::new(),
                matrix: None,
                early: None,
                fresh: Vec::with_capacity(signers),
                keys: Vec::with_capacity(signers),
                verdict: Secret::new([0; 2]),
                spent: 0,
                pairs,
                plan,
                weights,
                masks,
                pads,
            };
            let data = vec![s.sample(loaded, &draws), s.commit(loaded, digest)];
            s.draws = Some(draws);
            Ok((s, data))
        })
    }

    /// The samples without their low bits. It keeps <a, lambda x>, the phase and its slots.
    fn sample(&mut self, loaded: &Loaded, draws: &Draws) -> Vec<u8> {
        let (n, weight) = (self.plan.opened.len(), self.weights[self.pairs.place]);
        self.keyed = self.vectors.inner(&loaded.hat[..loaded.form().keyed()]);
        ring::backward(&mut self.keyed);
        for i in 0..n {
            self.keyed[i] = self.keyed[i] * weight;
        }
        let (mut padded, mut sent) = (Secret::new(self.keyed.to_vec()), vec![0u128; n]);
        self.pairs.add_zero_q("glaze-lasting/sample", &[&self.sid], &mut padded);
        for j in 0..n / DEGREE {
            let noise = draws.chain("nz", j, NOISE, DEGREE);
            for i in 0..DEGREE {
                let sa = (padded[DEGREE * j + i] + Zq::from_big(noise[i])).value();
                let res = ((sa.0[0] & ((1 << CUT) - 1)) as i64).wrapping_sub(1 << (CUT - 1));
                self.phase[DEGREE * j + i] = noise[i].low_i64().wrapping_sub(res);
                sent[DEGREE * j + i] = sa.shr(CUT).low_i128() as u128;
            }
        }
        self.slots = ring::slots(&self.phase);
        ct::open_slice(&sent);
        let mut out = Vec::new();
        samples(&self.plan).write_wide(&mut out, &sent);
        out
    }

    /// The differences of the fresh rows and of the cover of the early test, toward each partner.
    fn commit(&mut self, loaded: &Loaded, digest: &Digest) -> Vec<u8> {
        let (others, rows, mut out) = (self.others(), self.plan.rows(), Vec::new());
        for k in 0..others.len() {
            let (place, own) = (others[k], self.pairs.party());
            let mut values = Secret::new(Vec::with_capacity(WIDTH * rows));
            for r in 0..MASKS {
                values.push(Zq::from_big(self.y[r]));
            }
            for group in 0..self.plan.groups {
                values.extend_from_slice(&self.held(place, group));
            }
            let label = columns::session_label(&self.store, &self.sid, own, self.pairs.set[place]);
            let mut fresh =
                loaded.toward(self.pairs.set[place]).0.draw(&label, self.plan.cover(self.plan.groups, 0));
            let (mut differences, mut bytes) = (Vec::with_capacity(COLUMNS * rows + GAPS), Vec::new());
            fresh.put_rows(0, &code::encode(&values), &mut differences);
            fresh.put_cover(rows, self.pads[self.plan.pads() * place], &mut differences);
            zq::pack(&differences, &mut bytes);
            self.pairs.hand(place, UPLOAD, digest, &bytes, &mut out);
            self.fresh.push(fresh);
        }
        out
    }

    /// The shares of the slots.
    pub fn slots(&self) -> &[Fp] {
        &self.slots
    }

    /// The messages of all partners, if each tag holds, as count residues and the bytes after them. Message k starts
    /// at k times size.
    pub(crate) fn read(
        &self,
        step: u8,
        context: &Digest,
        bytes: &[u8],
        size: usize,
        count: usize,
    ) -> Result<Vec<Message>, Abort> {
        let (others, cut) = (self.others(), zq::bytes(count));
        check(Abort::Form, bytes.len() == size * others.len())?;
        let mut tagged = true;
        for k in 0..others.len() {
            if tagged {
                tagged = self.tagged(others[k], step, context, &bytes[size * k..size * (k + 1)]);
            }
        }
        check(Abort::Tag, tagged)?;
        let (mut out, mut fits) = (Vec::with_capacity(others.len()), true);
        for k in 0..others.len() {
            if fits {
                match zq::unpack(&bytes[size * k..size * k + cut], count) {
                    Some(values) => out.push((values, bytes[size * k + cut..size * (k + 1) - TAG].to_vec())),
                    None => fits = false,
                }
            }
        }
        check(Abort::Form, fits)?;
        Ok(out)
    }

    /// Whether the tag of a message from the member at this place holds.
    fn tagged(&self, place: usize, step: u8, context: &Digest, bytes: &[u8]) -> bool {
        self.pairs.handed(place, step, context, bytes).is_some()
    }

    /// The reply to step 1 from field at on: tags, ranges, the sum ct and the keys on fresh rows.
    pub fn uploaded(
        &mut self,
        loaded: &Loaded,
        before: &Digest,
        landed: &Landed,
        at: usize,
    ) -> Result<(), Abort> {
        ct::wiped!(WIPE, {
            self.turn(1)?;
            self.admitted(loaded)?;
            let (signers, rows) = (self.pairs.len() as u128, self.plan.rows());
            let sums = landed.forms(at)[0].read_wide(landed.common(at));
            let (half, mut fits) = (Zq::from_words(signers << (CUT - 1), 0), true);
            self.rest = Secret::new(Vec::with_capacity(sums.len()));
            for i in 0..sums.len() {
                fits &= sums[i] < signers << SAMPLE_BITS;
                self.ct.push(Zq::from_big(I192::from_i128(sums[i] as i128).shl(CUT)) + half);
                // The own ct less the own pad is <a, lambda x> plus the phase.
                self.rest.push(self.ct[i] - self.keyed[i] - Zq::from_i64(self.phase[i]));
            }
            check(Abort::Form, fits)?;
            let count = COLUMNS * rows + GAPS;
            let messages =
                self.read(UPLOAD, before, landed.private(at + 1), zq::bytes(count) + TAG, count)?;
            let partners = self.partners();
            for k in 0..partners.len() {
                let label = columns::session_label(&self.store, &self.sid, partners[k], self.pairs.party());
                let verifier = loaded.toward(partners[k]).1;
                let mut keys = verifier.draw(&label, self.plan.cover(self.plan.groups, 0));
                verifier.take_rows(&mut keys, 0, &messages[k].0[..COLUMNS * rows]);
                verifier.take_cover(&mut keys, rows, &messages[k].0[COLUMNS * rows..]);
                self.keys.push(keys);
            }
            self.stage = 2;
            Ok(())
        })
    }

    /// Step 3, on toss 1: K2 and z.
    pub fn project(&mut self, toss: &Coin) -> Result<Data, Abort> {
        self.project_on(Matrix::read(toss, self.plan.opened.len()))
    }

    fn project_on(&mut self, matrix: Matrix) -> Result<Data, Abort> {
        ct::wiped!(WIPE, {
            self.turn(2)?;
            check(Abort::Matrix, matrix.short())?;
            let (mut moved, mut over) = (matrix.times(&self.phase), 0);
            for r in 0..MASKS {
                moved[r] = moved[r].wrapping_add(self.y[r].low_i128()).wrapping_add(1 << (Z_BITS - 1));
                over |= ((moved[r] as u128) >> 64 >> (Z_BITS - 64)) as u64;
            }
            check(Abort::OwnProjection, over == 0)?;
            ct::open_slice(&moved);
            let (mut sent, mut out) = (Vec::with_capacity(MASKS), Vec::new());
            for r in 0..MASKS {
                sent.push(moved[r] as u128);
                self.z.push(moved[r] - (1 << (Z_BITS - 1)));
            }
            Vector::integers(MASKS, Z_BITS).write_wide(&mut out, &sent);
            (self.matrix, self.y, self.stage) = (Some(matrix), Secret::new(Vec::new()), 3);
            Ok(vec![out])
        })
    }

    /// The reply to step 3: K3.
    pub fn projected(&mut self, landed: &Landed, at: usize) -> Result<(), Abort> {
        self.turn(3)?;
        let (sums, signers) = (landed.forms(at)[0].read_wide(landed.common(at)), self.pairs.len());
        let mut length = I192::ZERO;
        for r in 0..MASKS {
            let z = sums[r] as i128 - ((signers as i128) << (Z_BITS - 1)) - self.z[r];
            self.z[r] = z;
            length = length.add(I192::from_i128(z).mul_i128(z));
        }
        check(Abort::Projection, BETA_Z.mul_u64(signers as u64 - 1).less(length) == 0)?;
        self.stage = 4;
        Ok(())
    }

    /// The weights that toss 2 gives.
    fn weigh(&mut self, toss: &Coin) -> Result<Early, Abort> {
        let seed = toss.stream(0, 0).bytes::<64>();
        let (mut s, mut chi) = (Xof::labelled(b"glaze-lasting/early").with(&seed).finish(), Vec::new());
        for _ in 0..MASKS {
            chi.push(Zq::draw(&mut s));
        }
        let back = self.matrix.take().ok_or(Abort::State)?.back(&chi);
        let mut weights = self.vectors.adjoint(&back);
        for i in 0..weights.len() {
            weights[i] = -weights[i];
        }
        Ok(Early { lasting: [code::encode_grouped(&weights)], fresh: code::encode(&chi), chi, back })
    }

    /// Step 5, on toss 2.
    pub fn early(&mut self, loaded: &Loaded, toss: &Coin, digest: &Digest) -> Result<Data, Abort> {
        ct::wiped!(WIPE, {
            self.turn(4)?;
            self.admitted(loaded)?;
            let (w, others, rows) = (self.weigh(toss)?, self.others(), self.plan.rows());
            let (weight, mut out) = (self.weights[self.pairs.place], Vec::new());
            let mut lasting = code::dots(&w.lasting, &loaded.rows);
            for k in 0..others.len() {
                let (fresh, partner) = (&self.fresh[k], self.pairs.set[others[k]]);
                let mut r = scaled(weight, &lasting[0], &code::dot(&w.fresh, &fresh.values, 0));
                r = scaled(Zq::ONE, &fresh.values.row(rows), &r);
                let over = Zeroizing::new(code::dots(&w.lasting, &loaded.toward(partner).0.tags));
                let mut tags = scaled(weight, &over[0], &code::dot(&w.fresh, &fresh.tags, 0));
                tags = scaled(Zq::ONE, &fresh.tags.row(rows), &tags);
                let mut message = Vec::with_capacity(zq::bytes(OPENED) + 64);
                zq::pack(&r[..OPENED], &mut message);
                message.extend_from_slice(&columns::hash(digest, self.pairs.party(), partner, &[tags]));
                self.pairs.hand(others[k], EARLY, digest, &message, &mut out);
                tags.zeroize();
            }
            lasting.zeroize();
            (self.early, self.tossed, self.stage) = (Some(w), *digest, 5);
            Ok(vec![out])
        })
    }

    /// The reply to step 5: tags and ranges, then all column tests and the marks.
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
            let messages =
                self.read(EARLY, before, landed.private(at), zq::bytes(OPENED) + 64 + TAG, OPENED)?;
            let (w, others, partners) =
                (self.early.take().ok_or(Abort::State)?, self.others(), self.partners());
            let mut failed = Secret::new(vec![0u64; partners.len()]);
            let mut off = self.pads[self.plan.pads() * self.pairs.place] + zq::dot(&w.back, &self.rest);
            for r in 0..MASKS {
                off -= w.chi[r] * Zq::from_i128(self.z[r]);
            }
            for k in 0..partners.len() {
                let (verifier, fresh) = (loaded.toward(partners[k]).1, &self.keys[k].keys);
                let over = Zeroizing::new(code::dots(&w.lasting, &verifier.keys));
                let mut keys = scaled(self.weights[others[k]], &over[0], &code::dot(&w.fresh, fresh, 0));
                keys = scaled(Zq::ONE, &fresh.row(self.plan.rows()), &keys);
                let mut due = [verifier.expected(&code::extend(&messages[k].0), &keys)];
                let hash = columns::hash(before, partners[k], self.pairs.party(), &due);
                failed[k] = columns::differ(&hash, &messages[k].1);
                self.verdict[1] |= failed[k];
                off += code::total(&messages[k].0);
                keys.zeroize();
                due.zeroize();
            }
            (self.verdict[0], self.stage) = (off.any(), 6);
            Ok(loaded.mark(&partners, &failed))
        })
    }

    /// The values at the roots of ds - ow, plus ct^2 at the least member.
    fn crossed(&self, loaded: &Loaded) -> Secret<Vec<Zq>> {
        let (n, weight) = (self.plan.opened.len(), self.weights[self.pairs.place]);
        let mut out = self.vectors.quadratic(&loaded.hat[loaded.form().keyed()..]);
        let (mut ct, mut keyed) = (self.ct.clone(), Secret::new(self.keyed.to_vec()));
        let mut phase = Secret::new(Vec::with_capacity(n));
        for i in 0..n {
            phase.push(Zq::from_i64(self.phase[i]));
        }
        ring::forward(&mut ct);
        ring::forward(&mut keyed);
        ring::forward(&mut phase);
        for i in 0..n {
            let first = if self.pairs.place == 0 { ct[i] } else { Zq::ZERO };
            out[i] = out[i] * weight + ct[i] * (first - keyed[i] - keyed[i]) - phase[i] * phase[i];
        }
        out
    }

    /// Step 6, once the marks are written: the verdicts, K4 and the products.
    pub fn multiply(&mut self, loaded: &Loaded) -> Result<Data, Abort> {
        ct::wiped!(WIPE, {
            self.turn(6)?;
            self.passed(loaded, self.verdict[1])?;
            check(Abort::Early, self.verdict[0] == 0)?;
            let (draws, form) =
                (self.draws.take().ok_or(Abort::State)?, products(&self.plan, self.pairs.len()));
            let mut x = self.crossed(loaded);
            ring::backward(&mut x);
            self.pairs.add_zero_q("glaze-lasting/product", &[&self.tossed], &mut x);
            let (mut sent, degree) = (Vec::with_capacity(x.len()), Fp::from_i64(DEGREE as i64));
            self.squares = Secret::new(Vec::with_capacity(x.len()));
            for j in 0..x.len() / DEGREE {
                let (mut w, mask) = (draws.uniform_p("hm", j, DEGREE), draws.chain("pm", j, PRODUCT, DEGREE));
                for i in 0..DEGREE {
                    let slot = DEGREE * j + i;
                    let hidden = if self.plan.opened[slot] { Fp::ZERO } else { w[i] * degree };
                    self.squares.push(-hidden);
                    w[i] = self.slots[slot] * self.slots[slot] + hidden;
                }
                let target = ring::from_slots(&w);
                for i in 0..DEGREE {
                    let pf = x[DEGREE * j + i] + Zq::from_big(near(mask[i], target[i]));
                    sent.push(ring::top_bits(pf, form.bits));
                }
            }
            ct::open_slice(&sent);
            let mut out = Vec::new();
            form.write_words(&mut out, &sent);
            (self.ct, self.phase, self.stage) = (Vec::new(), Secret::new(Vec::new()), 7);
            Ok(vec![out])
        })
    }

    /// The reply to step 6. It gives the opened squares in the order of the slots.
    pub fn multiplied(&mut self, landed: &Landed, at: usize) -> Result<Vec<Fp>, Abort> {
        ct::wiped!(1 << 12, {
            self.turn(7)?;
            let (hidden, mut values) =
                (self.plan.hidden(self.pairs.place, self.pairs.len()), Vec::<Fp>::new());
            read_into(landed.private(at), &mut values);
            for i in 0..hidden.len() {
                self.squares[hidden[i]] = self.squares[hidden[i]] + values[i];
            }
            self.stage = READY;
            Ok(landed.values(at))
        })
    }

    /// The shares of the squares. Those at opened slots are not read.
    pub fn squares(&self) -> &[Fp] {
        &self.squares
    }
}

#[cfg(feature = "lab")]
mod lab;
