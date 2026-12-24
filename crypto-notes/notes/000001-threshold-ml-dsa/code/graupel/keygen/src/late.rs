//! Rounds 23 to 32 at a party: mask, upload, the checks K1 to K6, and the stored share.
use graupel::hash::Digest;
use graupel::key::{GroupKey, Held, KeyShare};
use graupel::mark::NAME;
use graupel::sharing;
use graupel::table::SEED;
use graupel::wire;
use graupel_fhe::opening::{LIMBS, PRIMES, Ring, Words};
use graupel_fhe::table::{Row, RowKind};
use graupel_reshare::hash::{record, reshare_coin_key, stored_pair_key};
use graupel_reshare::{NewStored, place_taken};
use moulin_core::field::{F3, Fp, P};
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, PAIR_KEY, Round, Wiped};
use moulin_mpc::check::MacCheck;
use moulin_mpc::coins::{Coins, Key};
use moulin_mpc::error::{Abort as Engine, due};
use moulin_mpc::hash::{Stream, hash, prf};
use moulin_mpc::labels::{self, Echo};
use moulin_mpc::mac::Rows;
use moulin_mpc::wire::{TAG, Vector, fits, len, read_into, write_values};
use zeroize::Zeroizing;

use crate::claims::{self, BARE_AT, ON_SHARES, Public, all_factors, all_sums, groups, weights_at};
use crate::draws::places::{
    A, BARE, BARE_GAMMA, BARE_M, BARE_M2, BARE_M3, BARE_N, DIGITS, GAMMA, GROUPS, MAIN, OK, OPENING,
    PROJECTION, S, SECRETS,
};
use crate::draws::{Masks, Streams, row_errors};
use crate::early::Checked;
use crate::error::{Abort, check};
use crate::ext;
use crate::hash::{form_weights, label, point};
use crate::layout::{LONG_MASKS, SMALL_ROWS};
use crate::parallel::spread;
use crate::projection::{self, ALL_GROUPS, Projection, gamma_near, groups_short, masks_short};
use crate::rounds::{
    CHECK_ECHOES, COIN, COMMIT, DIGIT_SUMS, LIST, MASK, OPEN, POINT, POINT_BYTES, PROJECT, UPLOAD, first,
    of_all, of_uploaders, streamed, travels,
};
use crate::upload::{
    self, adjust_digits, gamma_opened, gamma_share, joined, narrow, rows_in_order, t_part, widen, write_row,
};
use crate::{Committee, Share};

/// The forms of the long row: the two bits, the values of K2 and K3, and the digit sums.
const FORMS: usize = 2 + 2 * PROJECTION + DIGITS;
/// The limbs of the table that are written side by side.
const LIMBS_AT_ONCE: usize = 64;

/// What a party does after a reply.
pub enum Step {
    /// It sends this message and awaits the reply.
    Send(Vec<u8>),
    /// It sends nothing in this round and awaits the reply.
    Listen,
    /// It has passed all checks.
    Store(Box<Stored>),
}

/// What a party holds once it has passed all checks. The caller writes the table durably under its hash, and then calls
/// admit.
pub struct Stored {
    table: Vec<u8>,
    share: Share,
    tags: NewStored,
    t0: Vec<u8>,
}

impl Stored {
    /// The table's bytes.
    pub fn table(&self) -> &[u8] {
        &self.table
    }

    /// The table's hash.
    pub fn table_hash(&self) -> &Digest {
        let group = self.share.group();
        &group.table
    }

    /// Gives the share and its tags. standing holds the names of all records that stand at the host now, and the call
    /// refuses if one is for this committee and number. The caller lists them in one step with its write, so that no
    /// other write comes between. A refusal ends the run and erases share and tags.
    pub fn admit(self, standing: &[[u8; NAME]]) -> Result<Admitted, Abort> {
        let taken = place_taken(standing, self.share.committee(), self.share.party());
        check(Abort::Committee, !taken)?;
        Ok(Admitted { table: self.table, share: self.share, tags: self.tags, t0: self.t0 })
    }
}

/// What a party keeps. The caller writes the share and the sealed tags durably, as secrets, and only then sends
/// tags.sent(). The last reply goes to tags.finish, which gives the share its mark.
pub struct Admitted {
    /// The table's bytes.
    pub table: Vec<u8>,
    /// The share, with no mark yet.
    pub share: Share,
    /// The tags to send and those to expect.
    pub tags: NewStored,
    /// The low part of the t that the run tested, as FIPS 204 encodes it. It is public, and signing does not
    /// need it.
    pub t0: Vec<u8>,
}

/// The key of an uploader's errors.
struct ErrorKey(Secret<Vec<u8>>);

impl Streams for ErrorKey {
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Engine> {
        Ok(prf(&self.0, labels::DRAW, &[step, &number.to_le_bytes()]))
    }
}

/// Appends values below 2^63 in size.
fn add_narrowed(out: &mut Vec<i64>, values: &[i128]) {
    for i in 0..values.len() {
        out.push(values[i] as i64);
    }
}

/// An uploader's integers, until round 26 has left.
struct Own {
    secrets: Zeroizing<Vec<i64>>,
    /// One for each bare mask of the long row.
    bare: Zeroizing<Vec<i64>>,
    /// The errors, group after group.
    errors: Zeroizing<Vec<i16>>,
}

impl Own {
    /// Round 23, steps 1 and 2. Each value is below 2^48 in size.
    fn new(masks: Masks) -> Self {
        let gamma = Zeroizing::new(gamma_share(&masks.secrets[A], &masks.gamma_noise));
        let mut bare = Zeroizing::new(Vec::with_capacity(BARE));
        add_narrowed(&mut bare, &masks.projections);
        add_narrowed(&mut bare, &masks.m2);
        add_narrowed(&mut bare, &masks.m3);
        add_narrowed(&mut bare, &masks.digits);
        adjust_digits(&mut bare[BARE_N], &claims::claims());
        bare.extend_from_slice(&gamma);
        let mut secrets = Zeroizing::new(Vec::with_capacity(SECRETS));
        add_narrowed(&mut secrets, &masks.secrets);
        Self { secrets, bare, errors: Zeroizing::new(Vec::new()) }
    }

    /// The values that it deals: its mask on ok, and the joined digit masks of each claim on shares.
    fn dealt(&self, ring: &Ring) -> Words {
        let (mask, all) = (ring.residues(&ring.from_integers(&self.secrets[OK]), OPENING), claims::claims());
        let each = all[all.len() - 1].digits;
        let digits = &self.bare[BARE_N.end - ON_SHARES * each..BARE_N.end];
        let mut out = Zeroizing::new(Vec::with_capacity(LIMBS * POINT));
        for i in 0..LIMBS {
            out.extend_from_slice(&mask[i * OPENING..(i + 1) * OPENING]);
            for c in 0..ON_SHARES {
                out.push(joined(&digits[each * c..each * (c + 1)], PRIMES[i]));
            }
        }
        out
    }

    /// Draws the error of row r, and keeps it from place at on, if no earlier draw failed.
    fn add_error(
        &mut self,
        so_far: Result<(), Engine>,
        errors: &mut Vec<Zeroizing<Vec<i64>>>,
        key: &ErrorKey,
        r: usize,
        row: &Row,
        at: usize,
    ) -> Result<(), Engine> {
        so_far?;
        let error = row_errors(key, r, row.count, matches!(row.kind, RowKind::Seed))?;
        for i in 0..row.count {
            self.errors[at + i] = error[i] as i16;
        }
        errors.push(error);
        Ok(())
    }

    /// Round 26, step 1: the projections plus their masks, group after group.
    fn projected(&self, matrix: &Projection) -> Result<Vec<u8>, Abort> {
        let mut sums = Zeroizing::new(Vec::with_capacity(ALL_GROUPS * PROJECTION));
        sums.extend_from_slice(&Zeroizing::new(matrix.of_errors(&self.errors)));
        let tie = Zeroizing::new(projection::tie(&self.bare[BARE_GAMMA], &self.secrets[A]));
        sums.extend_from_slice(&Zeroizing::new(matrix.of_integers(&tie)));
        let Some(raised) = projection::masked(&sums, &self.bare[BARE_M]) else { return Err(Abort::OwnWidth) };
        let (field, mut message) = (due(of_uploaders(PROJECT))?, Vec::new());
        for b in 0..ALL_GROUPS {
            field.entry[b].write_words(&mut message, &raised[b * PROJECTION..(b + 1) * PROJECTION]);
        }
        Ok(message)
    }
}

/// The integer that a party takes from value k of the long row in round 23.
fn own_value(own: &Option<Own>, k: usize) -> i64 {
    match own {
        Some(own) if k < SECRETS => own.secrets[k],
        Some(own) if k >= BARE_AT => own.bare[k - BARE_AT],
        _ => 0,
    }
}

/// What mask k of the long row adds to become its value if it is bare, and 0 if it carries a value.
fn shift_of(shift: &[Fp], k: usize) -> Fp {
    if k < BARE_AT { Fp::ZERO } else { shift[k - BARE_AT] }
}

/// The uploaders' sums in these bytes plus the limb on the opened values.
fn added(form: Vector, sums: &[u8], limb: &[u32]) -> Vec<u64> {
    let mut values = form.read_words(sums);
    for i in 0..values.len() {
        let sum = (values[i] + limb[i] as u64) % form.modulus;
        values[i] = sum;
    }
    values
}

/// The bytes of one limb of the table. The job names its row, its first value there and its first byte in the reply.
fn limb_bytes(form: Vector, reply: &[u8], rows: &[Vec<u32>], job: [usize; 3]) -> Vec<u8> {
    let (sums, limb) = (&reply[job[2]..job[2] + form.len()], &rows[job[0]][job[1]..job[1] + form.count]);
    let mut bytes = Vec::with_capacity(form.len());
    wire::write(&mut bytes, &added(form, sums, limb), form.modulus);
    bytes
}

/// A job for each limb of each row, and the place of the first byte after them.
fn jobs(forms: &[Vector]) -> (Vec<[usize; 3]>, usize) {
    let (rows, mut jobs, mut at) = (rows_in_order(), Vec::new(), 0);
    for r in 0..rows.len() {
        for i in 0..rows[r].primes.len() {
            let bytes = forms[jobs.len()].len();
            jobs.push([r, i * rows[r].count, at]);
            at += bytes;
        }
    }
    (jobs, at)
}

/// Appends the limbs of these jobs to the table.
fn add_limbs(table: &mut Vec<u8>, forms: &[Vector], reply: &[u8], rows: &[Vec<u32>], jobs: &[[usize; 3]]) {
    let written = spread!(jobs.len(), |k| limb_bytes(forms[k], reply, rows, jobs[k]));
    for k in 0..written.len() {
        table.extend_from_slice(&written[k]);
    }
}

/// Adds a point that came as bytes, if no earlier one was refused. The trial block follows on overwritten stack.
fn add_point(so_far: Result<(), Engine>, ring: &Ring, sum: &mut [u32], bytes: &[u8]) -> Result<(), Engine> {
    ct::wiped!(1 << 13, {
        so_far?;
        match sharing::read(bytes, POINT) {
            Ok(point) => {
                ring.add(sum, &point);
                Ok(())
            }
            Err(_) => Err(Engine::Form),
        }
    })
}

/// Adds the part to the values from place at on.
fn add_from(values: &mut [Fp], at: usize, part: &[Fp]) {
    for k in 0..part.len() {
        values[at + k] = values[at + k] + part[k];
    }
}

/// Three values below P as each element.
fn elements(values: &[u64]) -> Vec<F3> {
    let mut out = Vec::with_capacity(values.len() / 3);
    for i in 0..values.len() / 3 {
        out.push(F3([
            Fp::reduce(values[3 * i]),
            Fp::reduce(values[3 * i + 1]),
            Fp::reduce(values[3 * i + 2]),
        ]));
    }
    out
}

/// The lists of round 29, party after party.
fn lists(landed: &Landed, parties: usize) -> Vec<u64> {
    let (forms, mut lists) = (&landed.field(1).entry, Vec::new());
    for place in 0..parties {
        let (entry, mut at) = (landed.entry(1, place), 0);
        for i in 0..forms.len() {
            lists.extend_from_slice(&forms[i].read_words(&entry[at..at + forms[i].len()]));
            at += forms[i].len();
        }
    }
    lists
}

/// The bytes of shares under the round's share of zero, which cancels among parties with one digest alone.
fn padded(channel: &Channel, round: usize, mut shares: Secret<Vec<Fp>>) -> Vec<u8> {
    let input = [(round as u16).to_le_bytes().to_vec(), channel.digest.to_vec()];
    channel.add_zero(label::LATE, &input, &mut shares);
    write_values(&shares)
}

/// A party from round 23 on.
pub struct Late {
    channel: Channel,
    coins: Coins,
    committee: Committee,
    lasting: Held<64>,
    /// The bound of the trial block, which only tests change or leave out.
    trial: Option<u64>,
    /// The round whose reply the party awaits.
    round: usize,
    rows: Option<(Rows, Rows)>,
    own: Option<Own>,
    /// The opened o, what each bare mask adds to become its value, and the returned forms.
    opened: Vec<i64>,
    shift: Vec<Fp>,
    forms: Vec<Fp>,
    public: Public,
    table_hash: Digest,
    /// The sum of the points dealt to this party.
    points: Words,
    projection: Option<Projection>,
    totals: Vec<u64>,
    check: MacCheck,
}

impl Late {
    /// Round 23.
    pub fn begin(
        checked: Checked,
        committee: Committee,
        lasting: Held<64>,
        trial: Option<u64>,
    ) -> Result<(Self, Step), Abort> {
        let (omega, table, t, projected) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let public = Public { sid: checked.channel.sid, omega, rho: [0; 32], table, t, projected };
        let own = match checked.masks {
            Some(masks) => Some(Own::new(masks)),
            None => None,
        };
        let mut late = Self {
            channel: checked.channel,
            coins: checked.coins,
            committee,
            lasting,
            trial,
            round: MASK,
            rows: Some(checked.rows),
            own,
            opened: Vec::new(),
            shift: Vec::new(),
            forms: Vec::new(),
            public,
            table_hash: [0; 64],
            points: Zeroizing::new(vec![0; LIMBS * POINT]),
            projection: None,
            totals: Vec::new(),
            check: MacCheck::idle(),
        };
        let (long, mut shares) = (&late.kept()?.0, Secret::new(Vec::with_capacity(LONG_MASKS + COIN)));
        for k in 0..LONG_MASKS {
            shares.push(long.value(0, k) - projection::signed(own_value(&late.own, k)));
        }
        shares.extend_from_slice(&late.coin_share(0)?);
        let step = late.send_values(shares, Vec::new())?;
        Ok((late, step))
    }

    fn sizes(&self) -> (usize, usize) {
        (self.committee.threshold as usize, self.committee.keys.len())
    }

    fn kept(&self) -> Result<&(Rows, Rows), Abort> {
        Ok(due(self.rows.as_ref())?)
    }

    fn matrix(&self) -> Result<&Projection, Abort> {
        Ok(due(self.projection.as_ref())?)
    }

    /// This party's share of coin number k from 0: the masks of four small rows.
    fn coin_share(&self, k: usize) -> Result<Secret<Vec<Fp>>, Abort> {
        let (small, mut out) = (&self.kept()?.1, Secret::new(Vec::with_capacity(COIN)));
        for i in COIN * k..COIN * (k + 1) {
            out.push(small.mask(i / 3, i % 3));
        }
        Ok(out)
    }

    /// This party's share of a public value, which the first party holds.
    fn constant(&self, x: Fp) -> Fp {
        if self.channel.place == 0 { x } else { Fp::ZERO }
    }

    /// This party's shares of all values of the long row, once the differences d have returned.
    fn values(&self) -> Result<Secret<Vec<Fp>>, Abort> {
        let (long, mut out) = (&self.kept()?.0, Secret::new(Vec::with_capacity(LONG_MASKS)));
        for k in 0..LONG_MASKS {
            out.push(long.value(0, k) + self.constant(shift_of(&self.shift, k)));
        }
        Ok(out)
    }

    fn send(&mut self, round: Round) -> Result<Step, Abort> {
        Ok(Step::Send(due(self.channel.send(round))?))
    }

    /// A round whose first field holds padded shares.
    fn send_values(&mut self, shares: Secret<Vec<Fp>>, mut more: Vec<Vec<u8>>) -> Result<Step, Abort> {
        let mut data = vec![padded(&self.channel, self.round, shares)];
        data.append(&mut more);
        self.send(Round::with_first(of_all(self.round), data))
    }

    /// C3 on a reply with uploads, which holds sums alone and this many private bytes. The digest takes in its common
    /// part. It gives the forms of the uploaders' sums.
    fn receive_uploads(&mut self, reply: &[u8], private: usize) -> Result<Vec<Vector>, Abort> {
        let (t, n) = self.sizes();
        let sums = due(of_uploaders(self.round))?.common_in(&first(t));
        let (mut common, fields) = (sums.clone(), of_all(self.round));
        for i in 0..fields.len() {
            common.extend_from_slice(&fields[i].common_in(&first(n)));
        }
        let cut = len(&common);
        check(Engine::Form.into(), reply.len() == cut + private && fits(&common, &reply[..cut]))?;
        self.channel.digest = hash(labels::VIEW, &[&self.channel.digest, &reply[..cut]]);
        Ok(sums)
    }

    /// Takes the reply to the round that waits.
    pub fn round(mut self, reply: &[u8]) -> Result<(Option<Wiped<Self>>, Step), Abort> {
        if self.round == UPLOAD || self.round == PROJECT {
            let upload = self.round == UPLOAD;
            if upload {
                self.assemble(reply)?
            } else {
                self.test_lengths(reply)?
            }
            self.round += 1;
            let step = self.send_values(self.coin_share(if upload { 1 } else { 2 })?, Vec::new())?;
            return Ok((Some(Wiped::new(self)), step));
        }
        let landed = self.channel.receive(reply)?;
        self.round += 1;
        let step = match self.round {
            UPLOAD => self.upload(landed)?,
            PROJECT => self.project(landed)?,
            DIGIT_SUMS => self.sum_digits(landed)?,
            LIST => self.list(landed)?,
            COMMIT => self.commit(landed)?,
            OPEN => {
                let round = self.check.open(landed, &[]);
                self.send(round)?
            }
            _ => return Ok((None, self.store(landed)?)),
        };
        Ok((Some(Wiped::new(self)), step))
    }

    /// The place of the other of two parties, of which this party is one.
    fn other(&self, from: usize, to: usize) -> usize {
        if from == self.channel.place { to } else { from }
    }

    /// The point that this party and another share as a stream, or the pad on a point that travels.
    fn stream(&self, label: &[u8], from: usize, to: usize) -> Words {
        let (channel, other) = (&self.channel, self.other(from, to));
        point(label, channel.key(other), &channel.sid, from + 1, to + 1, &channel.digest, POINT)
    }

    /// Round 23, steps 4 and 5. It gives the table's seed.
    fn take_opened(&mut self, landed: Landed) -> Result<[u8; SEED], Abort> {
        let values: Vec<Fp> = landed.values(0);
        self.forms = values[SECRETS..BARE_AT].to_vec();
        check(Abort::KeyRefused, self.forms[0] == Fp::ONE && self.forms[1] == Fp::ONE)?;
        for k in 0..SECRETS {
            self.opened.push(values[k].centred());
        }
        for k in BARE_AT..LONG_MASKS {
            self.shift.push(-values[k]);
        }
        let gamma = gamma_opened(&self.opened[A]);
        for k in 0..GAMMA {
            self.shift[BARE_GAMMA.start + k] = self.shift[BARE_GAMMA.start + k] + Fp::from_i64(gamma[k]);
        }
        self.public.omega = values[LONG_MASKS..].to_vec();
        let mut coin = [0; COIN];
        for k in 0..COIN {
            coin[k] = self.public.omega[k].value();
        }
        let (rho, seed) = upload::seeds(&coin, P);
        self.public.rho = rho;
        self.public.table = seed.to_vec();
        Ok(seed)
    }

    /// Adds the point from this uploader if it is a stream, and takes its pad away if it travels.
    fn take_stream(&mut self, ring: &Ring, from: usize) {
        let ((t, n), me) = (self.sizes(), self.channel.place);
        if streamed(from, me, t, n) {
            let point = self.stream(label::POINT, from, me);
            ring.add(&mut self.points, &point);
        } else if travels(from, me, t, n) {
            let pad = self.stream(label::ENCRYPT, from, me);
            ring.subtract(&mut self.points, &pad);
        }
    }

    /// Round 24. Streams and pads read the digest after round 23, so each party also adds up now what it can of the
    /// points dealt to it: the streams, less the pads of those that travel.
    fn upload(&mut self, landed: Landed) -> Result<Step, Abort> {
        let (seed, ring) = (self.take_opened(landed)?, Ring::new());
        for from in 0..self.sizes().0 {
            self.take_stream(&ring, from);
        }
        let Some(mut own) = self.own.take() else { return Ok(Step::Listen) };
        let mut message = self.own_rows(&mut own, &seed)?;
        self.deal(&ring, &own, &mut message);
        self.own = Some(own);
        ct::open_slice(&message);
        Ok(Step::Send(message))
    }

    /// Round 24, step 1: the rows on this uploader's masks and errors, and its part of t.
    fn own_rows(&mut self, own: &mut Own, seed: &[u8; SEED]) -> Result<Vec<u8>, Abort> {
        let (mut streams, mut key) = (self.coins.dither(0, &self.channel.digest)?, Secret::new(vec![0; 64]));
        streams[0].fill(&mut key);
        self.coins.erase(Key::Dither);
        let (key, rows, groups, mut errors, mut done) =
            (ErrorKey(key), rows_in_order(), groups(), Vec::new(), Ok(()));
        own.errors = Zeroizing::new(vec![0; GROUPS * MAIN]);
        for r in 0..rows.len() {
            let at = groups[r][0] * MAIN + groups[r][1] * OPENING;
            done = own.add_error(done, &mut errors, &key, r, &rows[r], at);
        }
        done?;
        assert!(errors.len() == rows.len());
        let formed = upload::rows(&own.secrets, &own.bare[BARE_GAMMA], seed, &errors);
        let (t, n) = self.sizes();
        let mut message = Vec::with_capacity(len(&due(of_uploaders(UPLOAD))?.entry) + POINT_BYTES * (n - t));
        for r in 0..rows.len() {
            write_row(&mut message, &rows[r], &formed[r]);
        }
        wire::write(&mut message, &widen(&t_part(&self.public.rho, &own.secrets[S])), graupel::fips::Q);
        Ok(message)
    }

    /// Lists the point of the party at place to with its stream, if it has one from this uploader.
    fn add_stream(&self, to: usize, points: &mut Vec<u8>, values: &mut Vec<Words>) {
        let ((t, n), me) = (self.sizes(), self.channel.place);
        if streamed(me, to, t, n) {
            points.push(to as u8 + 1);
            values.push(self.stream(label::POINT, me, to));
        }
    }

    /// Appends the point of the party at place to under its pad, if it travels.
    fn send_point(&self, ring: &Ring, to: usize, points: &[u8], values: &[Words], message: &mut Vec<u8>) {
        let ((t, n), me) = (self.sizes(), self.channel.place);
        if travels(me, to, t, n) {
            let mut point = ring.combine(values, &weights_at(points, to + 1));
            ring.add(&mut point, &self.stream(label::ENCRYPT, me, to));
            message.extend_from_slice(&sharing::write(&point));
        }
    }

    /// The points that fix this uploader's polynomial, with its values there: 0, and those of the T - 1 streams.
    fn nodes(&self, at_zero: Words) -> (Vec<u8>, Vec<Words>) {
        let (mut points, mut values) = (vec![0], vec![at_zero]);
        for to in 0..self.sizes().1 {
            self.add_stream(to, &mut points, &mut values);
        }
        (points, values)
    }

    /// Appends all points that travel.
    fn send_points(&self, ring: &Ring, points: &[u8], values: &[Words], message: &mut Vec<u8>) {
        for to in 0..self.sizes().1 {
            self.send_point(ring, to, points, values, message);
        }
    }

    /// Round 24, step 2.
    fn deal(&mut self, ring: &Ring, own: &Own, message: &mut Vec<u8>) {
        let (points, values) = self.nodes(own.dealt(ring));
        self.send_points(ring, &points, &values, message);
        let kept = ring.combine(&values, &weights_at(&points, self.channel.place + 1));
        ring.add(&mut self.points, &kept);
    }

    /// The count of points that travel to this party.
    fn coming(&self) -> usize {
        let ((t, n), me, mut count) = (self.sizes(), self.channel.place, 0);
        for from in 0..t {
            count += travels(from, me, t, n) as usize;
        }
        count
    }

    /// Round 24, step 3: the rows and t on the opened values, plus the uploaders' sums.
    fn add_rows(&mut self, forms: &[Vector], reply: &[u8]) {
        let mut seed = [0; SEED];
        seed.copy_from_slice(&self.public.table[..SEED]);
        let rows = upload::rows(&self.opened, &gamma_opened(&self.opened[A]), &seed, &[]);
        let ((jobs, at), t_own) = (jobs(forms), t_part(&self.public.rho, &self.opened[S]));
        let last = forms[jobs.len()];
        self.public.t = narrow(&added(last, &reply[at..at + last.len()], &t_own));
        self.public.table.reserve(len(forms));
        for some in 0..jobs.len().div_ceil(LIMBS_AT_ONCE) {
            let (from, most) = (LIMBS_AT_ONCE * some, LIMBS_AT_ONCE * (some + 1));
            let to = if most < jobs.len() { most } else { jobs.len() };
            add_limbs(&mut self.public.table, &forms[from..to], reply, &rows, &jobs[from..to]);
        }
    }

    /// Round 24, steps 3 to 5.
    fn assemble(&mut self, reply: &[u8]) -> Result<(), Abort> {
        let (coming, ring, mut done) = (self.coming(), Ring::new(), Ok(()));
        let forms = self.receive_uploads(reply, POINT_BYTES * coming)?;
        let private = &reply[reply.len() - POINT_BYTES * coming..];
        for k in 0..coming {
            done = add_point(done, &ring, &mut self.points, &private[POINT_BYTES * k..POINT_BYTES * (k + 1)]);
        }
        done?;
        self.add_rows(&forms, reply);
        self.table_hash = match self.trial {
            Some(most) => match upload::trial_block(&self.public.table, most) {
                Ok(hash) => hash,
                Err(abort) => return Err(Abort::Table(abort)),
            },
            None => ext::table_hash(&self.public.table),
        };
        Ok(())
    }

    /// This party's shares of u = Gamma - round(w) a - (116,906, 0, ..., 0).
    fn distance(&self, values: &[Fp]) -> Secret<Vec<Fp>> {
        let mut u = Secret::new(Vec::with_capacity(GAMMA));
        for k in 0..GAMMA {
            u.push(
                values[BARE_AT + BARE_GAMMA.start + k] - projection::rounded_weight(k) * values[A.start + k],
            );
        }
        u[0] = u[0] - self.constant(projection::centre());
        u
    }

    /// Round 26, steps 1 and 2. An uploader then erases its integers.
    fn project(&mut self, landed: Landed) -> Result<Step, Abort> {
        self.public.omega.extend_from_slice(&landed.values::<Fp>(0));
        let matrix = Projection::new(&self.public.sid, self.public.coin(1));
        let mut message = match self.own.take() {
            Some(own) => own.projected(&matrix)?,
            None => Vec::new(),
        };
        let values = self.values()?;
        let mut shares = Secret::new(matrix.of_values(&values[BARE_AT + BARE_M.start..BARE_AT + BARE_M.end]));
        shares.extend_from_slice(&Secret::new(matrix.of_values(&self.distance(&values))));
        for k in 0..2 * PROJECTION {
            shares[k] = shares[k] + values[BARE_AT + BARE_M2.start + k];
        }
        message.extend_from_slice(&padded(&self.channel, self.round, shares));
        self.projection = Some(matrix);
        ct::open_slice(&message);
        Ok(Step::Send(message))
    }

    /// Round 26, step 3: K1 to K3.
    fn test_lengths(&mut self, reply: &[u8]) -> Result<(), Abort> {
        let (forms, t, mut at) = (self.receive_uploads(reply, 0)?, self.sizes().0, 0);
        for b in 0..ALL_GROUPS {
            let raise = (t as i128) << (projection::width(b) - 1);
            let sums = forms[b].read_words(&reply[at..at + forms[b].len()]);
            for k in 0..sums.len() {
                self.public.projected.push(sums[k] as i128 - raise);
            }
            at += forms[b].len();
        }
        let tie = projection::tie(&gamma_opened(&self.opened[A]), &self.opened[A]);
        let tie = self.matrix()?.of_integers(&tie);
        for k in 0..PROJECTION {
            self.public.projected[GROUPS * PROJECTION + k] += tie[k];
        }
        read_into(&reply[at..], &mut self.forms);
        check(Abort::LongErrors, groups_short(&self.public.projected, t))?;
        check(Abort::LongMasks, masks_short(&self.forms[2..2 + PROJECTION], t))?;
        check(Abort::FarGamma, gamma_near(&self.forms[2 + PROJECTION..], t))
    }

    /// Round 28.
    fn sum_digits(&mut self, landed: Landed) -> Result<Step, Abort> {
        self.public.omega.extend_from_slice(&landed.values::<Fp>(0));
        let values = self.values()?;
        let masks = &values[BARE_AT + BARE_N.start..BARE_AT + BARE_N.end];
        let (mut shares, mut at) = (Secret::new(masks.to_vec()), 0);
        let parts = all_sums(&self.public, self.matrix()?, &values);
        for j in 0..parts.len() {
            add_from(&mut shares, at, &parts[j].0);
            at += parts[j].0.len();
            self.totals.extend_from_slice(&parts[j].1);
        }
        self.send_values(shares, Vec::new())
    }

    /// K4, and round 29.
    fn list(&mut self, landed: Landed) -> Result<Step, Abort> {
        let sums = landed.values::<Fp>(0);
        check(Abort::FalseClaim, claims::digit_sums_hold(&sums, &self.totals, self.sizes().0))?;
        self.forms.extend_from_slice(&sums);
        let listed = claims::listed(&self.public.sid, self.public.coin(2), &self.points);
        let (fields, each, mut list) = (of_all(LIST), ON_SHARES / LIMBS, Vec::new());
        for i in 0..LIMBS {
            fields[1].entry[i].write_words(&mut list, &listed[each * i..each * (i + 1)]);
        }
        self.send_values(self.coin_share(3)?, vec![list])
    }

    /// The factor of each mask of the long row in the weighted sum of the forms, and the sum's own constant.
    fn factors(&self, weights: &[F3]) -> Result<(Vec<F3>, F3), Abort> {
        let (mut factors, matrix) = (vec![F3::ZERO; LONG_MASKS], self.matrix()?);
        let (lengths, digits) = (&weights[2..2 + 2 * PROJECTION], &weights[2 + 2 * PROJECTION..]);
        let on_m = matrix.transposed_wide(&lengths[..PROJECTION], BARE_M.end - BARE_M.start);
        let on_u = matrix.transposed_wide(&lengths[PROJECTION..], GAMMA);
        factors[SECRETS..BARE_AT].copy_from_slice(&weights[..2]);
        factors[BARE_AT + BARE_M.start..BARE_AT + BARE_M.end].copy_from_slice(&on_m);
        factors[BARE_AT + BARE_M2.start..BARE_AT + BARE_M3.end].copy_from_slice(lengths);
        factors[BARE_AT + BARE_N.start..BARE_AT + BARE_N.end].copy_from_slice(digits);
        factors[BARE_AT + BARE_GAMMA.start..BARE_AT + BARE_GAMMA.end].copy_from_slice(&on_u);
        for k in 0..GAMMA {
            factors[A.start + k] = on_u[k].scale(-projection::rounded_weight(k));
        }
        let parts = all_factors(&self.public, matrix, digits);
        for j in 0..parts.len() {
            for k in 0..LONG_MASKS {
                factors[k] = factors[k] + parts[j][k];
            }
        }
        let mut constant = on_u[0].scale(-projection::centre());
        for k in 0..BARE {
            constant = constant + factors[BARE_AT + k].scale(self.shift[k]);
        }
        Ok((factors, constant))
    }

    /// K5, and round 30.
    fn commit(&mut self, landed: Landed) -> Result<Step, Abort> {
        let ((t, n), sid, sums) = (self.sizes(), self.public.sid, &self.forms[FORMS - DIGITS..]);
        let fit =
            claims::shares_fit(&sid, self.public.coin(2), sums, &self.opened[OK], &lists(&landed, n), t);
        check(Abort::FalseShares, fit)?;
        self.public.omega.extend_from_slice(&landed.values::<Fp>(0));
        let weights = elements(&form_weights(&sid, self.public.coin(3), 3 * FORMS));
        let ((factors, constant), mut value) = (self.factors(&weights)?, F3::ZERO);
        for i in 0..FORMS {
            value = value + weights[i].scale(self.forms[i]);
        }
        let (long, small) = due(self.rows.take())?;
        let sets = vec![
            (long.combine(factors, &[constant]), value.0.to_vec()),
            (small.elements(&[F3::ZERO; SMALL_ROWS]), self.public.omega.clone()),
        ];
        let (mac_check, round) = MacCheck::commit(&self.channel, &self.coins, CHECK_ECHOES, sets)?;
        self.coins.erase(Key::Check);
        self.check = mac_check;
        self.projection = None;
        self.send(round)
    }

    /// The tag of the echo named stored from one place to another, on the hash of the group key.
    fn tag(&self, from: usize, to: usize, key: &Digest) -> [u8; TAG] {
        let (channel, other) = (&self.channel, self.other(from, to));
        let (i, j) = (channel.parties.number_bytes(from), channel.parties.number_bytes(to));
        prf(channel.key(other), labels::ECHO, &[&Echo::Stored.name(), &i, &j, &channel.digest, key]).bytes()
    }

    /// Appends that tag, unless the places are one.
    fn add_tag(&self, from: usize, to: usize, key: &Digest, tags: &mut Vec<u8>) {
        if from != to {
            tags.extend_from_slice(&self.tag(from, to, key));
        }
    }

    /// Sets the stored pair key with the party at another place.
    fn set_pair_key(&self, other: usize, keys: &mut [u8]) {
        let (me, sid) = (self.channel.place, &self.channel.sid);
        if other != me {
            let (low, high) = if me < other { (me + 1, other + 1) } else { (other + 1, me + 1) };
            let key = Zeroizing::new(stored_pair_key(self.channel.key(other), sid, low, high));
            keys[PAIR_KEY * other..PAIR_KEY * (other + 1)].copy_from_slice(&key[..]);
        }
    }

    /// The stored pair keys, with zeros at this party's place.
    fn pair_keys(&self, n: usize) -> Zeroizing<Vec<u8>> {
        let mut keys = Zeroizing::new(vec![0; PAIR_KEY * n]);
        for other in 0..n {
            self.set_pair_key(other, &mut keys);
        }
        keys
    }

    /// The handle, the party's number, the count of tags, the tags to send and those to expect.
    fn tags(&self, me: usize, n: usize, handle: &Digest, id: &Digest) -> Zeroizing<Vec<u8>> {
        let mut tags = Zeroizing::new(Vec::with_capacity(66 + 2 * TAG * n));
        tags.extend_from_slice(handle);
        tags.push(me as u8 + 1);
        tags.push(n as u8 - 1);
        for other in 0..n {
            self.add_tag(me, other, id, &mut tags);
        }
        for other in 0..n {
            self.add_tag(other, me, id, &mut tags);
        }
        tags
    }

    /// K6, and round 32.
    fn store(mut self, landed: Landed) -> Result<Step, Abort> {
        self.check.settle(&self.channel, &landed)?;
        let ((t, n), me, ring) = (self.sizes(), self.channel.place, Ring::new());
        let group = GroupKey {
            handle: self.channel.digest,
            threshold: t as u8,
            parties: n as u8,
            public_key: upload::public_key(&self.public.rho, &self.public.t),
            table: self.table_hash,
        };
        let mut share = ring.residues(&ring.from_integers(&self.opened[OK]), OPENING);
        let mut points = Zeroizing::new(Vec::with_capacity(share.len()));
        for i in 0..LIMBS {
            points.extend_from_slice(&self.points[i * POINT..i * POINT + OPENING]);
        }
        ring.add(&mut share, &points);
        let (pair_keys, id) = (self.pair_keys(n), group.id());
        let tags = self.tags(me, n, &group.handle, &id);
        let record = Zeroizing::new(record(&sharing::write(&share), &pair_keys));
        let coin_key = reshare_coin_key(&self.lasting[..], &group.handle, &record);
        let (order, committee) = (self.committee.order, self.committee.hash());
        let share = KeyShare::new(group, me as u8 + 1, share, pair_keys, coin_key, order, committee, [0; 64]);
        let tags = due(NewStored::decode(&tags).ok())?;
        let t0 = upload::low_part(&self.public.t);
        Ok(Step::Store(Box::new(Stored { table: self.public.table, share, tags, t0 })))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use graupel::key::held;
    use graupel::sharing::lagrange;

    #[test]
    fn pads_cancel_on_one_digest_and_one_round_alone() {
        let sum = |rounds: [usize; 2], moved: u8| {
            let mut channels = moulin_mpc::testing::channels(2);
            channels[1].digest[0] ^= moved;
            let (mut a, mut b) = (Vec::<Fp>::new(), Vec::<Fp>::new());
            read_into(&padded(&channels[0], rounds[0], Secret::new(vec![Fp::ONE; 2])), &mut a);
            read_into(&padded(&channels[1], rounds[1], Secret::new(vec![Fp::ONE; 2])), &mut b);
            assert!(a[0] != Fp::ONE && b[0] != Fp::ONE);
            (a[0] + b[0]).value()
        };
        assert_eq!(sum([25, 25], 0), 2);
        assert!(sum([25, 25], 1) != 2 && sum([25, 27], 0) != 2);
    }

    /// Masks whose values name their place, with this noise on Gamma.
    fn masks(noise: i128) -> Masks {
        let run = |from: i128, count: usize| {
            Zeroizing::new(Vec::from_iter((0..count as i128).map(|k| from + 5 * k)))
        };
        Masks {
            secrets: run(1 << 36, SECRETS),
            gamma_noise: Zeroizing::new(vec![noise << 54; GAMMA]),
            projections: run(1 << 10, BARE_M.len()),
            m2: run(1 << 26, PROJECTION),
            m3: run(1 << 29, PROJECTION),
            digits: run(1 << 35, DIGITS),
        }
    }

    #[test]
    fn a_refused_point_stays_refused() {
        let (ring, mut sum) = (Ring::new(), vec![0; LIMBS * POINT]);
        let refused = add_point(Ok(()), &ring, &mut sum, &[255; POINT_BYTES]);
        assert_eq!(add_point(refused, &ring, &mut sum, &[1; POINT_BYTES]), Err(Engine::Form));
        assert!(sum.iter().all(|&x| x == 0) && add_point(Ok(()), &ring, &mut sum, &[1; POINT_BYTES]).is_ok());
    }

    #[test]
    fn an_uploader_holds_each_mask_at_its_place() {
        let (own, calm, drawn) = (Own::new(masks(3)), Own::new(masks(0)), masks(3));
        let near = |held: &[i64], drawn: &[i128], room| {
            held.len() == drawn.len() && held.iter().zip(drawn).all(|(&x, y)| (x as i128 - y).abs() <= room)
        };
        assert!(near(&own.secrets, &drawn.secrets, 0) && near(&own.bare[BARE_M], &drawn.projections, 0));
        assert!(near(&own.bare[BARE_M2], &drawn.m2, 0) && near(&own.bare[BARE_M3], &drawn.m3, 0));
        assert!(near(&own.bare[BARE_N], &drawn.digits, 1), "round 23 moves a digit's mask by one at most");
        assert!(BARE_GAMMA.into_iter().all(|k| own.bare[k] == calm.bare[k] + 3), "the noise enters Gamma");
    }

    #[test]
    fn points_that_travel_show_nothing_without_their_pads() {
        // At 2 of 4 the first uploader sends two points, which fix its line.
        let (ring, own) = (Ring::new(), Own::new(masks(0)));
        let mut late = Late {
            channel: moulin_mpc::testing::channels(4).swap_remove(0),
            coins: Coins::new(&[1; 64], &[2; 64]),
            committee: Committee { threshold: 2, order: 0, keys: vec![Vec::new(); 4] },
            lasting: held(&[0; 64]),
            trial: None,
            round: UPLOAD,
            rows: None,
            own: None,
            opened: Vec::new(),
            shift: Vec::new(),
            forms: Vec::new(),
            public: Public {
                sid: [0; 64],
                omega: Vec::new(),
                rho: [0; 32],
                table: Vec::new(),
                t: Vec::new(),
                projected: Vec::new(),
            },
            table_hash: [0; 64],
            points: Zeroizing::new(vec![0; LIMBS * POINT]),
            projection: None,
            totals: Vec::new(),
            check: MacCheck::idle(),
        };
        let mut message = Vec::new();
        late.deal(&ring, &own, &mut message);
        let mut points =
            Vec::from_iter(message.chunks(POINT_BYTES).map(|p| sharing::read(p, POINT).unwrap()));
        let at_zero = |points: &[Words]| ring.combine(points, &[3, 4].map(|a| lagrange(&[3, 4], 0, a)));
        let dealt = own.dealt(&ring);
        let equal = at_zero(&points).iter().zip(dealt.iter()).filter(|(x, y)| x == y).count();
        assert!(points.len() == 2 && equal < 4, "{equal}");
        for to in [2, 3] {
            ring.subtract(&mut points[to - 2], &late.stream(label::ENCRYPT, 0, to));
        }
        assert!(at_zero(&points) == dealt);
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn a_point_that_came_overwrites_its_stack() {
        use std::os::unix::fs::FileExt;
        #[inline(never)]
        fn paint() {
            core::hint::black_box(&mut [0xa5u8; 1 << 16]);
        }
        let (ring, mut sum, mut bytes) = (Ring::new(), vec![0; LIMBS * POINT], vec![0; 1 << 11]);
        let memory = std::fs::File::open("/proc/self/mem").unwrap();
        // The range lies below the frames of the call and of the read.
        let from = std::ptr::from_ref(&sum) as u64 - (7 << 10);
        let mut painted = |call: &mut dyn FnMut()| {
            paint();
            call();
            memory.read_exact_at(&mut bytes, from).unwrap();
            bytes.contains(&0xa5)
        };
        let point = vec![1; POINT_BYTES];
        assert!(painted(&mut || ()), "the control is found");
        assert!(!painted(&mut || add_point(Ok(()), &ring, &mut sum, &point).unwrap()));
    }
}
