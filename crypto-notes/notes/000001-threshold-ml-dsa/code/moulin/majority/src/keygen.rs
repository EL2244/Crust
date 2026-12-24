//! Key generation with no dealer, in 28 rounds among all parties of a committee.
//!
//! Rounds 1 to 23 make pair keys and run the engine: the key s mod P, its autocorrelation, and two hidden bits that say
//! whether the key passes its test of size. After the commit point s1 moves to shares mod q under wide integer masks,
//! and only then the seed of A opens, followed by t = A s1 + s2.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, P, Q, Scalar};
use moulin_core::fips::{LEN_K, LEN_L, Matrix, PublicKey, inverse_ntt};
use moulin_core::gauss::{sample, widths::WIDE_MASK};
use moulin_core::hash::{Stream, g, g_under};
use moulin_core::ntt::{N, forward, forward_each, inverse_each};
use moulin_core::pack::{Vector, write_values};
use moulin_core::params::PART_1;
use moulin_core::secret::Secret;

use crate::channel::{Channel, Entry, Message, empty, entry, single, source};
use crate::coins::{are_bits, first_one};
use crate::committee::{Committee, Share, Shared, Task};
use crate::deal::{Both, none};
use crate::engine::Engine;
use crate::key::{
    CANDIDATES, FIRST_MASK, GRAM, Opened, Program, QUOTIENT_BITS, ROWS, SEEDS, SIZES, TIE_ROUND, TIED, TRITS,
    WIDE, count, gram,
};
use crate::open::{gathered, list, listed, own_symbols, spread, symbol_form};
use crate::pairs::Greeting;
use crate::suite::{DRAW, FOR_WIDE, TIE};
use crate::wire::{Field, Landed, Route};
use crate::{Abort, Step, require};

/// A party's side of key generation, or the coordinator's follower.
pub struct KeyGen {
    /// The channel.
    pub ch: Channel,
    pub(crate) task: Task,
    committee: Committee,
    greeting: Greeting,
    engine: Engine,
    program: Program,
    opened: Opened,
    /// The kept points: s and the multiples of q, the autocorrelation, the two bits, and the masks of the last rounds.
    tied: Secret<Vec<Fp>>,
    gram: Secret<Vec<Fp>>,
    bits: Secret<Vec<Fp>>,
    masks: Secret<Vec<Fp>>,
    masks_q: Secret<Vec<Fq>>,
    /// The points of the further kept values, from round 17 on.
    pub extra: Both,
    /// Products of kept values that round 24 adds to its sum, which the caller sets before that round.
    pub more: Both,
    /// The opened sums of round 24.
    pub sums: (Vec<Fp>, Vec<Fq>),
    /// The matrix, the weights of the random sums, and the own symbols of round 26.
    matrix: Option<std::boxed::Box<Matrix>>,
    weights: Vec<Vec<u8>>,
    own: Secret<Vec<Fp>>,
}

/// A wide integer mod the field, with no branch on it.
fn of_wide<F: Scalar>(w: i64) -> F {
    F::reduce(((1 << 62) / F::MODULUS * F::MODULUS).wrapping_add(w as u64))
}

/// For each row of weights, its sum on the first 1,280 values plus the row's mask.
fn rows<F: Scalar>(weights: &[Vec<u8>], x: &[F], masks: &[F]) -> Secret<Vec<F>> {
    let mut rows = Secret::new(Vec::with_capacity(ROWS));
    for l in 0..if x.is_empty() { 0 } else { ROWS } {
        let mut small = Vec::with_capacity(LEN_L);
        for i in 0..LEN_L {
            small.push(F::small(weights[l][i] as i64 - 128));
        }
        rows.push(F::dot(&small, &x[..LEN_L]) + masks[l]);
    }
    rows
}

/// The seed of A: ten values read as a number in base P, mod 2^256.
fn rho(values: &[Fp]) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    for back in 0..10 {
        let mut carry = values[9 - back].value() as u128;
        for i in 0..32 {
            carry += bytes[i] as u128 * P as u128;
            bytes[i] = carry as u8;
            carry >>= 8;
        }
    }
    bytes
}

/// Entry (j, c) of A with centred coefficients, by slots mod P.
fn lifted(matrix: &Matrix, j: usize, c: usize) -> Vec<Fp> {
    let (mut entry, mut slots) = (Vec::with_capacity(N), Vec::with_capacity(N));
    for i in 0..N {
        entry.push(matrix.entry(N * j + i, c));
    }
    inverse_ntt(&mut entry);
    for i in 0..N {
        let x = entry[i].value();
        slots.push(Fp::from_i64(x as i64 - if x > Q / 2 { Q as i64 } else { 0 }));
    }
    forward(&mut slots);
    slots
}

/// The points of A s1 + s2 plus a multiple of q, mod P.
fn image(matrix: &Matrix, tied: &[Fp]) -> Secret<Vec<Fp>> {
    if tied.is_empty() {
        return Secret::new(Vec::new());
    }
    let (mut s1, mut t) = (Secret::new(tied[..LEN_L].to_vec()), Secret::new(vec![Fp::ZERO; LEN_K]));
    forward_each(&mut s1);
    for n in 0..LEN_K / N * PART_1 {
        let (j, c) = (n / PART_1, n % PART_1);
        let entry = lifted(matrix, j, c);
        for i in 0..N {
            t[N * j + i] = t[N * j + i] + entry[i] * s1[N * c + i];
        }
    }
    inverse_each(&mut t);
    for i in 0..LEN_K {
        t[i] = t[i] + tied[LEN_L + i] + Fp::from_i64(Q as i64) * tied[COORDINATES + i];
    }
    t
}

/// Each value times the weight, less its wide mask, times the sign.
fn less_wide<F: Scalar>(sign: F, weight: F, values: &[F], wide: &[i64]) -> Secret<Vec<F>> {
    let mut out = Secret::new(Vec::with_capacity(WIDE));
    for i in 0..WIDE {
        out.push(sign * (weight * values[i] - of_wide(wide[i])));
    }
    out
}

/// Appends each value times the weight.
fn add_weighted<F: Scalar>(out: &mut Secret<Vec<F>>, weight: F, values: &[F]) {
    for i in 0..values.len() {
        out.push(weight * values[i]);
    }
}

/// Stream j of the wide masks.
fn wide(key: &[u8], j: u8) -> Stream {
    g_under(key, DRAW, &[b"wide", &[j, 0]])
}

/// The wide masks.
fn wide_masks(seed: &[u8; 64]) -> Secret<Vec<i64>> {
    let key = Secret::new(source(seed, FOR_WIDE).bytes::<64>());
    let (a, b) = (wide(&key[..], 0), wide(&key[..], 1));
    let (c, d) = (wide(&key[..], 2), wide(&key[..], 3));
    sample([a, b, c, d], WIDE_MASK, WIDE)
}

/// Row l of the weights of the random sums.
fn weight_row(session: &[u8], seeds: &[u8], l: u16) -> Vec<u8> {
    g(TIE, &[session, seeds, &l.to_le_bytes()]).bytes::<LEN_L>().to_vec()
}

/// A public value mod P, centred and read mod q.
pub fn narrow(x: Fp) -> Fq {
    Fq::from_i64(x.centred())
}

fn secret<T: zeroize::DefaultIsZeroes>() -> Secret<Vec<T>> {
    Secret::new(Vec::new())
}

impl KeyGen {
    pub(crate) fn new(
        committee: &Committee,
        mut ch: Channel,
        greeting: Greeting,
        first: Message,
    ) -> (Self, Vec<u8>) {
        let message = ch.send(first);
        let (task, committee) = (Task::keygen(committee), committee.clone());
        let (mut sizes, [x, y]) = (SIZES, committee.form().key_extra[0]);
        sizes.kept = [SIZES.kept[0] + x, SIZES.kept[1] + y];
        let (engine, program, sums) = (Engine::new(sizes), Program::default(), (Vec::new(), Vec::new()));
        let (tied, gram, bits, masks, masks_q, own) =
            (secret(), secret(), secret(), secret(), secret(), secret());
        let (opened, matrix, weights) = (Opened::default(), None, Vec::new());
        let party = Self {
            ch,
            task,
            committee,
            greeting,
            engine,
            program,
            opened,
            tied,
            gram,
            bits,
            masks,
            masks_q,
            extra: none(),
            more: none(),
            sums,
            matrix,
            weights,
            own,
        };
        (party, message)
    }

    /// Starts key generation at the party whose ML-KEM-1024 key comes from kem_seed. The two seeds must be uniform and
    /// must serve once.
    pub fn start(
        committee: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        seeds: &[[u8; 64]; 2],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let expected = Task::keygen(committee);
            require(expected.write() == task, Abort::Task)?;
            let (ch, greeting, first) = Greeting::start(
                &expected,
                committee,
                committee,
                false,
                kem_seed,
                empty(),
                [&seeds[0], &seeds[1]],
            )?;
            Ok(Self::new(committee, ch, greeting, first))
        })
    }

    /// The coordinator's follower.
    pub fn follow(committee: &Committee) -> Self {
        let group = Task::keygen(committee).group;
        let first = Greeting::fields(&group, empty(), &[]);
        Self::new(committee, Channel::follower(group), Greeting::default(), first).0
    }

    /// A party on a channel that stands at round 2 with its keys, session identifier and transcript hash given, and its
    /// message of that round. Tests use it to play a party without its ML-KEM seed.
    #[cfg(feature = "lab")]
    pub fn on_keys(committee: &Committee, ch: Channel) -> (Self, Vec<u8>) {
        let mut party = Self::follow(committee);
        party.ch = ch;
        let deal = party.engine.deal(&party.ch);
        let message = party.ch.send(deal);
        (party, message)
    }

    /// The public tests on the values that the round before this one opened, and the kept points that they give.
    fn read(&mut self, round: usize, shown: &[Fp]) -> Result<(), Abort> {
        if round == TIE_ROUND {
            let mut nonzero = true;
            for j in 0..TRITS {
                nonzero = nonzero && shown[j] != Fp::ZERO;
            }
            require(nonzero, Abort::NoSquare)?;
        } else if round == TIE_ROUND + 1 {
            self.tied = self.engine.unmasked(FIRST_MASK, &shown[..TIED]);
            self.gram = gram(&self.engine.unmasked(FIRST_MASK + TIED, &shown[TIED..TIED + GRAM]));
        } else if round == 11 {
            require(are_bits(shown), Abort::NoBit)?;
            let first = first_one(shown, 0, CANDIDATES);
            require(first < CANDIDATES, Abort::Retry)?;
            self.opened.good = [first, first_one(shown, first + 1, CANDIDATES)];
            require(self.opened.good[1] < CANDIDATES, Abort::Retry)?;
        } else if round == 12 {
            self.opened.masked = shown.to_vec();
        }
        Ok(())
    }

    /// Rounds 4 to 16.
    fn program(&mut self, landed: &Landed) -> Result<Message, Abort> {
        let round = self.ch.round;
        let shown = if round == 4 { Vec::new() } else { landed.values::<Fp>(0, 0) };
        let out = if round == 4 { self.engine.signs(landed)? } else { self.engine.land(&shown) };
        self.read(round, &shown)?;
        if self.engine.deals_in() {
            self.program.step(&mut self.engine, round, &shown, &out, &self.opened);
        }
        Ok(self.engine.open(&self.ch, count(round)))
    }

    /// Round 17: the last kept points, and the start of the check.
    fn keep(&mut self, landed: &Landed) -> Message {
        let (shown, engine) = (landed.values::<Fp>(0, 0), &mut self.engine);
        engine.land(&shown);
        self.bits = engine.unmasked(FIRST_MASK + TIED + GRAM, &shown);
        if self.ch.is_party() {
            let ([p, q], [x, y]) = (SIZES.kept, self.committee.form().key_extra[0]);
            self.masks = Secret::new(engine.kept.0[..ROWS + SEEDS].to_vec());
            self.masks_q = Secret::new(engine.kept.1[..WIDE].to_vec());
            self.extra.0.extend_from_slice(&engine.kept.0[p..p + x]);
            self.extra.1.extend_from_slice(&engine.kept.1[q..q + y]);
        }
        self.program = Program::default();
        engine.check_start(&self.ch)
    }

    /// The points of the key and its autocorrelation mod P, and of the masks of s1 mod q, from round 17 on.
    pub fn held(&self) -> Both {
        let mut p = Secret::new(self.tied[..self.tied.len().min(COORDINATES)].to_vec());
        p.extend_from_slice(&self.gram);
        (p, Secret::new(self.masks_q[..self.masks_q.len().min(LEN_L)].to_vec()))
    }

    /// Erases the kept points, once the share has its copy.
    pub fn forget(&mut self) {
        (self.tied, self.gram, self.bits) = (secret(), secret(), secret());
        (self.masks, self.masks_q, self.own) = (secret(), secret(), secret());
    }

    /// A party's term of the sum mod P of round 24, under its pad. The values are s1 and the masks of the random sums.
    fn term(&self, wide: &[i64]) -> Entry {
        let p: Fp = self.ch.group.weight(&self.ch.group.dealers(), self.ch.me);
        let mut moved = Secret::new(self.tied[..LEN_L].to_vec());
        moved.extend_from_slice(&self.masks[..ROWS]);
        let mut x = less_wide(Fp::ONE, p, &moved, wide);
        add_weighted(&mut x, p, &self.more.0);
        self.ch.pad("", 0, &self.ch.group.olds(), &mut x);
        entry(&x)
    }

    /// The same mod q, with the sign turned.
    fn term_q(&self, wide: &[i64]) -> Entry {
        let q: Fq = self.ch.group.weight(&self.ch.group.dealers(), self.ch.me);
        let mut y = less_wide(-Fq::ONE, q, &self.masks_q, wide);
        add_weighted(&mut y, q, &self.more.1);
        self.ch.pad("", 0, &self.ch.group.olds(), &mut y);
        entry(&y)
    }

    /// Both terms.
    fn terms(&self, seed: &[u8; 64]) -> Entry {
        let wide = wide_masks(seed);
        let mut points = self.term(&wide);
        points.extend_from_slice(&self.term_q(&wide));
        points
    }

    /// Round 24: s1 less wide masks mod P, and the wide masks less dealt masks mod q, in one padded sum each.
    fn move_key(&self, seed: &[u8; 64]) -> Message {
        let (ch, olds) = (&self.ch, self.ch.group.olds());
        let points = if ch.is_party() { self.terms(seed) } else { empty() };
        let [x, y] = self.committee.form().key_extra[1];
        let form = [Vector::values(WIDE + x), Vector::values_q(WIDE + y)];
        single(Field::plain(&ch.group, Route::Sum, &olds, &form), points)
    }

    /// Round 26: A and the weights follow from the opened seeds, and A s1 + s2 opens over the integers under multiples of q.
    fn open_image(&mut self, landed: &Landed) -> Result<Message, Abort> {
        let seeds = listed::<Fp>(&self.ch, landed, 0)?;
        let (matrix, packed) = (Matrix::expand(&rho(&seeds)), write_values(&seeds));
        for l in 0..ROWS as u16 {
            self.weights.push(weight_row(&self.ch.session, &packed, l));
        }
        let (message, own) = spread(&self.ch, b"Tz", &image(&matrix, &self.tied), LEN_K);
        (self.matrix, self.own) = (Some(std::boxed::Box::new(matrix)), own);
        Ok(message)
    }

    /// Round 27: the symbols, the two bits of the key test, and the random sums in both fields.
    fn list_image(&self, landed: &Landed) -> Result<Message, Abort> {
        let mut points = entry(&own_symbols(&self.ch, landed, &self.own)?);
        points.extend_from_slice(&entry(&self.bits));
        points.extend_from_slice(&entry(&rows(&self.weights, &self.tied, &self.masks)));
        points.extend_from_slice(&entry(&rows(
            &self.weights,
            &self.masks_q,
            &self.masks_q[self.masks_q.len().min(LEN_L)..],
        )));
        let form = [
            symbol_form::<Fp>(&self.ch.group, LEN_K),
            Vector::values(2),
            Vector::values(ROWS),
            Vector::values_q(ROWS),
        ];
        Ok(single(Field::echo(&self.ch.group, b"T", &form), points))
    }

    /// The tests on round 27, and the share.
    fn share(&mut self, landed: &Landed) -> Result<Share, Abort> {
        let (ch, (sums, sums_q)) = (&self.ch, &self.sums);
        let (image, bits) = (gathered::<Fp>(ch, landed, LEN_K)?, listed::<Fp>(ch, landed, 1)?);
        let (y, y_q) = (listed::<Fp>(ch, landed, 2)?, listed::<Fq>(ch, landed, 3)?);
        let (mut small, mut t, mut moved) =
            (bits[0] == Fp::ONE && bits[1] == Fp::ONE, Vec::new(), Vec::new());
        for i in 0..LEN_K {
            small = small && image[i].value() < (Q as u64) << QUOTIENT_BITS;
            t.push(Fq::reduce(image[i].value()));
        }
        require(small, Abort::Retry)?;
        for i in 0..LEN_L {
            moved.push(narrow(sums[i]));
        }
        let (left, right) =
            (rows(&self.weights, &moved, &[Fq::ZERO; ROWS]), rows(&self.weights, sums_q, &sums_q[LEN_L..]));
        let (mut tied, mut mod_q) = (true, secret());
        for l in 0..ROWS {
            tied = tied && narrow(y[l] - sums[LEN_L + l]) - left[l] == y_q[l] + right[l];
        }
        require(tied, Abort::FalseRelation)?;
        for i in 0..self.masks_q.len().min(LEN_L) {
            mod_q.push(self.masks_q[i] + moved[i] + sums_q[i]);
        }
        let mut mod_p = Secret::new(self.tied[..self.tied.len().min(COORDINATES)].to_vec());
        mod_p.extend_from_slice(&self.gram);
        let key = match self.matrix.take() {
            Some(matrix) => PublicKey::new(*matrix, t),
            None => return Err(Abort::OutOfTurn),
        };
        let public = Shared { name: ch.view, committee: self.committee.clone(), key };
        Ok(Share {
            public,
            index: ch.group.point(ch.me),
            mod_p,
            mod_q,
            pair_keys: Secret::new(ch.pair_keys.to_vec()),
        })
    }

    /// Rounds 18 to 23: the check, which ends with the commit point.
    fn check(&mut self, landed: &Landed) -> Result<Message, Abort> {
        match self.engine.check(&self.ch, landed, self.ch.round - 17)? {
            Some(message) => Ok(message),
            None => {
                self.engine = Engine::new(SIZES);
                self.ch.erase_session_keys();
                Ok(single(Field::echo(&self.ch.group, b"locked", &[]), empty()))
            }
        }
    }

    /// Round 28: the share, and the echo that says that it is stored.
    fn store(&mut self, landed: &Landed) -> Result<Step<Share>, Abort> {
        let share = self.share(landed)?;
        if self.extra.0.is_empty() {
            self.forget();
        }
        Ok(Step::Done(share, self.ch.send(single(Field::echo(&self.ch.group, b"stored", &[]), empty()))))
    }

    /// Tests a reply, and takes it into the transcript.
    fn land(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        if self.ch.round == 1 { self.ch.open(&self.task, incoming) } else { self.ch.take(incoming) }
    }

    /// Takes a reply and gives a message. Only the call on reply 23 reads the seed, which must be uniform
    /// and serve once. The caller stores the share before the last message leaves. Its reply goes to confirm.
    pub fn round(&mut self, incoming: &[u8], seed: &[u8; 64]) -> Result<Step<Share>, Abort> {
        ct::wiped!(131_072, {
            let landed = self.land(incoming)?;
            let message = match self.ch.round {
                2 => {
                    core::mem::take(&mut self.greeting).finish(&mut self.ch, &self.task, &landed)?;
                    self.engine.deal(&self.ch)
                }
                3 => self.engine.squares(&self.ch, &landed),
                4..=16 => self.program(&landed)?,
                17 => self.keep(&landed),
                18..=23 => self.check(&landed)?,
                24 => self.move_key(seed),
                25 => {
                    self.sums = (landed.values(0, 0), landed.values(0, 1));
                    list(&self.ch, b"omega", &self.masks[self.masks.len().min(ROWS)..], SEEDS)
                }
                26 => self.open_image(&landed)?,
                27 => self.list_image(&landed)?,
                28 => return self.store(&landed),
                _ => return Err(Abort::OutOfTurn),
            };
            Ok(Step::Send(self.ch.send(message)))
        })
    }

    /// Passes if all say that their shares are stored. Only then is the key reported.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            require(self.ch.round == 28, Abort::OutOfTurn)?;
            self.ch.take(incoming)?;
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests;
