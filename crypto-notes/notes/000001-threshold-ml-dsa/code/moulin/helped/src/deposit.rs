//! The deposit. T signers cannot multiply shares of degree f, so each product that the four-round phase needs is formed
//! while all holders are present. The products become additive shares: each signer keeps its term, and the
//! coordinator keeps the sum of the helpers' terms. Pads over all holders hide each term.
use moulin_core::dist::{CELLS, COORDINATES};
use moulin_core::field::{Element, F4, F8, Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::hash::{Digest, hash, spans};
use moulin_core::ntt::N;
use moulin_core::pack::{Vector, write_values};
use moulin_core::params::POLYNOMIALS;
use moulin_core::secret::Secret;
use moulin_majority::channel::{empty, entry, same, single};
use moulin_majority::committee::{Share, Shared};
use moulin_majority::deal::{Both, none};
use moulin_majority::group::{Group, has};
use moulin_majority::prepare::{self, place_of, placed};
use moulin_majority::sign::{Attempt, Batch, Signing, Spent, image};
use moulin_majority::suite::PAD;
use moulin_majority::wire::{Field, Route};
use moulin_majority::{Abort, Step, key_file, require};

use crate::committee::{Named, named, read_batch, signers, whole};
use crate::short::Short;
use crate::tags::times_each;

/// The values that the MAC key Delta authenticates in one attempt: the correlation of nonce and key by slots, E + r, and
/// the bits of the cells.
pub(crate) const ROW: usize = N + 1 + CELLS;
/// The random values mod P of one attempt: the mask phi in F4, and the vector of the helpers' cover, of 320 elements.
const GUARD: usize = 4 + LEN_L;
/// The products mod P of one attempt, and those of the batch, which are Delta times the autocorrelation.
const TERM: usize = 4 * ROW + LEN_L;
const GRAM: usize = 4 * (N / 2);
/// The kinds of online phase, four rounds and six, as requests name them.
pub const SHORT: u8 = 1;
/// See SHORT.
pub const LONG: u8 = 2;

/// Hashes the contexts of pads. They read picks, cells, reported sums and the key less its mask, as the party uses them,
/// so builds that differ in one of these do not open each other's terms.
pub(crate) const MASK: &str = "m/1/mask";

/// The random values that a batch keeps for four-round phases. Mod P: Delta, and each attempt's values. Mod q: the MAC
/// key Delta_w of 192 elements of F8, and for each attempt the mask phi_w and the key a_j of each signer's verdict.
pub fn guard_counts(attempts: usize, signers: usize) -> [usize; 2] {
    [4 + GUARD * attempts, LEN_K + (8 + 8 * signers) * attempts]
}

/// The sum of 192 products in F8.
pub(crate) fn inner(x: &[Fq], y: &[Fq]) -> F8 {
    let mut sum = F8::ZERO;
    for e in 0..LEN_K / 8 {
        sum = sum + F8::read(x, e) * F8::read(y, e);
    }
    sum
}

/// A signer's additive shares for one attempt, or the coordinator's.
pub(crate) struct Guard {
    /// The masks, the vector of the helpers' cover and the keys of the verdicts.
    pub random: Both,
    /// The products.
    pub term: Both,
}

/// A batch after the deposit. It is as secret as the share of the key, at a helper too.
pub struct Ready {
    pub(crate) batch: Batch,
    /// The places of the signers.
    pub(crate) signers: Vec<usize>,
    /// The additive shares of Delta and Delta_w, and of Delta times the autocorrelation. A helper keeps none.
    pub(crate) keys: Both,
    pub(crate) gram: Secret<Vec<Fp>>,
    pub(crate) guards: Vec<Option<Box<Guard>>>,
    /// Whether a failed test has ended the batch.
    pub(crate) dropped: bool,
    /// At the coordinator, the set of the batch's task, whose parties a complaint may name.
    pub(crate) set: Vec<u8>,
    /// The hash of the committee and the name of the sharing in the batch's task.
    pub(crate) named: Named,
}

/// The correlation of an attempt's nonce with the key, by slots, and then its coin.
fn row(batch: &Batch, attempt: &Attempt) -> Secret<Vec<Fp>> {
    let mut row = Secret::new(attempt.statistic[COORDINATES..].to_vec());
    for n in 0..POLYNOMIALS * N {
        let (b, k) = (n / N, n % N);
        let factor = Fp::from_i64(batch.params.scale(b)) * batch.difference[N * b + N - 1 - k];
        row[k] = row[k] + factor * attempt.statistic[n];
    }
    row.extend_from_slice(&attempt.coin);
    row
}

/// Appends each coefficient of the MAC key times the values.
fn authenticated(out: &mut Secret<Vec<Fp>>, key: &[Fp], values: &[Fp]) {
    for n in 0..4 * values.len() {
        out.push(key[n / values.len()] * values[n % values.len()]);
    }
}

/// The holder's points of all products, at degree 2f. A void attempt has zeros for its own values.
fn products(batch: &Batch, width: usize) -> Both {
    let ((x, y), (mut p, mut q)) = (&batch.extra, none());
    authenticated(&mut p, &x[..4], &batch.gram);
    for i in 0..batch.attempts.len() {
        let (x_i, y_i) =
            (&x[4 + GUARD * i..4 + GUARD * (i + 1)], &y[LEN_K + width * i..LEN_K + width * (i + 1)]);
        if let Some(attempt) = &batch.attempts[i] {
            authenticated(&mut p, &x[..4], &row(batch, attempt));
            q.extend_from_slice(&inner(y, &image(&batch.key, &attempt.mask)).0);
        } else {
            p.extend_from_slice(&[Fp::ZERO; 4 * ROW]);
            q.extend_from_slice(&[Fq::ZERO; 8]);
        }
        p.extend_from_slice(&times_each(&x_i[4..], F4::read(x_i, 0)));
        q.extend_from_slice(&times_each(&y_i[8..], F8::read(y_i, 0)));
    }
    (p, q)
}

/// Multiplies the values by the own Lagrange weight among these places.
pub fn weigh<F: Scalar>(group: &Group, places: &[usize], me: usize, values: &mut [F]) {
    let weight: F = group.weight(places, me);
    for k in 0..values.len() {
        values[k] = weight * values[k];
    }
}

fn places(group: &Group, indices: &[u8]) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..indices.len() {
        out.push(place_of(group, indices[i]));
    }
    out
}

/// The field in which the helpers tell their terms.
pub(crate) fn field(batch: &Batch, signers: &[u8]) -> Field {
    let (group, count, mut helpers) = (&batch.ch.group, batch.attempts.len(), Vec::new());
    let signers = places(group, signers);
    for i in 0..group.size() {
        if !has(&signers, i) {
            helpers.push(i);
        }
    }
    let form = [Vector::values(GRAM + TERM * count), Vector::values_q((8 + 8 * signers.len()) * count)];
    Field::plain(group, Route::Sum, &helpers, &form)
}

/// The context of the deposit's pad. It reads the session identifier and the key less its mask, by slots.
pub(crate) fn deposit_context(batch: &Batch) -> Digest {
    hash(MASK, &[&batch.ch.session, &write_values(&batch.difference)])
}

/// The shares of attempt i, and none if it is void.
fn guard_at(batch: &Batch, random: &Both, term: &Both, width: usize, i: usize) -> Option<Box<Guard>> {
    if batch.attempts[i].is_none() {
        return None;
    }
    let x = Secret::new(random.0[4 + GUARD * i..4 + GUARD * (i + 1)].to_vec());
    let y = Secret::new(random.1[LEN_K + width * i..LEN_K + width * (i + 1)].to_vec());
    let p = Secret::new(term.0[GRAM + TERM * i..GRAM + TERM * (i + 1)].to_vec());
    let q = Secret::new(term.1[width * i..width * (i + 1)].to_vec());
    Some(Box::new(Guard { random: (x, y), term: (p, q) }))
}

/// The shares of all attempts.
fn guards_of(batch: &Batch, random: &Both, term: &Both, width: usize) -> Vec<Option<Box<Guard>>> {
    let mut guards = Vec::new();
    for i in 0..batch.attempts.len() {
        guards.push(guard_at(batch, random, term, width, i));
    }
    guards
}

/// A party's side of a batch: the rounds of majority Moulin, and then the deposit.
pub struct Prepare(prepare::Prepare);

impl Prepare {
    /// Starts a batch on the coordinator's task. The seed must be uniform and must serve once.
    pub fn start(share: &Share, task: &[u8], seed: &[u8; 64]) -> Result<(Self, Vec<u8>), Abort> {
        require(whole(share), Abort::Task)?;
        let Some(task) = read_batch(task, &share.public) else { return Err(Abort::Task) };
        let (inner, message) = prepare::Prepare::start_on(share, task, seed)?;
        Ok((Self(inner), message))
    }

    /// Takes a reply and gives the next message. A holder ends with its batch, and a helper also with its term.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Ready>>, Abort> {
        ct::wiped!(131_072, {
            match self.0.round(incoming)? {
                Step::Send(message) => Ok(Step::Send(message)),
                Step::Done(None, message) => Ok(Step::Done(None, message)),
                Step::Done(Some(batch), _) => {
                    let (mut ready, term) = Ready::deposit(batch, &signers(&self.0.early().task));
                    ready.named = named(&self.0.early().task);
                    Ok(Step::Done(Some(ready), term))
                }
            }
        })
    }

    /// Ends the batch on the coordinator's request, as in majority Moulin.
    pub fn disclose(self) -> Option<Vec<u8>> {
        self.0.disclose()
    }
}

impl Ready {
    /// The batch with the additive shares of the random values and of the products, cut by attempt.
    fn of(batch: Batch, signers: Vec<usize>, random: Both, term: Both) -> Self {
        let guards = guards_of(&batch, &random, &term, 8 + 8 * signers.len());
        let delta = Secret::new(random.0[..4].to_vec());
        let delta_w = Secret::new(random.1[..LEN_K].to_vec());
        let gram = Secret::new(term.0[..GRAM].to_vec());
        let (keys, set, named) = ((delta, delta_w), Vec::new(), (Vec::new(), Vec::new()));
        Self { batch, signers, keys, gram, guards, dropped: false, set, named }
    }

    /// The deposit at a holder. A helper sends its term as one message with no reply, and keeps nothing of it.
    pub(crate) fn deposit(mut batch: Batch, signers: &[u8]) -> (Self, Vec<u8>) {
        let context = deposit_context(&batch);
        let (field, signers) = (field(&batch, signers), places(&batch.ch.group, signers));
        let (mut term, ch) = (products(&batch, 8 + 8 * signers.len()), &mut batch.ch);
        let (mut random, dealers, holders) =
            (core::mem::take(&mut batch.extra), ch.group.dealers(), ch.group.olds());
        weigh(&ch.group, &dealers, ch.me, &mut term.0);
        weigh(&ch.group, &dealers, ch.me, &mut term.1);
        ch.mask(PAD, &context, &holders, &mut term.0);
        ch.mask(PAD, &context, &holders, &mut term.1);
        if ch.among(&signers) {
            weigh(&ch.group, &signers, ch.me, &mut random.0);
            weigh(&ch.group, &signers, ch.me, &mut random.1);
            return (Self::of(batch, signers, random, term), Vec::new());
        }
        let mut told = entry(&term.0);
        told.extend_from_slice(&entry(&term.1));
        let message = ch.send(single(field, told));
        ch.close();
        let (keys, gram, guards) = (none(), Secret::new(Vec::new()), Vec::new());
        let (set, named) = (Vec::new(), (Vec::new(), Vec::new()));
        (Self { batch, signers, keys, gram, guards, dropped: false, set, named }, message)
    }

    /// The coordinator's batch, with the sum of the helpers' terms. Its share of each random value is 0, and it adds no pad.
    pub(crate) fn collected(batch: Batch, set: &[u8], signers: &[u8], named: Named, sums: Both) -> Self {
        let [x, y] = guard_counts(batch.attempts.len(), signers.len());
        let signers = places(&batch.ch.group, signers);
        let zeros = (Secret::new(vec![Fp::ZERO; x]), Secret::new(vec![Fq::ZERO; y]));
        let mut ready = Self::of(batch, signers, zeros, sums);
        ready.set = set.to_vec();
        ready.named = named;
        ready
    }

    /// Takes the attempts of a request out of the batch, with their shares.
    fn spend(
        &mut self,
        request: &[u8],
        message: &[u8],
        kind: u8,
    ) -> Result<(Spent, Vec<Option<Box<Guard>>>), Abort> {
        let (spent, mut guards) = (self.batch.spend(request, message, &[kind])?, Vec::new());
        for i in 0..if self.guards.is_empty() { 0 } else { spent.numbers.len() } {
            guards.push(self.guards[spent.numbers[i] as usize].take());
        }
        Ok((spent, guards))
    }

    /// The first step of the six-round phase, which needs 2f + 1 holders.
    pub(crate) fn signing(&mut self, request: &[u8], message: &[u8]) -> Result<(Signing, Vec<u8>), Abort> {
        require(self.batch.ch.group.old.len() > 2 * self.batch.ch.group.f, Abort::Task)?;
        Ok(Signing::start(self.spend(request, message, LONG)?.0))
    }

    /// Starts a signer's side of the six-round phase among all holders, which identifies cheaters. The caller gives the
    /// message M' of FIPS 204, with its frame, which it has approved and the request must name. A helper refuses.
    pub fn sign_long(&mut self, request: &[u8], message: &[u8]) -> Result<(Long, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(self.batch.ch.among(&self.signers), Abort::Task)?;
            let (signing, first) = self.signing(request, message)?;
            Ok((Long(signing), first))
        })
    }

    /// Starts a helper's side of that phase, with no approval. A signer refuses.
    pub fn help_long(&mut self, request: &[u8], message: &[u8]) -> Result<(Long, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(self.batch.ch.is_party() && !self.batch.ch.among(&self.signers), Abort::Task)?;
            let (signing, first) = self.signing(request, message)?;
            Ok((Long(signing), first))
        })
    }

    /// Starts a four-round phase among the signers, on an approved M' as above. A helper refuses.
    pub fn sign_short(&mut self, request: &[u8], message: &[u8]) -> Result<(Short, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(self.batch.ch.is_party(), Abort::Task)?;
            self.opening(request, message)
        })
    }

    /// The first step of the four-round phase.
    pub(crate) fn opening(&mut self, request: &[u8], message: &[u8]) -> Result<(Short, Vec<u8>), Abort> {
        require(!self.guards.is_empty(), Abort::Task)?;
        let (spent, guards) = self.spend(request, message, SHORT)?;
        Ok(Short::start(self, spent, guards, message))
    }

    /// Whether this is the coordinator's batch, and the set is that of its task. A batch of f + 1 holders,
    /// which no call of this crate makes, takes each set.
    pub(crate) fn led(&self, set: &[u8]) -> bool {
        let ch = &self.batch.ch;
        !ch.is_party() && (*set == *self.set || ch.group.old.len() == ch.group.f + 1)
    }

    /// The batch of majority Moulin among the holders.
    pub fn batch(&self) -> &Batch {
        &self.batch
    }

    /// The places of the signers among the holders.
    pub fn signers(&self) -> &[usize] {
        &self.signers
    }

    /// Passes on the result of a step. A failed test erases the batch, and a call out of place changes nothing.
    pub(crate) fn after<T>(&mut self, step: Result<T, Abort>) -> Result<T, Abort> {
        if !matches!(step, Ok(_) | Err(Abort::Task) | Err(Abort::OutOfTurn)) {
            for i in 0..self.batch.attempts.len() {
                self.batch.attempts[i] = None;
            }
            self.batch.gram = Secret::new(Vec::new());
            self.batch.s1 = Secret::new(Vec::new());
            self.batch.ch.pair_keys = empty();
            self.keys = none();
            self.gram = Secret::new(Vec::new());
            self.guards = Vec::new();
            self.dropped = true;
        }
        step
    }
}

/// The counts of products mod P and mod q.
pub fn term_counts(attempts: usize, signers: usize) -> [usize; 2] {
    [GRAM + TERM * attempts, (8 + 8 * signers) * attempts]
}

impl Ready {
    /// Whether the batch has the whole key of this sharing, and its task names the sharing and its committee. A batch
    /// of f + 1 holders, which no call of this crate makes, passes on the key alone.
    pub(crate) fn serves(&self, on: &Shared) -> bool {
        let group = &self.batch.ch.group;
        if on.key.bytes() != self.batch.key.bytes() || on.key.t() != self.batch.key.t() {
            return false;
        } else if group.old.len() == group.f + 1 {
            return true;
        }
        on.committee.hash()[..] == self.named.0[..] && on.name[..] == self.named.1[..]
    }

    /// The request for a phase of this kind on the key file of a sharing. It names the batch, the attempts and the file.
    pub(crate) fn file_request(&self, numbers: &[u8], on: &Shared, old: &[u8], kind: u8) -> Vec<u8> {
        self.batch.request(numbers, &key_file::message(&key_file::report(on, old)), &[kind])
    }

    /// The attempts that a request names, if it is such a request on this batch.
    pub(crate) fn asked(&self, request: &[u8], on: &Shared, old: &[u8], kind: u8) -> Result<Vec<u8>, Abort> {
        let Some(parts) = spans(request, 4) else { return Err(Abort::Task) };
        let counted = parts[1].of(request);
        require(!counted.is_empty(), Abort::Task)?;
        require(self.file_request(&counted[1..], on, old, kind) == request, Abort::Task)?;
        Ok(counted[1..].to_vec())
    }

    /// The start of a four-round phase on the key file of the batch's sharing.
    fn filed(&mut self, numbers: &[u8], on: &Shared, old: &[u8]) -> Result<(Short, Vec<u8>), Abort> {
        require(!self.guards.is_empty() && self.serves(on), Abort::Task)?;
        let message = key_file::message(&key_file::report(on, old));
        let (spent, mut guards) =
            (key_file::spend(&mut self.batch, numbers, &message, &[SHORT])?, Vec::new());
        for i in 0..numbers.len() {
            guards.push(self.guards[numbers[i] as usize].take());
        }
        Ok(Short::start(self, spent, guards, &message))
    }

    /// Starts that phase at a signer, on the key file of its own share and a batch of that share. The request must name
    /// batch, attempts, file and kind. The caller has seen confirm pass on this sharing, and gives the old name from its
    /// approval.
    pub fn sign_own_file(
        &mut self,
        request: &[u8],
        share: &Share,
        old: &[u8],
    ) -> Result<(Short, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let ch = &self.batch.ch;
            require(whole(share) && share.public.committee.admits(&ch.group.old), Abort::Task)?;
            require(same(&placed(share, &ch.group), &ch.pair_keys), Abort::Task)?;
            let numbers = self.asked(request, &share.public, old, SHORT)?;
            self.filed(&numbers, &share.public, old)
        })
    }

    /// Starts that phase on the sharing that the batch serves. The coordinator comes here by FourRounds::key_file. A party
    /// is refused, since its batch has more than f + 1 holders.
    pub fn sign_key_file(
        &mut self,
        numbers: &[u8],
        on: &Shared,
        old: &[u8],
    ) -> Result<(Short, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let ch = &self.batch.ch;
            require(ch.group.old.len() == ch.group.f + 1 || !ch.is_party(), Abort::Task)?;
            self.filed(numbers, on, old)
        })
    }
}

/// A holder's side of one six-round phase.
pub struct Long(pub(crate) Signing);

impl Long {
    /// Takes a reply and gives the next message, as in majority Moulin. A failed test erases the batch. The phase is
    /// erased when it ends or fails, and when it finds its batch erased.
    pub fn round(&mut self, ready: &mut Ready, incoming: &[u8]) -> Result<Step<()>, Abort> {
        ct::wiped!(131_072, {
            if ready.dropped {
                if self.0.belongs(&ready.batch) {
                    self.0.erase();
                }
                return Err(Abort::Task);
            }
            let step = self.0.round(&ready.batch, incoming);
            let step = ready.after(step);
            if ready.dropped || matches!(step, Ok(Step::Done(..))) {
                self.0.erase();
            }
            step
        })
    }
}
