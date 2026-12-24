//! The four-round online phase among the T signers, with no echo. Each message is an additive share under a pad. Its
//! context starts from the transcript hash, so sums open only among signers who saw the same replies.
//!
//! The signers may hold one honest party, so they cannot test degrees. Hidden keys test the opened values instead. Each
//! signer tests w for itself by its verdict, which is 0 only if w is true. The response leaves under the cover, which
//! is 0 only if v is true and the accept bit is 1, so the bit itself never opens.
use moulin_core::field::{Element, F4, F8, Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::hash::{Digest, hash};
use moulin_core::ntt::N;
use moulin_core::pack::{Vector, write_values};
use moulin_core::pick::Pick;
use moulin_core::secret::Secret;
use moulin_core::statistic::{GRAM, Gram, MASKED_NOISE, admitted, factors_on};
use moulin_majority::channel::{Channel, empty, entry, single};
use moulin_majority::deal::{Both, none};
use moulin_majority::group::position;
use moulin_majority::sign::{Attempt, Spent, challenge, image, response, signature, statistic};
use moulin_majority::suite::PAD;
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, Step, require};

use crate::deposit::{Guard, MASK, ROW, Ready, inner, weigh};
use crate::tags::times_each;

/// An attempt that has a challenge, with the opened part of its w.
struct Live {
    attempt: Box<Attempt>,
    guard: Box<Guard>,
    pick: Pick,
    number: u8,
    w: Vec<Fq>,
}

/// A signer's side of one four-round phase, or the coordinator's follower.
pub struct Short {
    pub(crate) ch: Channel,
    mu: [u8; 64],
    numbers: Vec<u8>,
    /// The context of the pads in the round that is formed.
    context: Digest,
    pub(crate) waiting: Vec<Option<(Box<Attempt>, Box<Guard>)>>,
    live: Vec<Live>,
    /// The last message in full. The coordinator adds its own to the sums, and a signer holds back its own verdict.
    pub(crate) last: Both,
}

/// Coefficient a of the share of Delta v: the public factors of v on the deposited products.
fn value_at(ready: &Ready, term: &[Fp], factors: &[Fp], a: usize) -> Fp {
    let row = &term[ROW * a..ROW * (a + 1)];
    let gram = &ready.gram[N / 2 * a..N / 2 * (a + 1)];
    Fp::dot(&factors[GRAM - N..GRAM], row) + Fp::dot(&factors[GRAM..MASKED_NOISE], gram) + row[N]
}

/// Coefficient a of the share of Delta b: the sum over the admitted cells.
fn accepted_at(term: &[Fp], cells: &[bool], a: usize) -> Fp {
    let row = &term[ROW * a..ROW * (a + 1)];
    let mut sum = Fp::ZERO;
    for j in 0..cells.len() {
        if cells[j] {
            sum = sum + row[N + 1 + j];
        }
    }
    sum
}

/// The values under the pad of a context.
fn padded<F: Scalar>(
    ch: &Channel,
    context: &Digest,
    signers: &[usize],
    mut values: Secret<Vec<F>>,
) -> Secret<Vec<F>> {
    ch.mask(PAD, context, signers, &mut values);
    values
}

/// The share of delta - phi: Delta v less v times the share of Delta, plus Z times the share of Delta (b - 1), less the mask. The
/// factor Z keeps a shift of v from cancelling b = 0.
fn gap(ready: &Ready, live: &Live, v: Fp) -> F4 {
    let (batch, term) = (&ready.batch, &live.guard.term.0);
    let factors = factors_on(Gram::Scaled, &batch.params, &live.pick.c, &live.pick.cc, &batch.difference);
    let cells = admitted(&batch.params, v);
    let value = F4([
        value_at(ready, term, &factors, 0),
        value_at(ready, term, &factors, 1),
        value_at(ready, term, &factors, 2),
        value_at(ready, term, &factors, 3),
    ]);
    let accept = F4([
        accepted_at(term, &cells, 0),
        accepted_at(term, &cells, 1),
        accepted_at(term, &cells, 2),
        accepted_at(term, &cells, 3),
    ]);
    let (delta, z) = (F4::read(&ready.keys.0, 0), F4([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO]));
    value - delta.scale(v) + z * (accept - delta) - F4::read(&live.guard.random.0, 0)
}

/// Appends the sums of two rows.
fn add<F: Scalar>(out: &mut Secret<Vec<F>>, a: &[F], b: &[F]) {
    for k in 0..a.len() {
        out.push(a[k] + b[k]);
    }
}

/// What the context of round 2 reads of one attempt: its number, c mod 3, the free half of cc*, and the reported w.
fn picked(live: &Live) -> Vec<u8> {
    let (mut out, mut half) = (Vec::new(), Vec::with_capacity(N / 2));
    out.push(live.number);
    for k in 0..N {
        out.push((live.pick.c[k] + 3) as u8 % 3);
    }
    for k in 0..N / 2 {
        half.push(Fp::from_i64(live.pick.cc[k]));
    }
    out.extend_from_slice(&write_values(&half));
    out.extend_from_slice(&write_values(&live.w));
    out
}

/// What the context of round 3 reads: the reported v, its cells, and the reported sums mod q.
fn reported(ready: &Ready, v: &[Fp], opened: &[Fq]) -> Vec<u8> {
    let mut out = write_values(v);
    for i in 0..v.len() {
        let cells = admitted(&ready.batch.params, v[i]);
        for j in 0..cells.len() {
            out.push(cells[j] as u8);
        }
    }
    out.extend_from_slice(&write_values(opened));
    out
}

impl Short {
    /// Round 1: the shares of the secret part of w.
    pub(crate) fn start(
        ready: &Ready,
        mut spent: Spent,
        mut guards: Vec<Option<Box<Guard>>>,
        message: &[u8],
    ) -> (Self, Vec<u8>) {
        let (mut waiting, mut w) = (Vec::new(), Secret::new(vec![Fq::ZERO; LEN_K * spent.live.len()]));
        for i in 0..spent.live.len() {
            if let (Some(attempt), Some(guard)) = (spent.live[i].take(), guards[i].take()) {
                if spent.ch.is_party() {
                    w[LEN_K * i..LEN_K * (i + 1)].copy_from_slice(&image(&ready.batch.key, &attempt.mask));
                }
                waiting.push(Some((attempt, guard)));
            }
        }
        weigh(&spent.ch.group, &ready.signers, spent.ch.me, &mut w);
        let (mu, numbers, context) = (ready.batch.key.mu(message), spent.numbers, spent.ch.view);
        let mut phase = Self { ch: spent.ch, mu, numbers, context, waiting, live: Vec::new(), last: none() };
        let first = phase.send(ready, (Secret::new(Vec::new()), w), true);
        (phase, first)
    }

    /// Whether value k among the verdicts of round 3 belongs to the party's own. Products are listed by coefficient, so
    /// the T signers take turns.
    fn own(&self, ready: &Ready, k: usize) -> bool {
        k % ready.signers.len() == position(&ready.signers, self.ch.me)
    }

    /// Sends shares in one or both fields, under the pads of this round's context.
    fn send(&mut self, ready: &Ready, both: Both, pads: bool) -> Vec<u8> {
        let (mut p, mut q) = both;
        let mut form = Vec::new();
        if !p.is_empty() {
            form.push(Vector::values(p.len()));
        }
        if !q.is_empty() {
            form.push(Vector::values_q(q.len()));
        }
        if pads && self.ch.is_party() {
            p = padded(&self.ch, &self.context, &ready.signers, p);
            q = padded(&self.ch, &self.context, &ready.signers, q);
        }
        let (mut bytes, mut shown) = (entry(&p), Secret::new(q.to_vec()));
        for k in 0..shown.len() {
            if self.ch.round == 3 && self.own(ready, k) {
                shown[k] = Fq::ZERO;
            }
        }
        bytes.extend_from_slice(&entry(&shown));
        self.last = (p, q);
        let field = Field::plain(&self.ch.group, Route::Sum, &ready.signers, &form);
        self.ch.send(single(field, bytes))
    }

    /// The challenges. An attempt with none is erased.
    fn pick(&mut self, ready: &Ready, w: &[Fq]) {
        for i in 0..self.waiting.len() {
            if let Some((attempt, guard)) = self.waiting[i].take() {
                let w = &w[LEN_K * i..LEN_K * (i + 1)];
                if let Some(pick) = challenge(&ready.batch, &self.mu, &attempt, w) {
                    self.live.push(Live { attempt, guard, pick, number: self.numbers[i], w: w.to_vec() });
                }
            }
        }
    }

    /// What the context of round 2 reads: the picks, and the key less its mask, by slots.
    fn picks(&self, ready: &Ready) -> Vec<u8> {
        let mut facts = Vec::new();
        for i in 0..self.live.len() {
            facts.extend_from_slice(&picked(&self.live[i]));
        }
        facts.extend_from_slice(&write_values(&ready.batch.difference));
        facts
    }

    /// Sets the context of the next round, from the last context, the public values as the party uses them, and the reply.
    fn turn(&mut self, facts: &[u8], landed: &Landed) {
        self.context = hash(MASK, &[&self.context, facts, landed.common.all()]);
    }

    /// Round 2: the shares of v, and of delta_w - phi_w, where delta_w is Delta_w times the error in w.
    fn second(&self, ready: &Ready) -> Both {
        let (mut p, mut q) = none();
        for i in 0..self.live.len() {
            let live = &self.live[i];
            p.push(if self.ch.is_party() {
                statistic(&ready.batch, &live.pick, &live.attempt)
            } else {
                Fp::ZERO
            });
            let (term, mask) = (F8::read(&live.guard.term.1, 0), F8::read(&live.guard.random.1, 0));
            q.extend_from_slice(&(term - inner(&ready.keys.1, &live.w) - mask).0);
        }
        weigh(&self.ch.group, &ready.signers, self.ch.me, &mut p);
        (p, q)
    }

    /// Round 3: the shares of the masked error in v and b, and of each signer's verdict.
    fn third(&self, ready: &Ready, v: &[Fp], opened: &[Fq]) -> Both {
        let (mut p, mut q) = none();
        for i in 0..self.live.len() {
            let guard = &self.live[i].guard;
            p.extend_from_slice(&gap(ready, &self.live[i], v[i]).0);
            add(&mut q, &guard.term.1[8..], &times_each(&guard.random.1[8..], F8::read(opened, i)));
        }
        (p, q)
    }

    /// Whether the sums and the values held back give 0 at each place of the own verdict.
    fn passes(&self, ready: &Ready, sums: &[Fq]) -> bool {
        let mut zero = true;
        for k in 0..sums.len() {
            zero &= !self.own(ready, k) || sums[k] + self.last.1[k] == Fq::ZERO;
        }
        zero
    }

    /// Round 4: the shares of z as integers below q, plus the helpers' cover.
    fn fourth(&self, ready: &Ready, opened: &[Fp]) -> Secret<Vec<Fp>> {
        let mut p = Secret::new(Vec::new());
        for i in 0..self.live.len() {
            let (live, first) = (&self.live[i], p.len());
            add(
                &mut p,
                &live.guard.term.0[4 * ROW..],
                &times_each(&live.guard.random.0[4..], F4::read(opened, i)),
            );
            if self.ch.is_party() {
                let mut z = response(&ready.batch, &live.pick, &live.attempt);
                weigh(&self.ch.group, &ready.signers, self.ch.me, &mut z);
                for k in 0..LEN_L {
                    p[first + k] = p[first + k] + Fp::reduce(z[k].value() as u64);
                }
            }
        }
        p
    }

    /// The last message: the shares if the own verdict is 0, and else zeros with no pad. A signer erases its attempts.
    fn finish(&mut self, ready: &Ready, landed: &Landed) -> Step<bool> {
        let opened = landed.values::<Fp>(0, 0);
        let passes = ct::open(self.passes(ready, &landed.values(0, 1)));
        let z = if passes {
            self.fourth(ready, &opened)
        } else {
            Secret::new(vec![Fp::ZERO; LEN_L * self.live.len()])
        };
        self.turn(&write_values(&opened), landed);
        let bytes = self.send(ready, (z, Secret::new(Vec::new())), passes);
        if self.ch.is_party() {
            self.ch.close();
            (self.live, self.last) = (Vec::new(), none());
        }
        Step::Done(passes, bytes)
    }

    /// Takes a reply and gives the next message. The phase ends with round 4, or after round 1 if no attempt has a
    /// challenge. The result is false if the own verdict failed, which keeps the batch. A failed test erases the batch.
    /// The phase is erased when it ends or fails, and when it finds its batch erased.
    pub fn round(&mut self, ready: &mut Ready, incoming: &[u8]) -> Result<Step<bool>, Abort> {
        ct::wiped!(131_072, {
            let (own, step) = (self.spends(ready), self.step(ready, incoming));
            let step = ready.after(step);
            if matches!(step, Ok(Step::Done(..))) || own && ready.dropped {
                self.erase();
            }
            step
        })
    }

    /// Erases the attempts with their MAC material, the last message and the pair keys. The channel holds no other key.
    fn erase(&mut self) {
        (self.numbers, self.waiting, self.live, self.last) = (Vec::new(), Vec::new(), Vec::new(), none());
        self.ch.close();
        self.ch.pair_keys = empty();
    }

    /// The step itself, which the follower takes too.
    pub(crate) fn step(&mut self, ready: &Ready, incoming: &[u8]) -> Result<Step<bool>, Abort> {
        require(self.belongs(ready), Abort::Task)?;
        let landed = self.ch.take(incoming)?;
        let shares = match self.ch.round {
            2 => {
                self.pick(ready, &landed.values(0, 0));
                let facts = self.picks(ready);
                self.turn(&facts, &landed);
                self.second(ready)
            }
            3 => {
                let (v, opened) = (landed.values(0, 0), landed.values(0, 1));
                self.turn(&reported(ready, &v, &opened), &landed);
                self.third(ready, &v, &opened)
            }
            _ => return Ok(self.finish(ready, &landed)),
        };
        if self.live.is_empty() {
            self.last = none();
            return Ok(Step::Done(true, Vec::new()));
        }
        Ok(Step::Send(self.send(ready, shares, true)))
    }

    /// Whether the phase spends attempts of this batch.
    fn spends(&self, ready: &Ready) -> bool {
        ready.batch.ch.session == self.ch.session && ready.batch.ch.me == self.ch.me
    }

    /// Whether this phase spends attempts of the batch, and the batch is not erased.
    pub(crate) fn belongs(&self, ready: &Ready) -> bool {
        !ready.dropped && self.spends(ready)
    }

    /// The count of attempts that have a challenge.
    pub fn live(&self) -> usize {
        self.live.len()
    }

    /// At the coordinator: the signatures from the sums of round 4, for each that the verifier accepts.
    pub(crate) fn signatures(&self, ready: &Ready, sums: &[Fp]) -> Vec<Vec<u8>> {
        let mut signatures = Vec::new();
        for i in 0..self.live.len() {
            let (live, mut z) = (&self.live[i], Vec::with_capacity(LEN_L));
            for k in 0..LEN_L {
                z.push(Fq::reduce(sums[LEN_L * i + k].value()));
            }
            if let Some(signature) = signature(&ready.batch, &self.mu, &live.pick, &live.attempt, &z) {
                signatures.push(signature);
            }
        }
        signatures
    }
}
