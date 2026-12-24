//! The online phase of a batch (section 8 of specs/moulin-majority.md, Algorithms 7 and 8): a signing session in
//! which a list of attempts of one ready batch meets one message.
//!
//! Round 1 binds the parties to one transcript hash. Rounds 2 and 3 open w hat = Ā ŷ by OpenLong, and the
//! pick gives each attempt its challenge or ends it. Round 4 opens v and round 5 the accept bit b. In round 6
//! a party sends the coordinator its shares of ŷ1 + c s1 for each attempt with b = 1, and for no other.
use core::hint::black_box;
use std::sync::Arc;

use crate::coordinator::Relay;
use crate::field::{Fp, Fq, Q};
use crate::fips::{Challenge, LEN_K, LEN_L, PublicKey};
use crate::guard::hold;
use crate::lift::phase;
use crate::link::Link;
use crate::open::{Opener, fitted, list, list_named, spread_and_list};
use crate::params::Params;
use crate::pick::{OffsetTable, Pick, pick};
use crate::rounds;
use crate::secret::Secret;
use crate::statistic::{self, GRAM, MASKED_NOISE};
use crate::task::rising;
use crate::wire::{Field, Name, Route, Vector, read_values, write_values};
use crate::{End, Test, check};

/// Computes Ā x = A x1 + x2 modulo q for a vector x of 2,816 values.
pub fn image(key: &PublicKey, x: &[Fq]) -> Secret<Vec<Fq>> {
    let mut w = key.matrix().times(&x[..LEN_L]);
    add_into(&mut w, &x[LEN_L..]);
    w
}

/// Adds x to w entry by entry, up to the shorter of the two lengths.
pub fn add_into(w: &mut [Fq], x: &[Fq]) {
    let count = if w.len() < x.len() { w.len() } else { x.len() };
    for k in 0..count {
        w[k] = w[k] + x[k];
    }
}

fn one<T>(item: T) -> Vec<T> {
    let mut list = Vec::with_capacity(1);
    list.push(item);
    list
}

/// An attempt of a ready batch. It cannot be copied, so it meets at most one message. At the coordinator it
/// holds no shares.
pub struct Attempt {
    /// The public part w^pub = Ā ȳ^pub of the commitment. At the coordinator, `z` holds the public part of
    /// the response, the first part of ȳ^pub.
    pub image: Vec<Fq>,
    pub z: Vec<Fq>,
    /// The shares of the nonce x in the NTT domain, and then those of u'.
    pub gate: Secret<Vec<Fp>>,
    /// The shares of E + r, and then those of the cell bits.
    pub coin: Secret<Vec<Fp>>,
    pub mq: Secret<Vec<Fq>>,
}

/// What all signing sessions of a batch read: the public key with the offset table of the pick on its A, the
/// parameter set, the opened s tilde in the NTT domain, and the party's shares of Γ and of s1 modulo q.
pub struct Entered {
    pub key: PublicKey,
    pub table: OffsetTable,
    pub params: Params,
    pub slots: Vec<Fp>,
    pub gm: Secret<Vec<Fp>>,
    pub sq: Secret<Vec<Fq>>,
}

/// The attempts of a ready batch. A void or used attempt is `None`.
pub struct Attempts {
    entered: Arc<Entered>,
    attempts: Vec<Option<Box<Attempt>>>,
}

/// The attempts of one signing session, with the μ of their message.
pub struct Signing {
    entered: Arc<Entered>,
    mu: [u8; 64],
    attempts: Vec<Option<Box<Attempt>>>,
}

impl Attempts {
    pub fn new(entered: Entered, attempts: Vec<Option<Box<Attempt>>>) -> Self {
        Self { entered: Arc::new(entered), attempts }
    }

    /// The numbers of the attempts that are neither void nor used.
    pub fn left(&self) -> Vec<u8> {
        let mut left = Vec::new();
        for number in 0..self.attempts.len() {
            if self.attempts[number].is_some() {
                left.push(number as u8);
            }
        }
        left
    }

    /// Whether the attempt of this number is neither void nor used.
    fn holds(&self, number: u8) -> bool {
        let number = number as usize;
        number < self.attempts.len() && self.attempts[number].is_some()
    }

    /// Takes the listed attempts for one approved message (step 0 of Algorithm 7). The test and the removal
    /// are one act: the attempts leave the batch, so no other signing session can take them.
    pub fn take(&mut self, approved: bool, attempts: &[u8], message: &[u8]) -> Result<Signing, End> {
        let numbers = match rising(attempts) {
            Some(numbers) => numbers,
            None => Vec::new(),
        };
        let mut left = true;
        for i in 0..numbers.len() {
            left = left && self.holds(numbers[i]);
        }
        check(Test::FreshAttempts, approved && !numbers.is_empty() && left)?;
        let mut attempts = Vec::new();
        for i in 0..numbers.len() {
            let number = numbers[i] as usize;
            if number < self.attempts.len() {
                if let Some(own) = self.attempts[number].take() {
                    attempts.push(Some(own));
                }
            }
        }
        // The marks are read back from memory, since a lost write would let an attempt meet a second message.
        let marks = black_box(&self.attempts);
        let mut cleared = true;
        for i in 0..numbers.len() {
            let number = numbers[i] as usize;
            cleared = cleared && (number >= marks.len() || marks[number].is_none());
        }
        hold(cleared);
        Ok(Signing { entered: self.entered.clone(), mu: self.entered.key.mu(message), attempts })
    }
}

/// Round 4: a party's share of v.
fn gv(entered: &Entered, pick: &Pick, own: &Attempt) -> Fp {
    let factors = statistic::factors(&entered.params, &pick.c, &pick.cc, &entered.slots);
    Fp::dot(&factors[..GRAM], &own.gate)
        + Fp::dot(&factors[GRAM..MASKED_NOISE], &entered.gm)
        + factors[MASKED_NOISE] * own.coin[0]
}

/// Round 5: a party's share of the accept bit b, the sum of its cell bits over the cells that the opened v
/// admits.
fn acc(params: &Params, gv: Fp, own: &Attempt) -> Fp {
    let (admitted, hot) = (statistic::admitted(params, gv), &own.coin[1..]);
    let count = if hot.len() < admitted.len() { hot.len() } else { admitted.len() };
    let mut sum = Fp::ZERO;
    for j in 0..count {
        if admitted[j] {
            sum = sum + hot[j];
        }
    }
    sum
}

/// Round 2: a party's shares of ŵ = Ā ŷ for each attempt, and none at the coordinator.
fn w_points(
    entered: &Entered,
    attempts: &[Option<Box<Attempt>>],
    participant: bool,
    points: &mut Secret<Vec<Fq>>,
) {
    if participant {
        for i in 0..attempts.len() {
            if let Some(own) = &attempts[i] {
                points.extend_from_slice(&twice!(image(&entered.key, &own.mq)));
            }
        }
    }
}

/// Round 3: w tilde of an attempt, the rounding `phase` of each opened value of ŵ plus w^pub.
fn tilde(w: &[Fq], image: &[Fq]) -> Vec<u16> {
    let count = if w.len() < image.len() { w.len() } else { image.len() };
    let mut tilde = Vec::with_capacity(count);
    for k in 0..count {
        tilde.push(phase(w[k] + image[k]));
    }
    tilde
}

/// An attempt that the pick has given a challenge. It is `None` once it has left.
type Live = Option<(Pick, Box<Attempt>)>;

/// Round 4: a party's shares of v for each live attempt, and none at the coordinator.
fn gv_points(entered: &Entered, live: &[Live], participant: bool) -> Secret<Vec<Fp>> {
    let mut points = Secret::new(Vec::with_capacity(live.len()));
    if participant {
        for i in 0..live.len() {
            if let Some((pick, own)) = &live[i] {
                points.push(gv(entered, pick, own));
            }
        }
    }
    points
}

/// The label of the opening of v in round 4: each live attempt's challenge c reduced modulo 3, one byte a
/// coefficient, in the order of the attempts. It needs no attempt number: two parties that differ in which attempt
/// is live form one label only if two challenges are equal.
fn challenges(live: &[Live]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(256 * live.len());
    for i in 0..live.len() {
        if let Some((pick, _)) = &live[i] {
            for k in 0..pick.c.len() {
                bytes.push((pick.c[k] % 3 + 3) as u8 % 3);
            }
        }
    }
    bytes
}

/// Round 5: a party's shares of b for each live attempt, on the opened v, and none at the coordinator.
fn acc_points(entered: &Entered, live: &[Live], gv: &[Fp], participant: bool) -> Secret<Vec<Fp>> {
    let count = if live.len() < gv.len() { live.len() } else { gv.len() };
    let mut points = Secret::new(Vec::with_capacity(count));
    if participant {
        for i in 0..count {
            if let Some((_, own)) = &live[i] {
                points.push(acc(&entered.params, gv[i], own));
            }
        }
    }
    points
}

/// Whether an opened b accepts its attempt.
fn accepts(acc: &Fp) -> bool {
    let accepts = *acc == Fp::ONE;
    accepts
}

/// Rounds 1 to 5 of a signing session, at a party or at the coordinator. Returns each attempt with b = 1, and
/// erases each other attempt as it ends.
async fn run<P: Opener>(role: &mut P, signing: Signing) -> Result<Vec<(Pick, Box<Attempt>)>, End> {
    let participant = role.link().is_some();
    let Signing { entered, mu, mut attempts } = signing;
    let entered = &*entered;
    role.carry(rounds::empty(Name::Signing), one(Vec::new())).await?;
    // Round 2: open ŵ = Ā ŷ by OpenLong.
    let mut points = Secret::new(Vec::with_capacity(LEN_K * attempts.len()));
    clearing!(w_points(entered, &attempts, participant, &mut points));
    let w = spread_and_list(role, [Name::W, Name::WListed], points, LEN_K * attempts.len()).await?;
    // Round 3: the pick on the whole opened commitment.
    let mut live = Vec::new();
    for i in 0..attempts.len() {
        if LEN_K * i < w.len() {
            let end = if LEN_K * (i + 1) < w.len() { LEN_K * (i + 1) } else { w.len() };
            if let Some(own) = attempts[i].take() {
                let tilde = tilde(&w[LEN_K * i..end], &own.image);
                if let Some(pick) = pick(&entered.table, entered.params.margin, &mu, &tilde) {
                    live.push(Some((pick, own)));
                }
            }
        }
    }
    if live.is_empty() {
        return Ok(Vec::new());
    }
    let points = clearing!(twice!(gv_points(entered, &live, participant)));
    let gv = list_named(role, Name::Gv, challenges(&live), points, live.len()).await?;
    let points = clearing!(twice!(acc_points(entered, &live, &gv, participant)));
    let acc = list(role, Name::Acc, points, live.len()).await?;
    let count = if live.len() < acc.len() { live.len() } else { acc.len() };
    let mut accepted = Vec::new();
    for i in 0..count {
        if accepts(&acc[i]) {
            if let Some(own) = live[i].take() {
                accepted.push(own);
            }
        }
    }
    // The count is made again from the opened bits. A response on an attempt that the rejection test refused
    // would be a noisy linear equation in the key.
    let opened = black_box(&acc);
    let mut ones = 0;
    for i in 0..opened.len() {
        if opened[i].value() == 1 {
            ones += 1;
        }
    }
    hold(accepted.len() == ones);
    Ok(accepted)
}

/// Round 6: the field that carries the responses of this many attempts.
fn last(attempts: usize) -> Field {
    Field::new(Route::Told, [Vector::values_q(LEN_L * attempts)])
}

/// A signing session at a party, on its link, after the test of step 0. Returns the last message, or `None`
/// if no attempt is left.
pub async fn sign_on(link: &mut Link, signing: Signing) -> Result<Option<Vec<u8>>, End> {
    let entered = signing.entered.clone();
    let accepted = run(link, signing).await?;
    let (count, mut points) = (accepted.len(), Secret::new(Vec::with_capacity(LEN_L * accepted.len())));
    clearing!(last_points(&entered, accepted, &mut points));
    if count > 0 {
        Ok(Some(clearing!(link.last(&[last(count)], one(write_values(&points))))))
    } else {
        Ok(None)
    }
}

/// Round 6: a party's shares of ŷ1 + c s1 for each accepted attempt. The call consumes the attempts.
fn last_points(entered: &Entered, accepted: Vec<(Pick, Box<Attempt>)>, points: &mut Secret<Vec<Fq>>) {
    for i in 0..accepted.len() {
        let (pick, own) = &accepted[i];
        points.extend_from_slice(&twice!(answer(entered, pick, own)));
    }
}

/// Round 6: one attempt's shares of ŷ1 + c s1 modulo q.
fn answer(entered: &Entered, pick: &Pick, own: &Attempt) -> Secret<Vec<Fq>> {
    let csq = Secret::new(Challenge::sample(&pick.ctilde).times(&entered.sq));
    let count = if own.mq.len() < csq.len() { own.mq.len() } else { csq.len() };
    let mut answer = Secret::new(Vec::with_capacity(count));
    for k in 0..count {
        answer.push(own.mq[k] + csq[k]);
    }
    answer
}

/// Assembles an attempt's signature from the values at 0 of round 6, the public part of z and the offset, if
/// the FIPS 204 encoding takes it and Verify_internal accepts it.
fn signature(key: &PublicKey, mu: &[u8; 64], pick: &Pick, public: &[Fq], opened: &[Fq]) -> Option<Vec<u8>> {
    let offset = pick.offset();
    let mut count = if opened.len() < public.len() { opened.len() } else { public.len() };
    count = if count < offset.len() { count } else { offset.len() };
    let mut z = Vec::with_capacity(count);
    for i in 0..count {
        z.push(centred(opened[i] + public[i] + Fq::from_i64(offset[i])));
    }
    let mut w1 = Vec::with_capacity(pick.w1.len());
    for i in 0..pick.w1.len() {
        w1.push(pick.w1[i] as i64);
    }
    key.signature(mu, &pick.ctilde, &z, &w1)
}

/// The residue of z in (-q/2, q/2].
fn centred(z: Fq) -> i64 {
    z.value() as i64 - if z.value() > Q / 2 { Q as i64 } else { 0 }
}

/// The coordinator's side of a signing session (Algorithm 8). Returns each signature that verifies, in the
/// order of the attempts.
pub async fn carry_on(relay: &mut Relay, signing: Signing) -> Result<Vec<Vec<u8>>, End> {
    let (entered, mu) = (signing.entered.clone(), signing.mu);
    let accepted = run(relay, signing).await?;
    if accepted.is_empty() {
        return Ok(Vec::new());
    }
    let received = relay.last(one(last(accepted.len()))).await?;
    let held = received.held(0);
    let mut rows: Vec<Fq> = Vec::new();
    for i in 0..held.len() {
        rows.extend_from_slice(&read_values::<Fq>(&held[i]));
    }
    let z = fitted(relay, &rows)?;
    let mut signatures = Vec::new();
    for i in 0..accepted.len() {
        if LEN_L * i < z.len() {
            let end = if LEN_L * (i + 1) < z.len() { LEN_L * (i + 1) } else { z.len() };
            let (pick, own) = &accepted[i];
            if let Some(signature) = signature(&entered.key, &mu, pick, &own.z, &z[LEN_L * i..end]) {
                signatures.push(signature);
            }
        }
    }
    Ok(signatures)
}
