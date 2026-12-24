//! The online phase: six rounds that spend attempts of one batch on one message.
//!
//! Round 1 binds the parties to the message and the attempts. Rounds 2 and 3 open w, from which all derive the
//! challenge. Round 4 opens the masked statistic v, round 5 the accept bit b, and round 6 the response of accepted attempts.
use moulin_core::field::{Fp, Fq, Q};
use moulin_core::fips::{Challenge, LEN_K, LEN_L, PublicKey};
use moulin_core::hash::{encode, spans};
use moulin_core::lift::phase;
use moulin_core::pack::Vector;
use moulin_core::params::Params;
use moulin_core::pick::{OffsetTable, Pick, pick};
use moulin_core::secret::Secret;
use moulin_core::statistic::{GRAM, Gram, MASKED_NOISE, admitted, factors_on};

use crate::channel::{Channel, Message, empty, entry, single};
use crate::committee::counted;
use crate::deal::Both;
use crate::open::{gathered, list, listed, own_symbols, spread, symbol_form};
use crate::suite::SIGN_ECHO;
use crate::wire::{Field, Landed, Route};
use crate::{Abort, Step, require};

/// A x1 + x2, for a vector x that faces both parts of the key.
pub fn image(key: &PublicKey, x: &[Fq]) -> Secret<Vec<Fq>> {
    let mut w = key.matrix().times(&x[..LEN_L]);
    for k in 0..LEN_K {
        w[k] = w[k] + x[LEN_L + k];
    }
    w
}

/// One prepared attempt, which must meet one message at most. This crate makes attempts, and its calls take them out of
/// the batch by value. The fields and the call handed are open to the crates above, which must not copy an attempt.
#[non_exhaustive]
pub struct Attempt {
    /// The public part of w.
    pub image: Vec<Fq>,
    /// The public part of the response. The coordinator adds what it alone knows.
    pub public: Vec<Fq>,
    /// The points that the statistic reads: the nonce by slots, and its correlation with the key's mask.
    pub statistic: Secret<Vec<Fp>>,
    /// The points of E + r and of the bits of r's cell.
    pub coin: Secret<Vec<Fp>>,
    /// The points of the secret part of the nonce mod q.
    pub mask: Secret<Vec<Fq>>,
}

impl Attempt {
    /// For a crate above this one in which another committee hands attempts over. The mask holds all of w, so the public
    /// part of w is 0.
    pub fn handed(
        public: Vec<Fq>,
        statistic: Secret<Vec<Fp>>,
        coin: Secret<Vec<Fp>>,
        mask: Secret<Vec<Fq>>,
    ) -> Self {
        Self { image: vec![Fq::ZERO; LEN_K], public, statistic, coin, mask }
    }
}

/// A ready batch. It lives in memory alone.
pub struct Batch {
    /// The channel among the holders.
    pub ch: Channel,
    /// The public key.
    pub key: PublicKey,
    /// The table for the choice of offsets.
    pub table: OffsetTable,
    /// The parameters of the signing step.
    pub params: Params,
    /// The key less its mask, by slots.
    pub difference: Vec<Fp>,
    /// The points of the key's autocorrelation.
    pub gram: Secret<Vec<Fp>>,
    /// The points of s1 mod q.
    pub s1: Secret<Vec<Fq>>,
    /// The attempts, where a void or spent one is None. They lie in boxes, as in prepare::Outputs.
    pub attempts: Vec<Option<Box<Attempt>>>,
    /// The points of the further kept values.
    pub extra: Both,
}

/// Attempts that have left their batch for one message, with their numbers, the channel of their phase and the message
/// representative mu. Only the calls that spend attempts form mu, from the key of the batch and this message:
///
/// ```
/// use moulin_majority::sign::{Signing, Spent};
/// fn start(spent: Spent) { let _ = Signing::start(spent); }
/// ```
///
/// ```compile_fail,E0616
/// fn set(spent: &mut moulin_majority::sign::Spent) { spent.mu = [0; 64]; }
/// ```
pub struct Spent {
    /// The channel.
    pub ch: Channel,
    /// The numbers.
    pub numbers: Vec<u8>,
    /// The attempts.
    pub live: Vec<Option<Box<Attempt>>>,
    pub(crate) mu: [u8; 64],
}

impl Batch {
    /// The numbers of the attempts that are neither void nor spent.
    pub fn left(&self) -> Vec<u8> {
        let mut left = Vec::new();
        for i in 0..self.attempts.len() {
            if self.attempts[i].is_some() {
                left.push(i as u8);
            }
        }
        left
    }

    /// Whether a byte numbers each attempt. A crate above cuts a larger batch into blocks before a phase.
    pub(crate) fn numbered(&self) -> bool {
        self.attempts.len() <= 256
    }

    /// The coordinator's request to spend these attempts on the message M' of FIPS 204. Majority Moulin names no kind.
    pub fn request(&self, numbers: &[u8], message: &[u8], kind: &[u8]) -> Vec<u8> {
        let mut request = encode(&[&self.ch.session, &counted(numbers), message]).to_vec();
        if !kind.is_empty() {
            request.extend_from_slice(&encode(&[kind]));
        }
        request
    }

    /// Round 1. The caller gives the message M' that it agrees to sign, which the request must name.
    pub fn sign(&mut self, request: &[u8], message: &[u8]) -> Result<(Signing, Vec<u8>), Abort> {
        ct::wiped!(131_072, { Ok(Signing::start(self.spend(request, message, &[])?)) })
    }

    /// Takes the attempts that the request names out of the batch, so that no other message can meet them. It refuses a
    /// message M' that starts with 255, which is kept for key files, and a batch of over 256 attempts.
    pub fn spend(&mut self, request: &[u8], message: &[u8], kind: &[u8]) -> Result<Spent, Abort> {
        let numbers = match spans(request, if kind.is_empty() { 3 } else { 4 }) {
            Some(parts) => parts[1].of(request).to_vec(),
            None => Vec::new(),
        };
        require(numbers.len() > 1 && self.request(&numbers[1..], message, kind) == request, Abort::Task)?;
        require(message.is_empty() || message[0] != 255, Abort::Task)?;
        require(self.numbered(), Abort::Task)?;
        let mut free = true;
        for i in 1..numbers.len() {
            let n = numbers[i] as usize;
            free = free
                && (i == 1 || numbers[i - 1] < numbers[i])
                && n < self.attempts.len()
                && self.attempts[n].is_some();
        }
        require(free, Abort::Task)?;
        let mut live = Vec::new();
        for i in 1..numbers.len() {
            live.push(self.attempts[numbers[i] as usize].take());
        }
        let (ch, numbers) = (self.ch.branch(&numbers, message, kind), numbers[1..].to_vec());
        Ok(Spent { ch, numbers, live, mu: self.key.mu(message) })
    }
}

/// The place of a pick. A pick takes 4 kB, so an empty place in line would hold as many old bytes of the stack.
type Picked = Option<Box<Pick>>;

fn boxed(pick: Option<Pick>) -> Picked {
    match pick {
        Some(pick) => Some(Box::new(pick)),
        None => None,
    }
}

/// A party's side of one online phase, or the coordinator's follower.
pub struct Signing {
    pub(crate) ch: Channel,
    mu: [u8; 64],
    /// The attempts that are still in the phase, and from round 4 on their challenges.
    live: Vec<Option<Box<Attempt>>>,
    picks: Vec<Picked>,
    own: Secret<Vec<Fq>>,
}

/// The party's point of v = theta + E + r, up to scale, which is linear once the challenge is public.
pub fn statistic(batch: &Batch, pick: &Pick, attempt: &Attempt) -> Fp {
    let factors = factors_on(Gram::Scaled, &batch.params, &pick.c, &pick.cc, &batch.difference);
    Fp::dot(&factors[..GRAM], &attempt.statistic)
        + Fp::dot(&factors[GRAM..MASKED_NOISE], &batch.gram)
        + attempt.coin[0]
}

/// The party's point of the accept bit: the sum of the bits of those cells that the opened v admits.
pub fn accept(params: &Params, v: Fp, attempt: &Attempt) -> Fp {
    let (admitted, mut sum) = (admitted(params, v), Fp::ZERO);
    for j in 0..admitted.len() {
        if admitted[j] {
            sum = sum + attempt.coin[1 + j];
        }
    }
    sum
}

impl Signing {
    /// Round 1, on spent attempts.
    pub fn start(spent: Spent) -> (Self, Vec<u8>) {
        let mut ch = spent.ch;
        let first = ch.send(single(Field::echo(&ch.group, SIGN_ECHO, &[]), empty()));
        (Self { ch, mu: spent.mu, live: spent.live, picks: Vec::new(), own: Secret::new(Vec::new()) }, first)
    }

    /// Keeps the attempts at the marked places. The others are erased.
    fn keep(&mut self, marks: &[bool]) {
        let (mut live, mut picks) = (Vec::new(), Vec::new());
        for i in 0..marks.len() {
            if marks[i] {
                live.push(self.live[i].take());
                picks.push(self.picks[i].take());
            }
        }
        (self.live, self.picks) = (live, picks);
    }

    /// The points for round 2, 4, 5 or 6, attempt by attempt, mod P and mod q. opened holds v in round 5.
    fn points(&self, batch: &Batch, opened: &[Fp]) -> (Secret<Vec<Fp>>, Secret<Vec<Fq>>) {
        let (mut p, mut q) = (Secret::new(Vec::new()), Secret::new(Vec::new()));
        for i in 0..if self.ch.is_party() { self.live.len() } else { 0 } {
            if let Some(attempt) = &self.live[i] {
                if self.ch.round == 2 {
                    q.extend_from_slice(&image(&batch.key, &attempt.mask));
                } else if self.ch.round == 5 {
                    p.push(accept(&batch.params, opened[i], attempt));
                } else if let Some(pick) = &self.picks[i] {
                    if self.ch.round == 4 {
                        p.push(statistic(batch, pick, attempt));
                    } else {
                        q.extend_from_slice(&response(batch, pick, attempt));
                    }
                }
            }
        }
        (p, q)
    }

    /// The challenge of each attempt, from the whole w. An attempt with no challenge that passes the filter ends. It
    /// gives the name of round 4's echo, which holds the challenges. The transcript fixes w, and so which attempts have one.
    fn pick(&mut self, batch: &Batch, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (w, mut marks, mut name) =
            (gathered::<Fq>(&self.ch, landed, LEN_K * self.live.len())?, Vec::new(), b"gv".to_vec());
        for i in 0..self.live.len() {
            self.picks.push(match &self.live[i] {
                Some(attempt) => boxed(challenge(batch, &self.mu, attempt, &w[LEN_K * i..LEN_K * (i + 1)])),
                None => None,
            });
            marks.push(self.picks[i].is_some());
            if let Some(pick) = &self.picks[i] {
                for k in 0..pick.c.len() {
                    name.push((pick.c[k] + 3) as u8 % 3);
                }
            }
        }
        self.keep(&marks);
        Ok(name)
    }

    /// Round 3: the party's symbols of w.
    fn symbols(&self, landed: &Landed) -> Result<Message, Abort> {
        let form = symbol_form::<Fq>(&self.ch.group, LEN_K * self.live.len());
        let symbols = own_symbols(&self.ch, landed, &self.own)?;
        Ok(single(Field::echo(&self.ch.group, b"w listed", &[form]), entry(&symbols)))
    }

    /// Round 6: the responses of the accepted attempts.
    fn respond(&mut self, batch: &Batch, landed: &Landed) -> Result<Message, Abort> {
        let (bits, mut marks) = (listed::<Fp>(&self.ch, landed, 0)?, Vec::new());
        for i in 0..bits.len() {
            marks.push(bits[i] == Fp::ONE);
        }
        self.keep(&marks);
        let form = [Vector::values_q(LEN_L * self.live.len())];
        let field = Field::plain(&self.ch.group, Route::Tell, &self.ch.group.olds(), &form);
        Ok(single(field, entry(&self.points(batch, &[]).1)))
    }

    /// Takes a reply and gives the next message. The phase ends with round 6, or earlier if no attempt is left.
    pub fn round(&mut self, batch: &Batch, incoming: &[u8]) -> Result<Step<()>, Abort> {
        ct::wiped!(131_072, {
            require(self.belongs(batch), Abort::Task)?;
            let landed = self.ch.take(incoming)?;
            let message = match self.ch.round {
                2 => {
                    let (message, own) =
                        spread(&self.ch, b"w", &self.points(batch, &[]).1, LEN_K * self.live.len());
                    self.own = own;
                    message
                }
                3 => self.symbols(&landed)?,
                4 => {
                    let name = self.pick(batch, &landed)?;
                    list(&self.ch, &name, &self.points(batch, &[]).0, self.live.len())
                }
                5 => list(
                    &self.ch,
                    b"acc",
                    &self.points(batch, &listed(&self.ch, &landed, 0)?).0,
                    self.live.len(),
                ),
                _ => self.respond(batch, &landed)?,
            };
            if self.live.is_empty() {
                return Ok(Step::Done((), Vec::new()));
            }
            let bytes = self.ch.send(message);
            if self.ch.round < 6 {
                return Ok(Step::Send(bytes));
            }
            if self.ch.is_party() {
                self.ch.close();
                self.keep(&[]);
            }
            Ok(Step::Done((), bytes))
        })
    }

    /// Whether the phase spends attempts of this batch.
    pub fn belongs(&self, batch: &Batch) -> bool {
        batch.ch.session == self.ch.session && batch.ch.me == self.ch.me
    }

    /// Ends a party's phase, and erases its attempts, points and keys. It then takes no reply.
    pub fn erase(&mut self) {
        ct::wiped!(131_072, {
            let mut ended = Channel::new(self.ch.group.clone(), self.ch.me, Secret::new(Vec::new()));
            ended.session = self.ch.session;
            self.ch = ended;
            self.live = Vec::new();
            self.picks = Vec::new();
            self.own = Secret::new(Vec::new());
        })
    }

    /// The count of attempts that are still in the phase.
    pub fn live(&self) -> usize {
        self.live.len()
    }

    /// At the coordinator: the signatures from the opened responses, for each that the verifier accepts.
    pub(crate) fn signatures(&self, batch: &Batch, opened: &[Fq]) -> Vec<Vec<u8>> {
        let mut signatures = Vec::new();
        for i in 0..self.live.len() {
            if let (Some(attempt), Some(pick)) = (&self.live[i], &self.picks[i]) {
                let opened = &opened[LEN_L * i..LEN_L * (i + 1)];
                if let Some(signature) = signature(batch, &self.mu, pick, attempt, opened) {
                    signatures.push(signature);
                }
            }
        }
        signatures
    }
}

/// The offset and the challenge of an attempt, from the opened part of w, if one passes the filter.
pub fn challenge(batch: &Batch, mu: &[u8; 64], attempt: &Attempt, opened: &[Fq]) -> Option<Pick> {
    let mut phases = Vec::with_capacity(LEN_K);
    for k in 0..LEN_K {
        phases.push(phase(opened[k] + attempt.image[k]));
    }
    pick(&batch.table, batch.params.margin, mu, &phases)
}

/// The signature from the opened part of the response, if the verifier accepts it.
pub fn signature(
    batch: &Batch,
    mu: &[u8; 64],
    pick: &Pick,
    attempt: &Attempt,
    opened: &[Fq],
) -> Option<Vec<u8>> {
    let (shift, mut z, mut w1) = (pick.offset(), Vec::new(), Vec::new());
    for k in 0..LEN_L {
        let x = (opened[k] + attempt.public[k] + Fq::from_i64(shift[k])).value();
        z.push(x as i64 - if x > Q / 2 { Q as i64 } else { 0 });
    }
    for k in 0..LEN_K {
        w1.push(pick.w1[k] as i64);
    }
    batch.key.signature(mu, &pick.ctilde, &z, &w1)
}

/// The party's points of the secret part of z = y + c s1.
pub fn response(batch: &Batch, pick: &Pick, attempt: &Attempt) -> Secret<Vec<Fq>> {
    let mut z = Secret::new(Challenge::of(&pick.c).times(&batch.s1));
    for k in 0..LEN_L {
        z[k] = z[k] + attempt.mask[k];
    }
    z
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_empty_place_of_an_attempt_or_a_pick_leaves_nothing_to_wipe() {
        fn place<S, T>(_: fn(&S) -> &Vec<T>) -> usize {
            size_of::<T>()
        }
        let places = [
            place(|batch: &super::Batch| &batch.attempts),
            place(|spent: &super::Spent| &spent.live),
            place(|phase: &super::Signing| &phase.live),
            place(|phase: &super::Signing| &phase.picks),
        ];
        assert_eq!(places, [size_of::<usize>(); 4]);
    }
}
