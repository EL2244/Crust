//! The deposit and both kinds of phase under a corrupt coordinator, and the judge.
use crate::batch::{Made, World};
use crate::deposit::{LONG, Long, Ready, SHORT, deposit_context, term_counts};
use crate::odd::{self, Builds};
use crate::short::Short;
use attacks_moulin_helped::at_zero;
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::hash::Digest;
use moulin_core::ntt::N;
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::pick::{OffsetTable, Pick};
use moulin_core::secret::Secret;
use moulin_core::shamir::{lagrange, numbers};
use moulin_core::statistic::{Gram, factors_on};
use moulin_majority::Step;
use moulin_majority::channel::{Channel, empty, entry, single};
use moulin_majority::coordinator::{Online, Turn};
use moulin_majority::open::{gathered, list, listed, own_symbols, spread, symbol_form};
use moulin_majority::sign::{Attempt, Batch, Spent, accept, challenge, image, response, statistic};
use moulin_majority::suite::{PAD, SIGN_ECHO};
use moulin_majority::wire::{Field, Reply, Route};

pub type Values = (Vec<Fp>, Vec<Fq>);

/// The same batch for another play.
pub fn copy(b: &Batch) -> Batch {
    fn secret<T: Copy + zeroize::DefaultIsZeroes>(x: &[T]) -> Secret<Vec<T>> {
        Secret::new(x.to_vec())
    }
    let attempt = |a: &Attempt| {
        let mut new =
            Attempt::handed(a.public.clone(), secret(&a.statistic), secret(&a.coin), secret(&a.mask));
        new.image = a.image.clone();
        Box::new(new)
    };
    Batch {
        ch: b.ch.rest(),
        key: b.key.clone(),
        table: OffsetTable::new(b.key.matrix()),
        params: b.params,
        difference: b.difference.clone(),
        gram: secret(&b.gram),
        s1: secret(&b.s1),
        attempts: b.attempts.iter().map(|a| a.as_deref().map(attempt)).collect(),
        extra: (secret(&b.extra.0), secret(&b.extra.1)),
    }
}

/// How far the party's point of v moves if it forms the first coefficient of the opened key less mask one higher.
pub fn moved(batch: &Batch, pick: &Pick, at: &Attempt) -> Fp {
    let one = Vec::from_iter((0..COORDINATES).map(|k| Fp::from_i64(i64::from(k < N))));
    let factors = factors_on(Gram::Scaled, &batch.params, &pick.c, &pick.cc, &one);
    Fp::dot(&factors[..COORDINATES], &at.statistic)
}

pub fn plus<F: Scalar>(a: &mut [F], sign: i64, b: &[F]) {
    a.iter_mut().zip(b).for_each(|(x, &y)| *x = *x + F::small(sign) * y);
}

/// Takes the pad of a cheater with an honest party off the cheater's context, and puts it on the honest one's. Contexts
/// are hashes of public values, which the adversary can form for each build.
fn pad_anew<F: Scalar>(cheater: &Channel, honest: usize, [own, other]: [&Digest; 2], sums: &mut [F]) {
    let mut old = vec![F::ZERO; sums.len()];
    cheater.mask(PAD, own, &[honest, cheater.me], &mut old);
    cheater.mask(PAD, other, &[honest, cheater.me], sums);
    plus(sums, -1, &old);
}

/// The values mod P and mod q of a message that holds p values mod P.
pub fn cut(p: usize, bytes: &[u8]) -> Values {
    let (first, second) = bytes.split_at(Vector::values(p).len());
    (read_values(first), read_values(second))
}

/// A batch after the deposit, at the coordinator and at each holder.
pub struct Scene {
    pub desk: Ready,
    pub held: Vec<Ready>,
}

/// The deposit on these builds, which stay installed.
pub fn deposit(w: &World, made: &mut Made, builds: Builds) -> Scene {
    odd::install(builds);
    let batches = Vec::from_iter(made.held.iter().map(|batch| odd::held(copy(batch))));
    let contexts = Vec::from_iter(batches.iter().map(deposit_context));
    let (held, terms): (Vec<_>, Vec<_>) = batches.into_iter().map(|b| Ready::deposit(b, &w.signers)).unzip();
    let wire =
        terms.into_iter().enumerate().map(|(i, term)| Some(made.parties[i].last(&held[i].batch.ch, term)));
    let (mut wire, group) = (Vec::from_iter(wire), &made.desk.ch.group);
    if made.chain.is_on() {
        wire = made.chain.open(group, &group.old, &group.olds(), &wire).ok().unwrap().messages;
    }
    let [p, q] = term_counts(made.desk.attempts.len(), w.signers.len());
    let mut sums = (vec![Fp::ZERO; p], vec![Fq::ZERO; q]);
    for i in (0..5).filter(|i| !w.places().contains(i)) {
        let term = cut(p, wire[i].as_ref().unwrap());
        plus(&mut sums.0, 1, &term.0);
        plus(&mut sums.1, 1, &term.1);
    }
    for (c, h) in w.corrupt.into_iter().flat_map(|c| w.honest.map(|h| (c, h))) {
        pad_anew(&made.held[c].ch, h, [&contexts[c], &contexts[h]], &mut sums.0);
        pad_anew(&made.held[c].ch, h, [&contexts[c], &contexts[h]], &mut sums.1);
    }
    let sums = (Secret::new(sums.0), Secret::new(sums.1));
    let desk =
        Ready::collected(odd::held(copy(&made.desk)), &group.old, &w.signers, Default::default(), sums);
    Scene { desk, held }
}

/// What the coordinator holds after a phase on one attempt: the pick, the reported w, the last sum mod q, and whether
/// a signature came.
pub struct Seen {
    pub pick: Pick,
    pub w: Vec<Fq>,
    pub z: Vec<Fq>,
    pub signature: Option<Vec<u8>>,
}

fn message<T>(step: Step<T>) -> Vec<u8> {
    let (Step::Send(message) | Step::Done(_, message)) = step;
    message
}

/// The signers after their first messages.
pub fn begin(w: &World, s: &mut Scene, numbers: &[u8], m: &[u8]) -> (Short, Vec<Short>, Vec<Vec<u8>>) {
    let request = s.desk.batch.request(numbers, m, &[SHORT]);
    let (all, sent) = w.places().into_iter().map(|i| s.held[i].sign_short(&request, m).unwrap()).unzip();
    (s.desk.opening(&request, m).unwrap().0, all, sent)
}

/// The sums of round r, with the coordinator's share.
pub fn sums(w: &World, s: &Scene, desk: &Short, all: &[Short], sent: &[Vec<u8>]) -> Values {
    let mut sums = (desk.last.0.to_vec(), desk.last.1.to_vec());
    for message in sent {
        let (p, q) = cut(sums.0.len(), message);
        plus(&mut sums.0, 1, &p);
        plus(&mut sums.1, 1, &q);
    }
    for c in all.iter().filter(|c| w.corrupt.contains(&c.ch.me)) {
        for h in all.iter().filter(|h| w.honest.contains(&h.ch.me)) {
            pad_anew(&s.held[c.ch.me].batch.ch, h.ch.me, [&c.context(), &h.context()], &mut sums.0);
            pad_anew(&s.held[c.ch.me].batch.ch, h.ch.me, [&c.context(), &h.context()], &mut sums.1);
        }
    }
    sums
}

/// The answers to a reply.
pub fn answer(s: &mut Scene, desk: &mut Short, all: &mut [Short], (p, q): &Values) -> Vec<Vec<u8>> {
    let reply = Reply { common: [write_values(p), write_values(q)].concat(), private: vec![] }.shared();
    desk.step(&s.desk, &reply).unwrap();
    all.iter_mut().map(|p| message(p.round(&mut s.held[p.ch.me], &reply).unwrap())).collect()
}

/// Four rounds on one attempt. The lie takes the round, the pick once it stands, and the sums. None if there is no pick.
pub fn four(
    w: &World,
    s: &mut Scene,
    number: u8,
    m: &[u8],
    lie: &dyn Fn(usize, Option<&Pick>, &mut Values),
) -> Option<Seen> {
    let (mut desk, mut all, mut sent) = begin(w, s, &[number], m);
    let mut told = Vec::new();
    for r in 1..4 {
        let mut sums = sums(w, s, &desk, &all, &sent);
        lie(r, desk.picked().first(), &mut sums);
        sent = answer(s, &mut desk, &mut all, &sums);
        told = if r == 1 { sums.1 } else { told };
        all.iter().chain([&desk]).all(|p| r == 3 || p.live() == 1).then_some(())?;
    }
    let last = sums(w, s, &desk, &all, &sent).0;
    let z = last.iter().map(|x| Fq::reduce(x.value())).collect();
    Some(Seen { pick: desk.picked().remove(0), w: told, z, signature: desk.signatures(&s.desk, &last).pop() })
}

/// A cheater in six rounds. It follows the protocol, but for its point of v, which it puts on the polynomial through
/// the honest points.
struct Cheater {
    spent: Spent,
    mu: [u8; 64],
    own: Secret<Vec<Fq>>,
    seen: Option<(Pick, Vec<Fq>)>,
}

impl Cheater {
    fn round(&mut self, w: &World, batch: &Batch, reply: &[u8], honest: &[Vec<u8>]) -> Option<Vec<u8>> {
        let (ch, at) = (&mut self.spent.ch, self.spent.live[0].as_ref().unwrap());
        let landed = ch.take(reply).unwrap();
        let message = match ch.round {
            2 => {
                let (message, own) = spread(ch, b"w", &image(&batch.key, &at.mask), LEN_K);
                self.own = own;
                message
            }
            3 => {
                let (symbols, form) =
                    (own_symbols(ch, &landed, &self.own), symbol_form::<Fq>(&ch.group, LEN_K));
                single(Field::echo(&ch.group, b"w listed", &[form]), entry(&symbols.unwrap()))
            }
            4 => {
                let opened = gathered::<Fq>(ch, &landed, LEN_K).unwrap();
                let pick = challenge(batch, &self.mu, at, &opened)?;
                let name = [b"gv".to_vec(), pick.c.map(|c| (c + 3) as u8 % 3).to_vec()].concat();
                let at = lagrange(&numbers(&ch.group.points(&w.honest)), Fp::small(ch.me as i64 + 1));
                let points = Vec::from_iter(honest.iter().map(|m| read_values::<Fp>(&m[..6])[0]));
                self.seen = Some((pick, opened));
                list(ch, &name, &[Fp::dot(&at, &points)], 1)
            }
            5 => list(ch, b"acc", &[accept(&batch.params, listed(ch, &landed, 0).unwrap()[0], at)], 1),
            _ => {
                (listed::<Fp>(ch, &landed, 0).unwrap()[0] == Fp::ONE).then_some(())?;
                let field =
                    Field::plain(&ch.group, Route::Tell, &ch.group.olds(), &[Vector::values_q(LEN_L)]);
                single(field, entry(&response(batch, &self.seen.as_ref().unwrap().0, at)))
            }
        };
        Some(ch.send(message))
    }
}

/// Six rounds on one attempt among all five holders. The response is empty if none leaves.
pub fn six(w: &World, s: &mut Scene, number: u8, m: &[u8]) -> Option<Seen> {
    let request = s.desk.batch.request(&[number], m, &[LONG]);
    let mut desk = Online::on(s.desk.signing(&request, m).unwrap().0, &[1, 2, 3, 4, 5]);
    let start = |i: usize| if w.places().contains(&i) { Ready::sign_long } else { Ready::help_long };
    let (mut all, mut sent): (Vec<Long>, Vec<_>) =
        w.honest.iter().map(|&i| start(i)(&mut s.held[i], &request, m).unwrap()).unzip();
    let (mut cheaters, mut more): (Vec<_>, Vec<_>) = (w.corrupt.iter())
        .map(|&c| {
            let mut spent = s.held[c].batch.spend(&request, m, &[LONG]).unwrap();
            let first = spent.ch.send(single(Field::echo(&spent.ch.group, SIGN_ECHO, &[]), empty()));
            (Cheater { spent, mu: w.on.key.mu(m), own: Secret::new(vec![]), seen: None }, Some(first))
        })
        .unzip();
    loop {
        let mut messages = vec![None; 5];
        w.honest.iter().zip(&sent).for_each(|(&i, message)| messages[i] = Some(message.clone()));
        w.corrupt.iter().zip(more).for_each(|(&c, message)| messages[c] = message);
        match desk.round(&s.desk.batch, &messages).ok().unwrap() {
            Turn::Reply(reply) => {
                let step =
                    |(p, &i): (&mut Long, &usize)| message(p.round(&mut s.held[i], &reply.to(i)).unwrap());
                sent = all.iter_mut().zip(&w.honest).map(step).collect();
                let step =
                    |(p, &c): (&mut Cheater, &usize)| p.round(w, &s.held[c].batch, &reply.to(c), &sent);
                more = cheaters.iter_mut().zip(&w.corrupt).map(step).collect();
            }
            Turn::Done(mut signatures, _) => {
                let ((pick, told), left) = (cheaters[0].seen.take()?, cheaters[0].spent.ch.round == 6);
                let rows = Vec::from_iter(sent.iter().map(|m| read_values::<Fq>(m)));
                let z = if left { opened(w, |k| rows[k].clone()) } else { vec![] };
                return Some(Seen { pick, w: told, z, signature: signatures.pop() });
            }
        }
    }
}

/// The values that three rows of points at the honest places fix.
fn opened<F: Scalar>(w: &World, row: impl Fn(usize) -> Vec<F>) -> Vec<F> {
    let rows = [0, 1, 2].map(row);
    at_zero(&w.honest.map(|i| i as u8 + 1), &rows.each_ref().map(|row| &row[..]))
}

/// The judge. It reads the honest points of an attempt as the crate holds them.
pub struct Truth<'a>(pub &'a World, pub &'a Made, pub u8);

impl Truth<'_> {
    fn open<F: Scalar>(&self, value: impl Fn(&Batch, &Attempt) -> Vec<F>) -> Vec<F> {
        let batch = |k: usize| &self.1.held[self.0.honest[k]];
        opened(self.0, |k| value(batch(k), batch(k).attempts[self.2 as usize].as_ref().unwrap()))
    }

    /// The value v for this challenge, on the true key.
    pub fn v(&self, pick: &Pick) -> Fp {
        let wrong = self.0.weight::<Fp>(&self.0.honest, self.0.honest[1]) * self.0.slip;
        self.open(|batch, at| vec![statistic(batch, pick, at)])[0] - wrong * self.moved(pick)
    }

    /// How far v moves if all holders form the opened key less mask one higher.
    pub fn moved(&self, pick: &Pick) -> Fp {
        self.open(|batch, at| vec![moved(batch, pick, at)])[0]
    }

    /// Whether the rejection test refuses the attempt, whether the last sum is its response, and whether the
    /// reported w is false.
    pub fn judge(&self, seen: &Seen) -> [bool; 3] {
        let v = self.v(&seen.pick);
        let b = self.open(|batch, at| vec![accept(&batch.params, v, at)])[0];
        let z = self.open(|batch, at| response(batch, &seen.pick, at).to_vec());
        let w = self.open(|batch, at| image(&batch.key, &at.mask).to_vec());
        assert!(b == Fp::ZERO || b == Fp::ONE);
        [b == Fp::ZERO, seen.z == z, seen.w != w]
    }
}
