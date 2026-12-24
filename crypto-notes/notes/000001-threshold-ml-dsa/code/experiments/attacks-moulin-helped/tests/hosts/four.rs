//! The four rounds among the signers at places 0 to T - 1, with what the coordinator sees of them.
use crate::world::{Helped, Made, Record, World, message};
use mldsa::Poly;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::hash::{Digest, hash};
use moulin_core::pack::{Vector, read_values, write_values};
use moulin_core::pick::Pick;
use moulin_helped::coordinator::{FourRounds, Prepared};
use moulin_helped::deposit::{Ready, SHORT};
use moulin_helped::short::Short;
use moulin_majority::channel::Channel;
use moulin_majority::committee::{Task, counted};
use moulin_majority::coordinator::Turn;
use moulin_majority::prepare::placed;
use moulin_majority::sign::{Attempt, challenge};
use moulin_majority::suite::PAD;
use moulin_majority::wire::Reply;
use resets::algebra::inverse;

/// Values mod P and mod q.
pub type Both = (Vec<Fp>, Vec<Fq>);

/// A ready batch at the coordinator, with the public parts of w and z of each attempt, which it keeps.
pub struct Desk {
    pub ready: Ready,
    pub public: Vec<Option<[Vec<Fq>; 2]>>,
}

/// A recorded batch with no lie, the holders' last messages, and their batches.
pub fn prepared(w: &World, task: &Task) -> (Record, Desk, Vec<Option<Vec<u8>>>, Vec<Ready>) {
    let Made { record, desk, held, last } = w.honest::<Helped>(task, &[]);
    let public =
        desk.attempts.iter().map(|a| a.as_ref().map(|a| [a.image.clone(), a.public.clone()])).collect();
    let ready = Prepared::on(desk, &record.task).collect(&last).ok().unwrap();
    (record, Desk { ready, public }, last, held)
}

impl Desk {
    /// The challenge of attempt n on a message and a reported sum of round 1.
    pub fn pick(&self, n: u8, m: &[u8], w: &[Fq]) -> Option<Pick> {
        let blank = Attempt::handed(vec![], Default::default(), Default::default(), Default::default());
        let whole = plus(w, &self.public[n as usize].as_ref()?[0], 1);
        challenge(self.ready.batch(), &self.ready.batch().key.mu(m), &blank, &whole)
    }

    /// The contexts of the pads in rounds 1 and 2 of a phase on these attempts, after this sum of round 1.
    pub fn contexts(&self, numbers: &[u8], m: &[u8], w: &[Fq]) -> [Digest; 2] {
        let (batch, mut facts) = (self.ready.batch(), Vec::new());
        let first = batch.ch.branch(&counted(numbers), m, &[SHORT]).view;
        for (&n, w) in numbers.iter().zip(w.chunks(LEN_K)) {
            let Some(pick) = self.pick(n, m, w) else { continue };
            facts.extend([n].into_iter().chain(pick.c.map(|c| (c + 3) as u8 % 3)));
            facts.extend(write_values(&Vec::from_iter(pick.cc[..128].iter().map(|&x| Fp::from_i64(x)))));
            facts.extend(write_values(w));
        }
        facts.extend(write_values(&batch.difference));
        [first, hash("m/1/mask", &[&first, &facts, &write_values(w)])]
    }
}

/// The messages of each round by signer, the replies to rounds 1 to 3, and the signatures.
pub struct Phase {
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Vec<u8>>,
    pub signatures: Vec<Vec<u8>>,
}

/// Round 1 at these signers.
pub fn start(held: &mut [Ready], numbers: &[u8], m: &[u8]) -> (Vec<Short>, Vec<Vec<u8>>) {
    let request = held[0].batch().request(numbers, m, &[SHORT]);
    held.iter_mut().map(|ready| ready.sign_short(&request, m).unwrap()).unzip()
}

/// Their answers to a reply.
pub fn answers(all: &mut [Short], held: &mut [Ready], common: &[u8]) -> Vec<Vec<u8>> {
    let reply = Reply { common: common.to_vec(), private: vec![] }.shared();
    all.iter_mut().zip(held).map(|(p, ready)| message(&p.round(ready, &reply).unwrap())).collect()
}

/// A phase with no lie.
pub fn phase(desk: &mut Desk, set: &[u8], signers: &mut [Ready], numbers: &[u8], m: &[u8]) -> Phase {
    let mut rounds = FourRounds::start(&mut desk.ready, set, numbers, m).unwrap().0;
    let (mut all, first) = start(signers, numbers, m);
    let (mut sent, mut replies) = (vec![first], Vec::new());
    loop {
        let heard = Vec::from_iter((0..set.len()).map(|i| sent.last().unwrap().get(i).cloned()));
        match rounds.round(&desk.ready, &heard).ok().unwrap() {
            Turn::Done(signatures, _) => return Phase { sent, replies, signatures },
            Turn::Reply(reply) => {
                sent.push(answers(&mut all, signers, &reply.common));
                replies.push(reply.common);
            }
        }
    }
}

/// The values of a message or reply of round r on k attempts. Those mod P come first.
pub fn cut(r: usize, k: usize, bytes: &[u8]) -> Both {
    let (p, q) = bytes.split_at(Vector::values([0, 1, 4, LEN_L][r - 1] * k).len());
    (read_values(p), read_values(q))
}

/// Their bytes.
pub fn joined((p, q): &Both) -> Vec<u8> {
    [write_values(p), write_values(q)].concat()
}

pub fn plus<F: Scalar>(a: &[F], b: &[F], times: i64) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a + F::small(times) * b).collect()
}

/// The sum of the messages of round r.
pub fn sum(r: usize, k: usize, sent: &[Vec<u8>]) -> Both {
    sent.iter().map(|m| cut(r, k, m)).reduce(|a, b| (plus(&a.0, &b.0, 1), plus(&a.1, &b.1, 1))).unwrap()
}

/// The pad over these places that the disk of one place gives for a context.
pub fn pad<F: Scalar>(
    w: &World,
    task: &Task,
    place: usize,
    over: &[usize],
    on: &Digest,
    count: usize,
) -> Vec<F> {
    let mut pad = vec![F::ZERO; count];
    Channel::new(task.group.clone(), place, placed(&w.shares[place], &task.group))
        .mask(PAD, on, over, &mut pad);
    pad
}

/// x over d in R_q, polynomial by polynomial.
pub fn over(x: &[Fq], d: &[i64; 256]) -> Vec<Fq> {
    let poly = |x: &[Fq]| -> Poly { std::array::from_fn(|i| x[i].value()) };
    let d = inverse(&poly(&d.map(Fq::from_i64))).expect("a unit");
    x.chunks(256).flat_map(|x| mldsa::ring::multiply(&poly(x), &d).map(|v| Fq::reduce(v.into()))).collect()
}
