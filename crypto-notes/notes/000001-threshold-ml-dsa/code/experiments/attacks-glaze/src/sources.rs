//! The engine of a pool as its coordinator sees it (section 7 of specs/glaze.md), and what a second start on the same
//! 64 bytes shows there. Places number the members of the signer set.
use crate::plain::World;
use glaze::draw::Draw;
use glaze::params::UNITS_PER_LN2;
use glaze::session::{Coin, Coins, Key};
use glaze::tables::COMB;
use glaze_engine::place::{INDEX, Sign};
use glaze_engine::{DESIGN, Pool, Request};
use glaze_proof::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Lattice, Step as Move};
use moulin_mpc::error::Abort;
use moulin_mpc::parties::{Parties, Side};
use moulin_mpc::ring::{Factor, I192, Modulus, N, PRIMES, Residues, slots};
use moulin_mpc::session::Step;
use moulin_mpc::task::Task;
use moulin_mpc::wire::{Vector, len, read_long};
use moulin_mpc::{labels, rounds};
use std::ops::Range;

/// A request for a pool, with its task and its reference string.
pub struct Desk {
    /// The request.
    pub request: Request,
    /// Its blocks.
    pub blocks: usize,
    chain: usize,
    far: u64,
    crs: Crs,
    task: Vec<u8>,
}

/// A round: the message of each place, and the common and the private parts of the reply.
pub struct Round {
    /// The messages.
    pub sent: Vec<Vec<u8>>,
    /// The common part.
    pub common: Vec<u8>,
    /// The private parts.
    pub private: Vec<Vec<u8>>,
}

/// A session that has ended.
pub struct Session {
    /// What the coordinator saw and sent.
    pub rounds: Vec<Round>,
    /// The pool id.
    pub id: [u8; 32],
    /// The coins that each place holds.
    pub coins: Vec<Coins>,
}

/// The message of round 2, which ends in the key step, with the two replies that its pads read.
pub struct Step2 {
    /// The listed nonces.
    pub nonces: Vec<u8>,
    /// The reply to the upload.
    pub reply: Vec<u8>,
    /// The message.
    pub message: Vec<u8>,
}

impl Step2 {
    /// That of a place in a recorded session.
    pub fn recorded(rounds: &[Round], place: usize) -> Step2 {
        let (nonces, reply) = (rounds[0].common.clone(), rounds[1].common.clone());
        Step2 { nonces, reply, message: rounds[2].sent[place].clone() }
    }
}

/// E, mu and the MAC key of an attempt.
pub type Values = (Fp, [Fp; 4], [Fp; 3]);

/// The values of each attempt, as the sums of these shares.
pub fn values(shares: &[Vec<Coin>]) -> Vec<Values> {
    let sum = |k: usize, f: &dyn Fn(&Coin) -> Fp| shares.iter().fold(Fp::ZERO, |x, own| x + f(&own[k]));
    let one = |k| {
        let mu = std::array::from_fn(|j| sum(k, &|c| c.mu[j]));
        (sum(k, &|c| c.e), mu, std::array::from_fn(|l| sum(k, &|c| c.key[l])))
    };
    (0..shares[0].len()).map(one).collect()
}

/// A copy of the shares in coins, for their corrupt holder or for a judge.
pub fn read(coins: &mut Coins) -> Vec<Coin> {
    crate::honest::copy_coins(coins.shares_mut())
}

/// The amount by which the false reply moves the summed field Kb.
const SHIFT: u32 = 60;
/// The low bits that the key step drops, and the bits that stay.
const CUT: (u32, u32) = (41, 77);

impl Desk {
    /// The request for so many blocks among the signer set.
    pub fn new(w: &World, blocks: usize) -> Desk {
        let (request, mut crs) = (Request::new(&w.group, &w.set, blocks), Crs::new());
        request.expand(&mut crs).expect("a request within the caps");
        let task = Pool::<Lattice>::coordinator(&request).expect("a task").1;
        let far = glaze::comb::far(w.group.derived().level, w.group.derived().window);
        Desk { request, blocks, chain: w.group.row().chain, far, crs, task }
    }

    /// The first message of a start, which is the nonce.
    pub fn nonce(&self, key: &Key, bytes: &[u8; 64]) -> Vec<u8> {
        Pool::<Lattice>::party(&self.crs, key, &self.request, &self.task, bytes).expect("a start").1
    }

    /// A session under true replies, on the key and the 64 bytes of each place.
    pub fn session<E: Engine + Send>(&self, keys: &[&Key], bytes: &[[u8; 64]]) -> Result<Session, Abort> {
        let (crs, mut desk) = (&self.crs, Pool::<E>::coordinator(&self.request)?.0);
        let (mut parties, mut sent, mut rounds) = (Vec::new(), Vec::new(), Vec::new());
        for (key, bytes) in keys.iter().zip(bytes) {
            let (party, first) = Pool::<E>::party(crs, key, &self.request, &self.task, bytes)?;
            parties.push(party);
            sent.push(first);
        }
        loop {
            sent.iter().enumerate().try_for_each(|(place, message)| desk.take(place, message))?;
            let turn = desk.close(crs)?;
            let replies = &turn.replies;
            let steps: Vec<_> = std::thread::scope(|scope| {
                let runs = parties.iter_mut().enumerate();
                let runs: Vec<_> =
                    runs.map(|(i, party)| scope.spawn(move || party.round(crs, &replies.to(i)))).collect();
                runs.into_iter().map(|run| run.join().expect("a round ends")).collect()
            });
            let private = (0..keys.len()).map(|i| replies.private(i).to_vec()).collect();
            rounds.push(Round { sent, common: replies.common(0).to_vec(), private });
            let mut coins = Vec::new();
            sent = Vec::new();
            for step in steps {
                match step? {
                    Step::Send(message) => sent.push(message),
                    Step::Done(made) => coins.push(made),
                    _ => return Err(Abort::OutOfTurn),
                }
            }
            if let Some(id) = turn.done {
                return Ok(Session { rounds, id, coins });
            }
        }
    }

    /// A new start of one place, which gets the recorded replies. It gives the coins.
    pub fn replay<E: Engine>(
        &self,
        rounds: &[Round],
        place: usize,
        key: &Key,
        bytes: &[u8; 64],
    ) -> Result<Coins, Abort> {
        let mut party = Pool::<E>::party(&self.crs, key, &self.request, &self.task, bytes)?.0;
        for round in rounds {
            if let Step::Done(coins) =
                party.round(&self.crs, &[&round.common[..], &round.private[place]].concat())?
            {
                return Ok(coins);
            }
        }
        Err(Abort::OutOfTurn)
    }

    fn parties(&self) -> (Task, Parties) {
        let task = Task::read(DESIGN, &self.task).expect("the task reads");
        let parties = Parties::of(&task, 0);
        (task, parties)
    }

    /// Where field i of the upload lies in the common part of its reply. The commitments to the tosses and the field Ua
    /// come first, then the ciphertexts, Ka and Kb.
    fn in_upload(&self, i: usize) -> Range<usize> {
        let (place, parties) = (self.request.placement().expect("a placement"), self.parties().1);
        let before = vec![rounds::commitments(3)];
        let fields = rounds::around::<Lattice>(before, Move::Upload, place.layout(), parties.count(), vec![]);
        let start: usize = fields[..i].iter().map(|f| len(&f.common_in(&parties))).sum();
        start..start + len(&fields[i].common_in(&parties))
    }

    fn ciphertexts(&self) -> usize {
        self.request.placement().expect("a placement").layout().ciphertexts()
    }

    /// The reply to the upload with 2^60 added to the sum Kb. A key step holds Kb times the secret of its sender.
    fn false_reply(&self, rounds: &[Round]) -> Vec<u8> {
        let (at, mut reply) = (self.in_upload(3 + self.ciphertexts()), rounds[1].common.clone());
        let (mut kb, mut by) = (Residues::read(Modulus::Q2, N, &reply[at.clone()]), vec![0; N]);
        by[0] = 1 << SHIFT;
        kb.add_integers(&by);
        reply[at].copy_from_slice(&kb.write());
        reply
    }

    /// A new start on the lattice engine, up to its key step. It gets the recorded nonces and the false reply, each
    /// with its own entries at its place.
    pub fn again(&self, rounds: &[Round], place: usize, key: &Key, bytes: &[u8; 64]) -> Result<Step2, Abort> {
        let (mut party, nonce) = Pool::<Lattice>::party(&self.crs, key, &self.request, &self.task, bytes)?;
        let (mut nonces, mut reply) = (rounds[0].common.clone(), self.false_reply(rounds));
        nonces[64 * place..64 * (place + 1)].copy_from_slice(&nonce);
        let Step::Send(upload) = party.round(&self.crs, &nonces)? else { return Err(Abort::OutOfTurn) };
        let mut from = 0;
        for listed in [self.in_upload(0), self.in_upload(1)] {
            let size = listed.len() / rounds[0].sent.len();
            reply[listed.start + size * place..][..size].copy_from_slice(&upload[from..from + size]);
            from += size;
        }
        let Step::Send(message) = party.round(&self.crs, &reply)? else { return Err(Abort::OutOfTurn) };
        Ok(Step2 { nonces, reply, message })
    }

    /// The key step of a place, less its pads with the places whose pair keys are given.
    pub fn key_step(&self, step: &Step2, place: usize, pairs: &[(usize, [u8; 32])]) -> Residues {
        let form = Vector::integers(N, CUT.1);
        let cut = read_long(form, &step.message[step.message.len() - form.len()..]);
        let mut x = Residues::of_wide(Modulus::Q2, &cut.iter().map(|&v| v as i128).collect::<Vec<_>>());
        x.scale(I192::pow2(CUT.0));
        let (task, parties) = self.parties();
        let mut view = Channel::party(task, 0, place, Secret::new(vec![0; 32 * parties.count()]), None);
        view.absorb(&Landed::whole(rounds::nonces(Side::Signers), parties.clone(), step.nonces.clone()));
        view.absorb(&Landed::whole(Vec::new(), parties, step.reply.clone()));
        for (other, pair) in pairs {
            view.set_key(*other, &Draw::new("glaze/engine-pair", &[pair]).key());
            let input = [2u16.to_le_bytes().to_vec(), view.digest.to_vec()];
            let mut stream = view.zero_stream(*other, labels::PREP, &input);
            for g in 0..3 {
                for v in x.row_mut(g) {
                    let pad = PRIMES[g].draw(&mut stream);
                    *v = if *other < place { PRIMES[g].add(*v, pad) } else { PRIMES[g].sub(*v, pad) };
                }
            }
        }
        x
    }

    /// The values of each attempt, from the summed ciphertexts of the upload and the sum of the secrets of all places.
    pub fn opened(&self, rounds: &[Round], secret: &[i64]) -> Vec<Values> {
        let (place, sk) = (self.request.placement().expect("a placement"), Factor::new(N, secret, 10));
        let mut all = Vec::new();
        for k in 0..self.ciphertexts() {
            // A ciphertext is a multiple of prime 0 and travels divided by it.
            let rest = Residues::read(Modulus::Rest, N, &rounds[1].common[self.in_upload(2 + k)]);
            let mut ct = Residues::zero(Modulus::Q1, N);
            (1..4).for_each(|g| ct.row_mut(g).copy_from_slice(rest.row(g)));
            ct.scale(I192::from_i64(PRIMES[0].value as i64));
            ct.sub(&self.crs.a(k).times(&sk));
            let phase: Vec<i64> = (0..N).map(|i| ct.centred(i).low_i64()).collect();
            all.extend(slots(&phase).iter().map(|x| Fp::new(x.value())));
        }
        // A sign is a slot over the root of its square that lies below P / 2.
        let bit = |sign, k| all[place.sign(sign, k)].centered() > 0;
        let one = |k| {
            let ones = (0..self.chain).take_while(|&i| bit(Sign::Chain(i), k)).count();
            let j: usize = (0..INDEX).map(|i| usize::from(bit(Sign::Index(i), k)) << i).sum();
            let top = if ones == self.chain { self.far } else { ones as u64 * UNITS_PER_LN2 };
            let mu = std::array::from_fn(|v| all[place.mask(k, v + 1).0]);
            (Fp::new(top) + Fp::new(COMB[j]), mu, std::array::from_fn(|l| all[place.key(k, false, l)]))
        };
        (0..place.attempts).map(one).collect()
    }
}

/// The sum of the secrets of some places, from the sums of their key steps on the false and on the true reply. It is
/// None unless the difference is 2^60 times a short element, up to the rounding of the steps.
pub fn secret(on_false: &[Residues], on_true: &[Residues]) -> Option<Vec<i64>> {
    let mut moved = Residues::zero(Modulus::Q2, N);
    on_false.iter().for_each(|x| moved.add(x));
    on_true.iter().for_each(|x| moved.sub(x));
    let one = |i| {
        let x = moved.centred(i).low_i128();
        let s = (x + (1 << (SHIFT - 1))) >> SHIFT;
        (s.abs() < 1 << 10 && (x - (s << SHIFT)).abs() < 1 << 46).then_some(s as i64)
    };
    (0..N).map(one).collect()
}
