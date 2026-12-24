//! The pool's session on moulin-mpc: the nonces, three rounds of the engine, the program's rounds (one for each
//! stage of [Gates]), and the five rounds of the final check. Once the check has passed, each signer adds its shares of
//! zero under glaze/pads to its shares of E, mu, the MAC key and the MACs, and hands its coins to its signer of [glaze].
use glaze::centred::Name;
use glaze::session::{Coin, Group, Key, group_digest};
use mldsa::keccak::Xof;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Step as Move};
use moulin_mpc::error::{Abort, check};
use moulin_mpc::hash::Digest;
use moulin_mpc::parties::Side;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::rounds::{around, commitments, nonces, toss};
use moulin_mpc::session::{Coordinator, Next, Party, Session};
use moulin_mpc::task::{Kind, Task};

use crate::gates::Gates;
use crate::pads;
use crate::place::Placement;

/// The name of the design, with which the pool's tasks begin, so that its sessions stay apart from other designs'.
pub const DESIGN: [u8; 8] = *b"glaze/pl";

/// The longest chain that the proof covers, on plain rows and on centred ones.
const LONGEST_CHAIN: [usize; 2] = [22, 23];

/// A pool as its signers make it: the signer set (numbers from 0, rising), its attempts, and what the group fixes:
/// the length of the chain, the value far of a chain of ones, the digest of the public key, and the counts of signers
/// and parties that the set must meet.
#[derive(Clone, PartialEq, Eq)]
pub struct Request {
    set: Vec<usize>,
    attempts: usize,
    chain: usize,
    far: u64,
    group: [u8; 64],
    signers: usize,
    parties: usize,
    row: u8,
    name: Option<Name>,
}

impl Request {
    /// The request for blocks of the group's attempts a block, among this signer set.
    pub fn new(group: &Group, set: &[usize], blocks: usize) -> Self {
        // A count that does not fit a word is past the caps, and placement refuses it.
        let attempts = match blocks.checked_mul(group.per_block()) {
            Some(attempts) => attempts,
            None => usize::MAX,
        };
        Self {
            set: set.to_vec(),
            attempts,
            chain: group.row().chain,
            far: glaze::comb::far(group.derived().level, group.derived().window),
            group: group_digest(group),
            signers: group.row().signers,
            parties: group.row().n,
            row: group.row().number,
            name: group.name(),
        }
    }

    /// The signer set.
    pub fn set(&self) -> &[usize] {
        &self.set
    }

    /// The attempts of the pool.
    pub fn attempts(&self) -> usize {
        self.attempts
    }

    /// The task of the pool: the design's name, the group, the set as indices from 1, and a name that binds the
    /// attempts, the chain, far and the steering name. The request has a placement.
    fn task(&self) -> Task {
        let mut x = Xof::labelled(b"glaze/pool-task");
        x.absorb_string(&(self.attempts as u32).to_le_bytes());
        x.absorb_string(&(self.chain as u16).to_le_bytes());
        x.absorb_string(&self.far.to_le_bytes());
        if let Some(name) = &self.name {
            x.absorb_string(name);
        }
        let mut signers = Vec::with_capacity(self.set.len());
        for i in 0..self.set.len() {
            signers.push((self.set[i] + 1) as u8);
        }
        let (kind, name) = (Kind::Batch, Some(x.digest64()));
        Task { design: DESIGN, kind, attempts: 0, committee: self.group, signers, name, resharing: None }
    }

    /// The engine's reference seed, from the group: its escrow matrices are the key's.
    fn seed(&self) -> Digest {
        let mut x = Xof::labelled(b"glaze/engine-crs");
        x.absorb_string(&self.group);
        x.digest64()
    }

    /// The placement, if the set rises, has the row's count of signers, two or more, and names parties of the row
    /// below 128, if the chain is one that the proof covers, and if the pool fits the engine's caps.
    pub fn placement(&self) -> Result<Placement, Abort> {
        let longest = LONGEST_CHAIN[self.name.is_some() as usize];
        let mut fits = self.set.len() >= 2 && self.set.len() == self.signers && self.chain <= longest;
        for i in 0..self.set.len() {
            fits &= self.set[i] < 128 && self.set[i] < self.parties;
            fits &= i == 0 || self.set[i - 1] < self.set[i];
        }
        check(Abort::Task, fits)?;
        match Placement::new(self.attempts, self.chain) {
            Some(place) => Ok(place),
            None => Err(Abort::Task),
        }
    }

    /// Expands what the pool's session reads of the reference string.
    pub fn expand(&self, crs: &mut Crs) -> Result<(), Abort> {
        let place = self.placement()?;
        crs.expand_for(Some(self.seed()), &self.task().signers, place.layout());
        Ok(())
    }
}

/// What a signer holds once the session ends: its coins, which name the pool's id that the engine's last digest fixes,
/// the signer, and the set, key, chain and far of the request.
pub type Made = glaze::session::Coins;

/// The pool's id from the engine's digest after the final check, which every signer's nonce makes new.
fn pool_id(digest: &Digest) -> [u8; 32] {
    let mut d = glaze::draw::Draw::new("glaze/pool-id", &[digest]);
    d.key()
}

/// The round whose reply a session awaits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    /// The nonces and the engine's three rounds, by number.
    Engine(usize),
    /// The program's rounds.
    Program,
    /// The final check's rounds, by number.
    Check(usize),
}

/// What a signer needs after the check: its pair keys by place, for its shares of zero, and the request that its coins
/// name.
struct Own {
    pairs: Secret<Vec<u8>>,
    request: Request,
}

/// One pool's session at a signer, or at the coordinator, which holds no secret.
pub struct Pool<E> {
    channel: Channel,
    coins: Coins,
    prep: Prep<E>,
    gates: Gates,
    phase: Phase,
    own: Option<Own>,
    /// The coins, from the program's end on. Each is wiped when it is dropped.
    kept: Vec<Coin>,
}

impl<E: Engine> Pool<E> {
    fn new(channel: Channel, coins: Coins, place: &Placement, far: u64, own: Option<Own>) -> Self {
        let (prep, gates) = (Prep::new(place.layout()), Gates::new(place, far));
        Self { channel, coins, prep, gates, phase: Phase::Engine(0), own, kept: Vec::new() }
    }

    /// A signer's start on the coordinator's task, which must be the task of the request that the caller approved,
    /// for the group of the signer's key, with 64 fresh secret bytes. It gives the signer's first message, its nonce.
    pub fn party(
        crs: &Crs,
        key: &Key,
        request: &Request,
        task: &[u8],
        seed: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            let (place, expected) = (request.placement()?, request.task());
            expected.is(task)?;
            let mut at = request.set.len();
            for i in 0..request.set.len() {
                if request.set[i] == key.id {
                    at = i;
                }
            }
            let last = request.set[request.set.len() - 1];
            check(Abort::Task, at < request.set.len() && key.pairs.len() > last)?;
            // The share belongs to one public key and one signer set; a pool for another is refused.
            check(Abort::Task, key.group == request.group)?;
            check(Abort::Task, key.set == request.set && key.tested.row == request.row)?;
            check(Abort::Task, glaze::session::pairs_apart(&key.pairs, &key.set, key.id))?;
            check(Abort::Task, glaze::session::own_apart(&key.pairs, key.id))?;
            check(Abort::Task, crs.holds(Some(request.seed()), &expected.signers, place.layout()))?;
            let mut hedged = Secret::new([0u8; 64]);
            glaze::session::hedge(key, glaze::session::step::ENGINE, task, seed).fill(&mut hedged[..]);
            // The stream names the task and the party. Equal requests have one task, so only fresh bytes make it new.
            let mut stream = glaze::draw::Draw::new(
                "glaze/engine-coins",
                &[&hedged[..], &expected.write(), &(key.id as u16).to_le_bytes()],
            );
            let (mut secret, mut fresh) = (Secret::new([0u8; 64]), Secret::new([0u8; 64]));
            stream.fill(&mut secret[..]);
            stream.fill(&mut fresh[..]);
            let coins = Coins::new(&secret[..], &fresh);
            let first = Round::new(nonces(Side::Signers), vec![coins.nonce(&expected)]);
            let pairs = pads::by_place(&key.pairs, &request.set, at);
            let keys = pads::engine_keys(&pairs, at);
            let own = Own { pairs, request: request.clone() };
            let channel = Channel::party(expected, 0, at, keys, Some(request.seed()));
            Party::begin(Self::new(channel, coins, &place, request.far, Some(own)), first)
        })
    }

    /// The coordinator of a pool, and the task to send to the signers.
    pub fn coordinator(request: &Request) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        let (place, task) = (request.placement()?, request.task());
        let bytes = task.write();
        let channel = Channel::coordinator(task, 0, Some(request.seed()));
        let pool = Self::new(channel, Coins::none(), &place, request.far, None);
        Ok((Coordinator::begin(pool, Round::silent(nonces(Side::Signers))), bytes))
    }

    /// The engine's rounds 1 to 3, on the replies to the nonces, the upload and the joint key.
    fn engine(&mut self, crs: &Crs, number: usize, landed: Landed) -> Result<Round, Abort> {
        let (before, step) = match number {
            0 => (vec![commitments(3)], Move::Upload),
            1 => (vec![toss(1)], Move::JointKey),
            _ => (Vec::new(), Move::Multiply),
        };
        if number == 1 {
            self.prep.tosses.keep(&landed, 0);
        }
        let mut data = Vec::new();
        if self.channel.is_party {
            data = match number {
                0 => {
                    self.coins.derive(&self.channel.sid);
                    self.prep.upload(crs, &self.channel, &self.coins)?
                }
                1 => self.prep.key(&self.channel, &self.coins, &landed, 1)?,
                _ => self.prep.multiply(crs, &self.channel, &self.coins, &landed)?,
            };
        }
        let fields = around::<E>(before, step, self.prep.layout(), self.channel.parties.count(), Vec::new());
        self.phase = Phase::Engine(number + 1);
        Ok(Round::with_first(fields, data))
    }

    /// The program's next round of openings, or, once it has none, its outputs and the start of the final check.
    fn program(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::Program;
        if self.gates.stage(&mut self.prep.program)? {
            return Ok(self.prep.opening(&self.channel));
        }
        if self.channel.is_party {
            self.kept = self.gates.keep(&self.prep.program);
        }
        self.phase = Phase::Check(0);
        self.prep.final_check(0, crs, &self.channel, &mut self.coins, landed)
    }
}

impl<E: Engine> Session for Pool<E> {
    type Context = Crs;
    type AtParty = Made;
    type AtCoordinator = [u8; 32];

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        // Each call brings the reference string anew, and a signer's engine reads it.
        let held = crs.holds(self.channel.crs_seed, &self.channel.parties.signers, self.prep.layout());
        check(Abort::Task, !self.channel.is_party || held)?;
        let round = match self.phase {
            Phase::Engine(number) if number < 3 => self.engine(crs, number, landed)?,
            Phase::Engine(_) => {
                self.prep.take_products(&self.channel, &landed, 0)?;
                self.program(crs, landed)?
            }
            Phase::Program => {
                self.prep.program.receive(&landed.values(0));
                self.program(crs, landed)?
            }
            Phase::Check(number) if number + 1 == CHECK_ROUNDS => return Ok(Next::Done),
            Phase::Check(number) => {
                self.phase = Phase::Check(number + 1);
                self.prep.final_check(number + 1, crs, &self.channel, &mut self.coins, landed)?
            }
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.channel.parties.count(), sums)
    }

    /// The signer's coins, with its shares of zero, and the pool's id, once the final check has passed.
    fn party_result(&mut self) -> Result<Made, Abort> {
        let (mut coins, pool) = (core::mem::take(&mut self.kept), pool_id(&self.channel.digest));
        match &self.own {
            Some(Own { pairs, request: r }) => {
                pads::pad(&mut coins, pairs, self.channel.place, &r.set, &pool, &self.channel.sid);
                let party = r.set[self.channel.place];
                Ok(Made::new(pool, r.set.clone(), party, r.group, r.chain, r.far, r.name, coins))
            }
            None => Err(Abort::OutOfTurn),
        }
    }

    /// The pool's id, as the signers compute it.
    fn coordinator_result(&mut self) -> Result<[u8; 32], Abort> {
        Ok(pool_id(&self.channel.digest))
    }
}
