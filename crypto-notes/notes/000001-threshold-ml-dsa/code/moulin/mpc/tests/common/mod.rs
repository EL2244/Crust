//! The smallest session on this crate: the parties draw two shared random values, open them with their product, and
//! run the final check. It shows how a design lays its rounds. The demo, the tests and the benchmark share it.
#![allow(dead_code)]
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Step as Move};
use moulin_mpc::error::Abort;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::parties::Side;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::program::Wire;
use moulin_mpc::rounds::{around, commitments, nonces, toss};
use moulin_mpc::session::{Coordinator, Next, Party, Session, Step};
use moulin_mpc::task::{Kind, Task};

/// The design's name, with which its tasks begin.
const DESIGN: [u8; 8] = *b"products";

pub struct Product<E> {
    channel: Channel,
    coins: Coins,
    prep: Prep<E>,
    /// The number of the round whose reply comes next.
    round: usize,
    opened: Vec<Fp>,
}

/// Two ciphertexts and their pair, with the three tosses of the engine.
fn layout() -> Layout {
    Layout::new(2, &[[0, 1]], &[], 3, 0)
}

fn task(n: usize) -> Task {
    let signers = (1..=n as u8).collect();
    let (kind, name) = (Kind::Batch, Some([2; 64]));
    Task { design: DESIGN, kind, attempts: 0, committee: [1; 64], signers, name, resharing: None }
}

impl<E: Engine> Product<E> {
    fn new(channel: Channel, coins: Coins) -> Self {
        Self { channel, coins, prep: Prep::new(&layout()), round: 0, opened: Vec::new() }
    }

    /// Rounds 1 to 3, which are the engine's.
    fn engine(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let (channel, mut data) = (&self.channel, Vec::new());
        let (before, step) = match self.round {
            0 => (vec![commitments(3)], Move::Upload),
            1 => (vec![toss(1)], Move::JointKey),
            _ => (Vec::new(), Move::Multiply),
        };
        if self.round == 1 {
            self.prep.tosses.keep(&landed, 0);
        }
        if channel.is_party {
            data = match self.round {
                0 => {
                    self.coins.derive(&channel.sid);
                    self.prep.upload(crs, channel, &self.coins)?
                }
                1 => self.prep.key(channel, &self.coins, &landed, 1)?,
                _ => self.prep.multiply(crs, channel, &self.coins, &landed)?,
            };
        }
        let fields = around::<E>(before, step, self.prep.layout(), channel.parties.count(), Vec::new());
        Ok(Round::with_first(fields, data))
    }

    /// Round 4, the program's one opening.
    fn open(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.prep.take_products(&self.channel, &landed, 0)?;
        let product = self.prep.layout().product(0, SLOTS);
        let wires = self.prep.program.list(&[0, SLOTS, product].map(Wire::slot));
        self.prep.program.open(wires);
        Ok(self.prep.opening(&self.channel))
    }
}

impl<E: Engine> Session for Product<E> {
    type Context = Crs;
    type AtParty = Vec<Fp>;
    type AtCoordinator = Vec<Fp>;

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn served(&self, crs: &Crs) -> bool {
        crs.holds(None, &self.channel.parties.signers, self.prep.layout())
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        let round = match self.round {
            0..3 => self.engine(crs, landed)?,
            3 => self.open(landed)?,
            r if r == 4 + CHECK_ROUNDS => return Ok(Next::Done),
            r => {
                if r == 4 {
                    self.opened = landed.values(0);
                    self.prep.program.receive(&self.opened);
                }
                self.prep.final_check(r - 4, crs, &self.channel, &mut self.coins, landed)?
            }
        };
        self.round += 1;
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.channel.parties.count(), sums)
    }

    fn party_result(&mut self) -> Result<Vec<Fp>, Abort> {
        Ok(self.opened.clone())
    }

    fn coordinator_result(&mut self) -> Result<Vec<Fp>, Abort> {
        Ok(self.opened.clone())
    }
}

/// A party on the task that it expects. Pair keys come from the seeds, in place of a key exchange.
pub fn party<E: Engine>(
    i: usize,
    n: usize,
    bytes: &[u8],
    seeds: Seeds,
) -> Result<(Party<Product<E>>, Vec<u8>), Abort> {
    let task = task(n);
    task.is(bytes)?;
    let keys = (0..n).flat_map(|j| seeds.get::<32>("pair", i.min(j), i.max(j) as u64));
    let coins = Coins::new(&seeds.get::<64>("coins", i, 0), &seeds.get("fresh", i, 0));
    let first = Round::new(nonces(Side::Signers), vec![coins.nonce(&task)]);
    Party::begin(Product::new(Channel::party(task, 0, i, Secret::new(keys.collect()), None), coins), first)
}

fn why(e: impl core::fmt::Debug) -> String {
    format!("{e:?}")
}

/// The reference string of a session of n parties.
pub fn crs(n: usize) -> Crs {
    let mut crs = Crs::new();
    crs.expand_for(None, &task(n).signers, &layout());
    crs
}

/// The coordinator, and the bytes of its task.
pub fn open<E: Engine>(n: usize) -> (Coordinator<Product<E>>, Vec<u8>) {
    let session = Product::<E>::new(Channel::coordinator(task(n), 0, None), Coins::none());
    (Coordinator::begin(session, Round::silent(nonces(Side::Signers))), task(n).write())
}

/// One session of n parties on fixed seeds. It gives x, y and their product, once all parties have passed the check.
pub fn run<E: Engine + Send>(meter: &mut Meter, n: usize, seeds: Seeds) -> Result<Vec<Fp>, String> {
    let (crs, ids) = (crs(n), Vec::from_iter(0..n));
    meter.begin(Phase::Offline);
    let (mut coordinator, task) = open::<E>(n);
    let start = |i, (), task: &[u8]| party::<E>(i, n, task, seeds);
    let started = all(meter.round_by_value(&ids, vec![(); n], To::All(&task), start));
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = started.map_err(why)?.into_iter().unzip();
    loop {
        for (place, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(place, message)).map_err(why)?;
        }
        let turn = meter.coordinator(|| coordinator.close(&crs)).map_err(why)?;
        let replies = Vec::from_iter(ids.iter().map(|&place| turn.replies.to(place)));
        if turn.done.is_some() {
            let end = |_, party: &mut Party<Product<E>>, reply: &[u8]| match party.round(&crs, reply)? {
                Step::Done(values) => Ok(values),
                _ => Err(Abort::OutOfTurn),
            };
            let values = all(meter.deliver(&ids, &mut parties, To::Each(&replies), end)).map_err(why)?;
            assert!(values.iter().all(|v| *v == values[0] && v[0] * v[1] == v[2]), "a false product passed");
            return Ok(values[0].clone());
        }
        let step = |_, party: &mut Party<Product<E>>, reply: &[u8]| match party.round(&crs, reply)? {
            Step::Send(message) => Ok(message),
            _ => Err(Abort::OutOfTurn),
        };
        messages = all(meter.round(&ids, &mut parties, To::Each(&replies), step)).map_err(why)?;
    }
}
