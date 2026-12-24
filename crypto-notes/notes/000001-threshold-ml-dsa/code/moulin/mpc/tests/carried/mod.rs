//! A small session for an engine with carries: four pairs, of which pair 1 opens whole, pair 2 opens in part and
//! pair 3 enters no opening.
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
use moulin_mpc::labels::PREP;
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::parties::Side;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::program::Wire;
use moulin_mpc::rounds::{around, commitments, nonces, toss};
use moulin_mpc::session::{Coordinator, Next, Party, Session, Step};
use moulin_mpc::task::{Kind, Task};

/// The meter's step in which round 3 leaves, and the one in which its reply comes.
pub const ROUND: usize = 3;
pub const REPLY: usize = 4;
/// The digits of a message, the opened slots, and the carries of place 0 among three parties.
pub const DIGITS: usize = 4 * SLOTS;
pub const OPENED: usize = SLOTS + 195;
pub const CARRIES: usize = 2 * SLOTS;

/// What a party saw: the opened values, two opened squares, its share of zero under prep, 3 and its digest, and
/// whether its shares at opened slots are zero.
#[derive(Clone, Debug, Default)]
pub struct Seen {
    pub opened: Vec<Fp>,
    pub squares: [Fp; 2],
    pub pad: Vec<Fp>,
    pub zero_at_opened: bool,
}

pub struct Products<E> {
    channel: Channel,
    coins: Coins,
    prep: Prep<E>,
    round: usize,
    seen: Seen,
}

pub fn layout() -> Layout {
    Layout::new(3, &[[0, 1], [1, 1], [2, 2], [0, 2]], &[(1, 0..SLOTS), (2, 5..100), (2, 200..300)], 3, 0)
}

fn task(n: usize) -> Task {
    let (kind, name, signers) = (Kind::Batch, Some([2; 64]), (1..=n as u8).collect());
    Task { design: *b"carries ", kind, attempts: 0, committee: [1; 64], signers, name, resharing: None }
}

impl<E: Engine> Products<E> {
    fn new(channel: Channel, coins: Coins) -> Self {
        Self { channel, coins, prep: Prep::named(&layout()), round: 0, seen: Seen::default() }
    }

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
        if self.round == 2 {
            self.seen.pad = vec![Fp::ZERO; OPENED];
            channel.add_zero(PREP, &[vec![3, 0], channel.digest.to_vec()], &mut self.seen.pad);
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

    /// Round 4 opens two factors with their product, a value with its hidden square, and two sources.
    fn open(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.prep.take_products(&self.channel, &landed, 0)?;
        let (layout, program) = (layout(), &mut self.prep.program);
        let mut shown = layout.shown_ranges().iter().cloned().flatten();
        self.seen.zero_at_opened = shown.all(|place| program.share(Wire::slot(place)) == Fp::ZERO);
        let (hidden, sources) = (2 * SLOTS + 150, [SLOTS + 7, 2 * SLOTS + 250]);
        self.seen.squares = sources.map(|place| program.opened_product(layout.square(place)));
        let places =
            [0, SLOTS, layout.product(0, SLOTS), hidden, layout.square(hidden), sources[0], sources[1]];
        let wires = program.list(&places.map(Wire::slot));
        program.open(wires);
        Ok(self.prep.opening(&self.channel))
    }
}

impl<E: Engine> Session for Products<E> {
    type Context = Crs;
    type AtParty = Seen;
    type AtCoordinator = ();

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        let round = match self.round {
            0..3 => self.engine(crs, landed)?,
            3 => self.open(landed)?,
            r if r == 4 + CHECK_ROUNDS => return Ok(Next::Done),
            r => {
                if r == 4 {
                    self.seen.opened = landed.values(0);
                    self.prep.program.receive(&self.seen.opened);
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

    fn party_result(&mut self) -> Result<Seen, Abort> {
        Ok(self.seen.clone())
    }

    fn coordinator_result(&mut self) -> Result<(), Abort> {
        Ok(())
    }
}

fn party<E: Engine>(
    i: usize,
    n: usize,
    bytes: &[u8],
    seeds: Seeds,
) -> Result<(Party<Products<E>>, Vec<u8>), Abort> {
    let task = task(n);
    task.is(bytes)?;
    let keys = (0..n).flat_map(|j| seeds.get::<32>("pair", i.min(j), i.max(j) as u64));
    let coins = Coins::new(&seeds.get::<64>("coins", i, 0), &seeds.get("fresh", i, 0));
    let first = Round::new(nonces(Side::Signers), vec![coins.nonce(&task)]);
    Party::begin(Products::new(Channel::party(task, 0, i, Secret::new(keys.collect()), None), coins), first)
}

fn why(e: impl core::fmt::Debug) -> String {
    format!("{e:?}")
}

/// One session of n parties. It gives what each saw, once all have passed the final check on true products.
pub fn run<E: Engine + Send>(meter: &mut Meter, n: usize, seeds: Seeds) -> Result<Vec<Seen>, String> {
    let (mut crs, ids) = (Crs::new(), Vec::from_iter(0..n));
    crs.expand_for(None, &task(n).signers, &layout());
    meter.begin(Phase::Offline);
    let session = Products::<E>::new(Channel::coordinator(task(n), 0, None), Coins::none());
    let mut coordinator = Coordinator::begin(session, Round::silent(nonces(Side::Signers)));
    let start = |i, (), task: &[u8]| party::<E>(i, n, task, seeds);
    let started = all(meter.round_by_value(&ids, vec![(); n], To::All(&task(n).write()), start));
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = started.map_err(why)?.into_iter().unzip();
    loop {
        for (place, message) in messages.iter().enumerate() {
            meter.coordinator(|| coordinator.take(place, message)).map_err(why)?;
        }
        let turn = meter.coordinator(|| coordinator.close(&crs)).map_err(why)?;
        let replies = Vec::from_iter(ids.iter().map(|&place| turn.replies.to(place)));
        if turn.done.is_some() {
            let end = |_, party: &mut Party<Products<E>>, reply: &[u8]| match party.round(&crs, reply)? {
                Step::Done(seen) => Ok(seen),
                _ => Err(Abort::OutOfTurn),
            };
            let seen = all(meter.deliver(&ids, &mut parties, To::Each(&replies), end)).map_err(why)?;
            let exact = |s: &Seen| {
                let v = &s.opened;
                v[0] * v[1] == v[2] && v[3] * v[3] == v[4] && s.squares == [v[5] * v[5], v[6] * v[6]]
            };
            assert!(seen.iter().all(|s| s.opened == seen[0].opened && exact(s)), "a false product passed");
            return Ok(seen);
        }
        let step = |_, party: &mut Party<Products<E>>, reply: &[u8]| match party.round(&crs, reply)? {
            Step::Send(message) => Ok(message),
            _ => Err(Abort::OutOfTurn),
        };
        messages = all(meter.round(&ids, &mut parties, To::Each(&replies), step)).map_err(why)?;
    }
}
