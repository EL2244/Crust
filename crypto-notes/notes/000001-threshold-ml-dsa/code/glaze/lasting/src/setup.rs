//! The set-up of a store among all N parties (specification, section 5): one run of the engine of moulin-mpc, and
//! then fourteen rounds that lift the key, grow the trees and tie the rows.
mod coordinator;
#[cfg(feature = "lab")]
pub mod links;
#[cfg(not(feature = "lab"))]
mod links;
mod program;
mod rows;
#[cfg(feature = "lab")]
pub mod shape;
#[cfg(not(feature = "lab"))]
mod shape;
mod share;
#[cfg(feature = "lab")]
pub mod transfers;
#[cfg(not(feature = "lab"))]
mod transfers;

use crate::code::Columns;
use crate::columns::{Prover, Verifier};
use crate::draws::Draws;
use crate::error::{Abort, Wiped, WipedVec, check};
use crate::member::Member;
use crate::pairs::{Digest, Pairs};
use crate::params::{self, Form, MOST_PARTIES, MOST_SETUPS, OPENED, WIDTH};
use crate::store::Store;
use crate::zq::{self, Zq};
pub use coordinator::Coordinator;
use glaze::draw::Draw;
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round};
use moulin_mpc::check::MacCheck;
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Data, Engine};
use moulin_mpc::error::due;
use moulin_mpc::labels::Echo;
use moulin_mpc::mac::Rows;
use moulin_mpc::prep::Prep;
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::toss::Tosses;
use moulin_mpc::wire::{Vector, common_to, fits, len, private_to, read_into};
use rows::{First, Own, Second, partner};
use shape::{DEAL, LAST, LIFT, PROVES, Shape, TOSS};
use transfers::Pair;
use zeroize::Zeroizing;

/// The name of the design, with which the task begins.
pub const DESIGN: [u8; 8] = *b"glaze/ls";

/// A coefficient of sk is half the sum of 2 eta signs.
const ETA: usize = 1;

mod sealed {
    pub trait Sealed {}
}

/// The engines on which a set-up runs: the lattice engine, and for tests one that hides nothing.
pub trait Allowed: Engine + sealed::Sealed {}

impl sealed::Sealed for moulin_mpc::engine::Lattice {}
impl Allowed for moulin_mpc::engine::Lattice {}
#[cfg(feature = "insecure-engine")]
impl sealed::Sealed for moulin_mpc::engine::Plain {}
#[cfg(feature = "insecure-engine")]
impl Allowed for moulin_mpc::engine::Plain {}

/// What the caller approves, at each party and at the coordinator.
#[derive(Clone)]
pub struct Request {
    key: Digest,
    shape: Shape,
}

impl Request {
    /// The request for a key, T, N and a form.
    pub fn new(key: &[u8; 64], threshold: usize, parties: usize, form: Form) -> Result<Request, Abort> {
        check(
            Abort::Task,
            2 <= threshold && threshold <= parties && 4 <= parties && parties <= MOST_PARTIES,
        )?;
        Ok(Request { key: *key, shape: Shape { form, threshold, parties } })
    }

    /// The task: the design, the key, all parties, and a name on T and the constants of the form.
    fn task(&self) -> Task {
        let numbers = [
            params::DEGREE,
            zq::BITS,
            zq::FOLD as usize,
            ETA,
            WIDTH,
            params::COLUMNS,
            params::TIE_LANES,
            params::TIE_BITS as usize,
            params::LIFT.draws,
            params::TIE.draws,
            params::BASE,
        ];
        let (mut record, mut name, mut signers) = (Vec::new(), [0u8; 64], Vec::new());
        for i in 0..numbers.len() {
            record.extend_from_slice(&(numbers[i] as u16).to_le_bytes());
        }
        record.extend_from_slice(&(shape::SEVEN_WIDTHS as u64).to_le_bytes());
        let parts: [&[u8]; 3] = [&[self.shape.threshold as u8], &self.shape.form.bytes(), &record];
        Draw::new("glaze-lasting/setup-task", &parts).fill(&mut name);
        for j in 0..self.shape.parties {
            signers.push(j as u8 + 1);
        }
        let (kind, name) = (Kind::Batch, Some(name));
        Task { design: DESIGN, kind, attempts: 0, committee: self.key, signers, name, resharing: None }
    }

    /// The seed of the engine's escrow matrices, as in a pool of the joined form.
    fn seed(&self) -> Digest {
        let mut seed = [0u8; 64];
        Draw::new("glaze-joined/engine-crs", &[&self.key]).fill(&mut seed);
        seed
    }

    /// Expands the reference string of the engine.
    pub fn expand(&self, crs: &mut Crs) {
        crs.expand_for(Some(self.seed()), &self.task().signers, &self.shape.layout());
    }
}

/// What a party does after a reply.
pub enum Step {
    /// It sends this message.
    Send(Vec<u8>),
    /// The run has passed. The host tests again that no store stands and that no newer run has started, and writes.
    Done(Box<Store>),
}

/// For tests: the places at which a cheater changes its values.
#[cfg(feature = "lab")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spot {
    /// The share after step 3, and the copy of its tied part that rows and claims read.
    Share,
    /// That copy.
    Tied,
    /// Y in the claims.
    Mask,
    /// The values of all rows at the columns, before the message of the round with this number, 12 to 19.
    Rows(usize),
    /// The listed polynomial of step 8 or 10.
    Listed(usize),
    /// The sums of tags or keys in these steps.
    Sums,
}

/// A cheater's change.
#[cfg(feature = "lab")]
pub type Bend = Box<dyn Fn(Spot, &mut [Zq]) + Send>;

/// A view of what step 1 hands over for a partner, and of strings of transfers.
#[cfg(feature = "lab")]
pub type Peek = Box<dyn Fn(usize, &[Fp], &[u8]) + Send>;

/// For tests: the share, and the parts toward the partners in rising order.
#[cfg(feature = "lab")]
pub fn view(store: &Store) -> (&[Zq], &[Prover], &[Verifier]) {
    (&store.share, &store.provers, &store.verifiers)
}

/// One run at a party.
pub struct Party<E> {
    run: Option<Wiped<Run<E>>>,
}

struct Run<E> {
    request: Request,
    /// The round whose reply comes next.
    round: usize,
    channel: Channel,
    pairs: Pairs,
    own_key: Box<Zeroizing<[u8; 32]>>,
    coins: Coins,
    /// The bytes for steps 1 to 11, until sid stands.
    later: Secret<[u8; 64]>,
    draws: Option<Draws>,
    prep: Prep<E>,
    tosses: Tosses,
    commitments: Vec<u8>,
    made: Option<program::Made>,
    kept: Option<program::Kept>,
    row: Option<Rows>,
    /// What step 1 adds to the own sums, and the masks of step 2.
    rest: Secret<Vec<Fp>>,
    w: Secret<Vec<moulin_mpc::ring::I192>>,
    share: Secret<Vec<Zq>>,
    tied: Secret<Vec<Zq>>,
    own: Option<Own>,
    /// By partner.
    ends: WipedVec<Pair>,
    proving: WipedVec<Option<Prover>>,
    holding: WipedVec<Option<Verifier>>,
    provers: Vec<Prover>,
    verifiers: Vec<Verifier>,
    first: Option<First>,
    lanes: Vec<i64>,
    second: Option<Second>,
    mac: MacCheck,
    #[cfg(feature = "lab")]
    bend: Option<Bend>,
    #[cfg(feature = "lab")]
    spoiled: Option<usize>,
    #[cfg(feature = "lab")]
    peek: Option<Peek>,
}

/// Lets a cheater of the tests change values. Other builds leave it out.
macro_rules! bend {
    ($run:expr, $spot:expr, $values:expr) => {
        #[cfg(feature = "lab")]
        if let Some(change) = &$run.bend {
            change($spot, $values);
        }
    };
}

/// Shows values to a test. Other builds leave it out.
macro_rules! peek {
    ($run:expr, $partner:expr, $values:expr, $bytes:expr) => {
        #[cfg(feature = "lab")]
        if let Some(view) = &$run.peek {
            view($partner, $values, $bytes);
        }
    };
}

impl<E: Allowed> Party<E> {
    /// Round 0. The count is that of the party's earlier starts of a set-up under this key, below 2^10. The caller
    /// raises it in lasting storage first, ends each older run, and holds no store for the key.
    pub fn start(
        crs: &Crs,
        member: &Member,
        request: &Request,
        task: &[u8],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<(Party<E>, Vec<u8>), Abort> {
        ct::wiped!(1 << 14, {
            let (expected, shape, layout) = (request.task(), &request.shape, request.shape.layout());
            check(
                Abort::Task,
                expected.is(task).is_ok() && count < MOST_SETUPS && *member.key() == request.key,
            )?;
            check(Abort::Task, member.threshold() == shape.threshold && member.parties() == shape.parties)?;
            check(Abort::Task, crs.holds(Some(request.seed()), &expected.signers, &layout))?;
            check(Abort::Bytes, !glaze_joined::keys::blank(fresh))?;
            let (own, mut all, mut parts) = (member.party(), Vec::new(), Secret::new([0u8; 192]));
            let inputs: [&[u8]; 5] = [member.pair(own), &[own as u8], task, &count.to_le_bytes(), fresh];
            Draw::new("glaze-lasting/setup-start", &inputs).fill(&mut parts[..]);
            let (mut string, mut later) = (Secret::new([0u8; 64]), Secret::new([0u8; 64]));
            string.copy_from_slice(&parts[64..128]);
            later.copy_from_slice(&parts[128..]);
            let coins = Coins::new(&parts[..64], &string);
            let nonce = coins.nonce(&expected);
            for j in 0..shape.parties {
                all.push(j);
            }
            let keys = Pairs::channel_keys(member, &all);
            let mut run = Wiped::new(Run {
                request: request.clone(),
                round: 0,
                channel: Channel::party(expected, 0, own, keys, Some(request.seed())),
                pairs: Pairs::new(member, &all),
                own_key: Box::new(Zeroizing::new(*member.pair(own))),
                coins,
                later,
                draws: None,
                prep: Prep::new(&layout),
                tosses: Tosses::new(4, 2),
                commitments: Vec::new(),
                made: None,
                kept: None,
                row: None,
                rest: Secret::new(Vec::new()),
                w: Secret::new(Vec::new()),
                share: Secret::new(Vec::new()),
                tied: Secret::new(Vec::new()),
                own: None,
                ends: WipedVec::new(),
                proving: WipedVec::new(),
                holding: WipedVec::new(),
                provers: Vec::new(),
                verifiers: Vec::new(),
                first: None,
                lanes: Vec::new(),
                second: None,
                mac: MacCheck::idle(),
                #[cfg(feature = "lab")]
                bend: None,
                #[cfg(feature = "lab")]
                spoiled: None,
                #[cfg(feature = "lab")]
                peek: None,
            });
            let first = run.send(0, vec![nonce])?;
            Ok((Party { run: Some(run) }, first))
        })
    }

    /// Takes a reply. A refusal ends the run and erases it, but for what it has formed to send.
    pub fn round(&mut self, crs: &Crs, reply: &[u8]) -> Result<Step, Abort> {
        ct::wiped!(1 << 18, {
            let mut run = due(self.run.take())?;
            let step = run.take(crs, reply)?;
            if let Step::Send(_) = step {
                run.round += 1;
                self.run = Some(run);
            }
            Ok(step)
        })
    }

    /// For tests: makes this party a cheater.
    #[cfg(feature = "lab")]
    pub fn bend(&mut self, change: Bend) {
        if let Some(run) = &mut self.run {
            run.bend = Some(change);
        }
    }

    /// For tests: shows secrets of the transfers.
    #[cfg(feature = "lab")]
    pub fn peek(&mut self, view: Peek) {
        if let Some(run) = &mut self.run {
            run.peek = Some(view);
        }
    }

    /// For tests: the shares of the engine, and what step 1 adds to the own sums.
    #[cfg(feature = "lab")]
    pub fn kept(&self) -> Vec<&[Fp]> {
        let Some(run) = &self.run else { return Vec::new() };
        let kept = run.kept.iter().flat_map(|x| [&x.v].into_iter().chain(&x.handed));
        kept.chain([&run.rest]).map(|x| &x[..]).collect()
    }

    /// For tests: this byte of the listed commitments is false.
    #[cfg(feature = "lab")]
    pub fn spoil(&mut self, byte: usize) {
        if let Some(run) = &mut self.run {
            run.spoiled = Some(byte);
        }
    }
}

/// Bytes of the reply to party h in a round beside the channel's, before those on links.
fn summed(shape: &Shape, round: usize, h: usize) -> usize {
    match round {
        LIFT => Vector::values(shape.handed(h)).len(),
        DEAL => zq::bytes(shape.sums()),
        _ => 0,
    }
}

/// Room for one sum of tags or keys for each partner.
fn room(shape: &Shape) -> Zeroizing<Vec<Columns>> {
    Zeroizing::new(Vec::with_capacity(shape.parties))
}

impl<E: Engine> Run<E> {
    /// The message of a round on the channel.
    fn send(&mut self, round: usize, data: Data) -> Result<Vec<u8>, Abort> {
        let fields = self.request.shape.fields::<E>(round, self.prep.layout());
        Ok(due(self.channel.send(Round::new(fields, data)))?)
    }

    fn take(&mut self, crs: &Crs, reply: &[u8]) -> Result<Step, Abort> {
        let (shape, round, own) = (self.request.shape.clone(), self.round, self.pairs.place);
        let (fields, parties) = (shape.fields::<E>(round, self.prep.layout()), &self.channel.parties);
        let cut = len(&common_to(&fields, parties, own)) + len(&private_to(&fields, parties, own));
        let mut beside = summed(&shape, round, own);
        for k in 0..shape.parties - 1 {
            beside += shape.linked(round, partner(own, k), own);
        }
        check(Abort::Form, reply.len() == cut + beside)?;
        if DEAL <= round && round < TOSS {
            return Ok(Step::Send(self.linked(&shape, reply)?));
        }
        let before = self.channel.digest;
        let landed = self.channel.receive(&reply[..cut])?;
        let message = match round {
            0..9 => self.engine(crs, &shape, landed)?,
            9 => self.hand_over(&shape)?,
            LIFT => self.deal(&shape, &landed, &reply[cut..])?,
            TOSS => self.claim(&shape, &landed)?,
            20 => self.claimed(&shape, &before, &landed)?,
            21 => self.tie(&shape, &landed)?,
            22 => self.tied(&shape, &before, landed)?,
            _ => return self.store(&shape, &landed),
        };
        Ok(Step::Send(message))
    }

    /// Rounds 1 to 9.
    fn engine(&mut self, crs: &Crs, shape: &Shape, landed: Landed) -> Result<Vec<u8>, Abort> {
        let held = crs.holds(self.channel.crs_seed, &self.channel.parties.signers, self.prep.layout());
        check(Abort::Task, held)?;
        let data = match self.round {
            0 => {
                self.coins.derive(&self.channel.sid);
                self.draws = Some(Draws::new(&self.later, &self.channel.sid));
                self.later = Secret::new([0; 64]);
                // The final check erases the key of these draws, so they are made now and listed in step 2.
                self.commitments = self.tosses.draw(&self.channel, &self.coins)?;
                self.prep.upload(crs, &self.channel, &self.coins)?
            }
            1 => {
                self.prep.tosses.keep(&landed, 0);
                self.prep.key(&self.channel, &self.coins, &landed, 1)?
            }
            2 => self.prep.multiply(crs, &self.channel, &self.coins, &landed)?,
            3 => {
                self.prep.take_products(&self.channel, &landed, 0)?;
                self.made = Some(program::open(shape, &mut self.prep.program)?);
                self.prep.opening(&self.channel).data
            }
            r => {
                if r == 4 {
                    self.prep.program.receive(&landed.values(0));
                    self.kept = Some(due(self.made.take())?.keep(shape, &self.prep.program));
                }
                self.prep.final_check(r - 4, crs, &self.channel, &mut self.coins, landed)?.data
            }
        };
        self.send(self.round + 1, data)
    }

    /// Steps 1 and 2, on the digest of the pass.
    fn hand_over(&mut self, shape: &Shape) -> Result<Vec<u8>, Abort> {
        let (kept, draws, digest) = (due(self.kept.take())?, due(self.draws.as_ref())?, self.channel.digest);
        let (beside, rest) = share::hand_over(shape, &self.pairs, draws, &digest, kept.handed);
        let (lifted, w) = share::raise(shape, &self.pairs, draws, &digest, kept.v);
        (self.rest, self.w, self.row) = (rest, w, Some(kept.row));
        #[cfg(feature = "lab")]
        self.spoiled.inspect(|&byte| self.commitments[byte] ^= 1);
        let commitments = core::mem::take(&mut self.commitments);
        let mut out = self.send(LIFT, vec![lifted, commitments])?;
        out.extend_from_slice(&beside);
        ct::open_slice(&out);
        Ok(out)
    }

    /// Steps 3 and 4, on the digest after step 2.
    fn deal(&mut self, shape: &Shape, landed: &Landed, sums: &[u8]) -> Result<Vec<u8>, Abort> {
        let (own, mut values) = (self.pairs.place, Secret::new(Vec::<Fp>::new()));
        check(Abort::Form, fits(&[Vector::values(self.rest.len())], sums))?;
        self.tosses.keep(landed, 1);
        read_into(sums, &mut values);
        for x in 0..values.len() {
            values[x] = values[x] + self.rest[x];
        }
        let (mut out, share) =
            share::deal(shape, &self.pairs, &self.channel.digest, &landed.values(0), &self.w);
        (self.share, self.rest, self.w) = (share, Secret::new(Vec::new()), Secret::new(Vec::new()));
        let draws = due(self.draws.as_ref())?;
        self.ends = WipedVec::with_capacity(shape.parties - 1);
        for k in 0..shape.parties - 1 {
            let j = partner(own, k);
            let handed = share::of_pair(shape, draws, own, j, &values);
            peek!(self, j, &handed.wide, &[]);
            peek!(self, j, &handed.other, &[]);
            self.ends.push(Pair::new(&self.channel.sid, own, j, handed, shape.transfers()));
            self.proving.push(None);
            self.holding.push(None);
        }
        for k in 0..shape.parties - 1 {
            out.extend_from_slice(&self.toward(shape, k, DEAL, &[])?);
        }
        ct::open_slice(&out);
        Ok(out)
    }

    /// The message on the link to the k-th partner in a round, from the partner's turn in the round before.
    fn toward(&mut self, shape: &Shape, k: usize, round: usize, turn: &[u8]) -> Result<Vec<u8>, Abort> {
        let (own, draws) = (self.pairs.place, due(self.draws.as_ref())?);
        let (j, sid) = (partner(own, k), &self.channel.sid);
        let size = shape.linked(round, own, j);
        let mut out = Zeroizing::new(Vec::with_capacity(size));
        out.extend_from_slice(&Zeroizing::new(self.ends[k].turn(round - DEAL, draws, turn)?));
        if round == PROVES[shape.grows(own, j) as usize] {
            let strings = due(self.ends[k].sending())?;
            peek!(self, j, &[], &strings);
            self.proving[k] =
                Some(due(self.own.as_ref())?.commit(shape, sid, draws, [own, j], &strings, &mut out));
        }
        if size == 0 {
            return Ok(Vec::new());
        }
        Ok(links::seal(&self.pairs, sid, &self.channel.digest, j, round as u8, &out))
    }

    /// The replies to rounds 11 to 18. All tags are tested before any message is read.
    fn linked(&mut self, shape: &Shape, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let (round, own, sid, digest) = (self.round, self.pairs.place, self.channel.sid, self.channel.digest);
        let (mut at, mut opened) = (summed(shape, round, own), Vec::new());
        for k in 0..shape.parties - 1 {
            let j = partner(own, k);
            let end = at + shape.linked(round, j, own);
            if end == at {
                opened.push(Zeroizing::new(Vec::new()));
            } else if let Some(inner) =
                links::open(&self.pairs, &sid, &digest, j, round as u8, &reply[at..end])
            {
                opened.push(inner);
            }
            at = end;
        }
        check(Abort::Tag, opened.len() == shape.parties - 1)?;
        if round == DEAL {
            share::dealt(shape, &mut self.share, &reply[..summed(shape, round, own)])?;
            bend!(self, Spot::Share, &mut self.share);
            self.tied = Secret::new(self.share[..shape.form.keyed()].to_vec());
            bend!(self, Spot::Tied, &mut self.tied);
            let (draws, row) = (due(self.draws.as_ref())?, due(self.row.as_ref())?);
            self.own = Some(Own::new(shape, &self.pairs, draws, &digest, &self.tied, row));
        }
        #[cfg(feature = "lab")]
        if let Some(own) = &mut self.own {
            bend!(self, Spot::Rows(round + 1), &mut own.rows.data);
        }
        let (mut out, mut passed) = (Vec::new(), Ok(()));
        for k in 0..shape.parties - 1 {
            if passed.is_ok() {
                passed = self.answer(shape, k, &opened[k], &mut out);
            }
        }
        passed?;
        if round + 1 < TOSS {
            ct::open_slice(&out);
            return Ok(out);
        }
        self.ends = WipedVec::new();
        let mut held = Ok(());
        for k in 0..shape.parties - 1 {
            if held.is_ok() {
                held = self.gather(k);
            }
        }
        held?;
        self.send(TOSS, vec![self.tosses.opening(4)])
    }

    /// Reads the message of the k-th partner, and appends the next message to it.
    fn answer(&mut self, shape: &Shape, k: usize, inner: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (round, own, sid) = (self.round, self.pairs.place, self.channel.sid);
        let j = partner(own, k);
        let grower = shape.grows(j, own);
        let cut = shape.turn(round, grower);
        if round == PROVES[grower as usize] {
            let (choices, strings) = due(self.ends[k].receiving())?;
            peek!(self, j, &[], &strings);
            self.holding[k] = Some(rows::hold(shape, &sid, [j, own], &choices, &strings, &inner[cut..])?);
        }
        if round + 1 < TOSS {
            out.extend_from_slice(&self.toward(shape, k, round + 1, &inner[..cut])?);
        }
        Ok(())
    }

    /// Moves the parts for the k-th partner to the lists that the later steps read.
    fn gather(&mut self, k: usize) -> Result<(), Abort> {
        self.provers.push(due(self.proving[k].take())?);
        self.verifiers.push(due(self.holding[k].take())?);
        Ok(())
    }

    /// Step 8, on toss A.
    fn claim(&mut self, shape: &Shape, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (toss, digest) = (self.tosses.open(&self.channel, landed, 4)?, self.channel.digest);
        #[cfg(feature = "lab")]
        if let Some(own) = &mut self.own {
            bend!(self, Spot::Mask, &mut own.y);
        }
        let (first, own) = (First::new(shape, &digest, toss.sum()), due(self.own.as_ref())?);
        #[allow(unused_mut)]
        let (mut row, mut sums) = (first.sum(&own.rows), room(shape));
        bend!(self, Spot::Listed(20), &mut row);
        for k in 0..self.provers.len() {
            sums.push(first.sum(&self.provers[k].tags));
        }
        bend!(self, Spot::Sums, sums.as_flattened_mut());
        let (mut listed, mut claims) = (Vec::new(), Vec::new());
        zq::pack(&row[..WIDTH], &mut listed);
        zq::pack(&first.claims(&self.pairs, &digest, &self.tied, &own.y), &mut claims);
        self.first = Some(first);
        self.send(20, vec![listed, claims, rows::hashes(&self.pairs, 20, &digest, &sums)])
    }

    /// The tests of step 8, and then the own secret of toss B.
    fn claimed(&mut self, shape: &Shape, before: &Digest, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (first, mut keys) = (due(self.first.as_ref())?, room(shape));
        let listed = rows::listed(landed.common(0), shape.parties, WIDTH)?;
        for k in 0..self.verifiers.len() {
            keys.push(first.sum(&self.verifiers[k].keys));
        }
        bend!(self, Spot::Sums, keys.as_flattened_mut());
        rows::test(&self.pairs, 20, before, landed.private(2), &self.verifiers, &listed, &keys)?;
        self.lanes = rows::lanes(shape, &landed.forms(1)[0].read_words(landed.common(1)))?;
        self.send(21, vec![self.tosses.opening(5)])
    }

    /// Step 10, on toss B.
    fn tie(&mut self, shape: &Shape, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (toss, digest) = (self.tosses.open(&self.channel, landed, 5)?, self.channel.digest);
        let (first, place) = (due(self.first.take())?, self.pairs.place);
        let second = Second::new(shape, &first, &self.pairs.set, &digest, toss.sum());
        #[allow(unused_mut)]
        let (mut r, mut sums) = (second.sum(place, &due(self.own.take())?.rows), room(shape));
        bend!(self, Spot::Listed(22), &mut r);
        for k in 0..self.provers.len() {
            sums.push(second.sum(place, &self.provers[k].tags));
        }
        bend!(self, Spot::Sums, sums.as_flattened_mut());
        let element = second.element(&first, due(self.row.take())?, &self.lanes);
        let sets = vec![(element, Vec::new())];
        let (mac, mut round) =
            MacCheck::commit(&self.channel, &self.coins, [Echo::KeyCommit, Echo::KeyOpen], sets)?;
        let mut listed = Vec::new();
        zq::pack(&r[..OPENED], &mut listed);
        (self.mac, self.second) = (mac, Some(second));
        self.send(22, vec![round.data.remove(0), listed, rows::hashes(&self.pairs, 22, &digest, &sums)])
    }

    /// The tests of step 10, and then the opening of the check share.
    fn tied(&mut self, shape: &Shape, before: &Digest, landed: Landed) -> Result<Vec<u8>, Abort> {
        let (second, mut keys) = (due(self.second.take())?, room(shape));
        let listed = rows::listed(landed.common(1), shape.parties, OPENED)?;
        for k in 0..self.verifiers.len() {
            keys.push(second.sum(partner(self.pairs.place, k), &self.verifiers[k].keys));
        }
        bend!(self, Spot::Sums, keys.as_flattened_mut());
        rows::test(&self.pairs, 22, before, landed.private(2), &self.verifiers, &listed, &keys)?;
        second.ties(&listed, &self.lanes)?;
        let data = self.mac.open(landed, &[]).data;
        self.send(LAST, data)
    }

    /// C5 and C6, and step 11.
    fn store(&mut self, shape: &Shape, landed: &Landed) -> Result<Step, Abort> {
        self.mac.settle(&self.channel, landed)?;
        rows::lasting(shape, &mut self.provers, &mut self.verifiers);
        Ok(Step::Done(Box::new(Store {
            form: shape.form,
            key: self.request.key,
            party: self.pairs.place,
            threshold: shape.threshold,
            name: self.channel.digest,
            sid: self.channel.sid,
            share: core::mem::replace(&mut self.share, Secret::new(Vec::new())),
            provers: core::mem::take(&mut self.provers),
            verifiers: core::mem::take(&mut self.verifiers),
            own: self.own_key.clone(),
        })))
    }
}

#[cfg(feature = "lab")]
impl<E> Party<E> {
    /// For tests: the bytes of the box of a run, and of a place in each of its lists by partner.
    pub fn sizes() -> (usize, [usize; 3]) {
        (size_of::<Run<E>>(), [size_of::<Pair>(), size_of::<Option<Prover>>(), size_of::<Option<Verifier>>()])
    }
}
