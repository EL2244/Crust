//! The set-up of a store among all N parties (specification, section 5): one run of the engine of moulin-mpc, and
//! then fourteen rounds that lift the key, make long tags and keys, and tie the samples of the shares.
mod coordinator;
mod keys;
#[cfg(feature = "lab")]
pub mod leaves;
#[cfg(not(feature = "lab"))]
mod leaves;
#[cfg(feature = "lab")]
#[path = "../../lasting/src/setup/links.rs"]
pub mod links;
#[cfg(not(feature = "lab"))]
#[path = "../../lasting/src/setup/links.rs"]
mod links;
#[path = "../../lasting/src/setup/program.rs"]
mod program;
#[cfg(feature = "lab")]
pub mod shape;
#[cfg(not(feature = "lab"))]
mod shape;
#[path = "../../lasting/src/setup/share.rs"]
mod share;
mod tie;
#[path = "../../lasting/src/setup/transfers.rs"]
mod transfers;

use crate::draws::Draws;
use crate::error::{Abort, Wiped, WipedVec, check};
use crate::member::Member;
use crate::pairs::{Digest, Pairs};
use crate::params::{self, Form, MOST_PARTIES, MOST_SETUPS, TIE_LANES};
use crate::samples::{self, On, Toward};
use crate::store::Store;
use crate::wide::Modulus;
use crate::zq::{self, Zq};
pub use coordinator::Coordinator;
use glaze::draw::Draw;
use keys::{Held, Own, Side};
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
use shape::{CLAIMS, DEAL, LAST, LIFT, LISTS, Shape, TIED, TOSS, TOSS_B};
use tie::{First, Opened, Packed, Second, partner};
use transfers::Pair;
use zeroize::Zeroizing;

/// The name of the design, with which the task begins.
pub const DESIGN: [u8; 8] = *b"glaze/ss";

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

/// The bits that a sample drops.
fn cut<M: Modulus>() -> usize {
    M::CUT as usize
}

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
            params::COLUMNS,
            params::TIE_LANES,
            params::TIE_BITS as usize,
            params::LIFT.draws,
            params::TIE.draws,
            params::BASE,
            params::CHUNK,
            params::STRIDE,
            params::DIFFERENCE_BITS as usize,
            params::LONG_BITS as usize,
            cut::<Fp>(),
            cut::<Zq>(),
        ];
        let (mut record, mut name, mut signers) = (Vec::new(), [0u8; 64], Vec::new());
        for i in 0..numbers.len() {
            record.extend_from_slice(&(numbers[i] as u16).to_le_bytes());
        }
        record.extend_from_slice(&(shape::SEVEN_WIDTHS as u64).to_le_bytes());
        record.extend_from_slice(&(params::MARGIN as u64).to_le_bytes());
        let chains = [params::OWN, params::LEAF, params::ERROR, params::DITHER];
        for i in 0..chains.len() {
            record.push(chains[i].draws as u8);
            record.extend_from_slice(&chains[i].extra.0[0].to_le_bytes());
        }
        let parts: [&[u8]; 3] = [&[self.shape.threshold as u8], &self.shape.form.bytes(), &record];
        Draw::new("glaze-samples/setup-task", &parts).fill(&mut name);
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
pub enum Spot<'a> {
    /// The share after step 3.
    Share(&'a mut [Zq]),
    /// The values, before the samples of round 12, the claims of round 20 or the sum of round 22 read them.
    Values(usize, &'a mut [Zq]),
    /// The own secret and the mask values, before step 6 toward this verifier, or before step 8 at the own number.
    Own(usize, &'a mut [i32], &'a mut [moulin_mpc::ring::I192]),
    /// A tree, and a value for the first entry of its difference (0) or tag (1).
    Forced(&'a mut Option<(usize, usize, i32)>),
    /// The strings of transfers, at the prover and at the verifier.
    Strings(&'a [u8]),
    /// The message of step 6 toward this verifier, before it is sealed.
    Keys(usize, &'a mut Vec<u8>),
    /// The listed entry of round 12, 20 or 22.
    Listed(usize, &'a mut [u8]),
    /// The packed sums of tags or keys in these rounds.
    Sums(&'a mut [u8]),
}

/// A cheater's change.
#[cfg(feature = "lab")]
pub type Bend = Box<dyn Fn(Spot) + Send>;

/// For tests: the share, the own secret, and the parts toward the partners in rising order.
#[cfg(feature = "lab")]
pub fn view(store: &Store) -> (&[Zq], &[i32], &[Toward], &[On]) {
    (&store.share, &store.own, &store.provers, &store.verifiers)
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
    own: Option<Own>,
    /// The listed samples of all parties.
    listed: Vec<u8>,
    /// By partner.
    ends: WipedVec<Pair>,
    proving: WipedVec<Option<Side>>,
    holding: WipedVec<Option<Held>>,
    provers: Vec<Toward>,
    verifiers: Vec<On>,
    first: Option<First>,
    lanes: Vec<i64>,
    second: Option<Second>,
    mac: MacCheck,
    #[cfg(feature = "lab")]
    bend: Option<Bend>,
    #[cfg(feature = "lab")]
    spoiled: Option<usize>,
}

/// Lets a cheater of the tests change values. Other builds leave it out.
macro_rules! bend {
    ($run:expr, $spot:expr) => {
        #[cfg(feature = "lab")]
        if let Some(change) = &$run.bend {
            change($spot);
        }
    };
}

/// The same for each of the packed sums.
macro_rules! bend_sums {
    ($run:expr, $sums:expr) => {
        #[cfg(feature = "lab")]
        for k in 0..$sums.len() {
            bend!($run, Spot::Sums(&mut $sums[k]));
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
            Draw::new("glaze-samples/setup-start", &inputs).fill(&mut parts[..]);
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
                own: None,
                listed: Vec::new(),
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

    /// For tests: the shares of the engine, and what step 1 adds to the own sums.
    #[cfg(feature = "lab")]
    pub fn kept(&self) -> Vec<&[Fp]> {
        let Some(run) = &self.run else { return Vec::new() };
        let kept = run.kept.iter().flat_map(|x| [&x.v].into_iter().chain(&x.handed));
        kept.chain([&run.rest]).map(|x| &x[..]).collect()
    }

    /// For tests: missing leaves, and tags and keys by tree on the own secret and on the mask values.
    #[cfg(feature = "lab")]
    pub fn sides(&self) -> (Vec<&[i32]>, Vec<&[moulin_mpc::ring::I192]>) {
        let Some(run) = &self.run else { return (Vec::new(), Vec::new()) };
        let held = || run.holding.iter().flatten();
        let sides = || run.proving.iter().flatten().chain(held().map(|x| &x.keys));
        let small = held().map(|x| &x.missing).chain(sides().map(|x| &x.trees));
        (small.map(|x| &x[..]).collect(), sides().map(|x| &x.masks[..]).collect())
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

fn one(x: Zq) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(64));
    zq::pack(&Zeroizing::new([x])[..], &mut out);
    out
}

/// Where the messages of the partners lie, if they fill the reply from this byte on.
fn spans(
    shape: &Shape,
    round: usize,
    own: usize,
    reply: &[u8],
    mut at: usize,
) -> Result<Vec<(usize, usize)>, Abort> {
    let mut out = Vec::with_capacity(shape.parties);
    for k in 0..shape.parties - 1 {
        let span = shape.span(round, partner(own, k), own, reply, at).ok_or(Abort::Form)?;
        out.push(span);
        at = span.1;
    }
    check(Abort::Form, reply.len() == at)?;
    Ok(out)
}

/// The sums of step 8 toward each verifier. The tags shrink to the long and the joined ones.
fn shorten(first: &First, proving: &mut [Option<Side>], provers: &mut Vec<Toward>) -> Result<Packed, Abort> {
    let mut sums = Packed::with_capacity(proving.len());
    for k in 0..proving.len() {
        let side = due(proving[k].take())?;
        sums.push(first.sums(&side));
        provers.push(Toward { joined: samples::join_q(&side.table), long: side.long });
    }
    Ok(sums)
}

/// The listed values of step 8, by party.
fn openings(landed: &Landed, parties: usize) -> Result<Vec<Opened>, Abort> {
    let mut out = Vec::with_capacity(parties);
    for j in 0..parties {
        out.push(Opened::read(landed.entry(0, j)).ok_or(Abort::Form)?);
    }
    Ok(out)
}

/// The sums that each prover owes in step 8. The keys shrink to the long and the joined ones.
fn shrink(
    first: &First,
    place: usize,
    opened: &[Opened],
    holding: &mut [Option<Held>],
    verifiers: &mut Vec<On>,
) -> Result<Packed, Abort> {
    let mut sums = Packed::with_capacity(holding.len());
    for k in 0..holding.len() {
        let held = due(holding[k].take())?;
        sums.push(first.expected(&held, &opened[partner(place, k)]));
        let joined = samples::join_q(&held.keys.table);
        verifiers.push(On { digits: held.digits, long: held.keys.long, joined });
    }
    Ok(sums)
}

/// The sums of step 10 on the joined tags, by partner.
fn on_tags(second: &Second, place: usize, provers: &[Toward]) -> Packed {
    let mut sums = Packed::with_capacity(provers.len());
    for k in 0..provers.len() {
        sums.push(one(second.sum(place, &provers[k].joined)));
    }
    sums
}

/// The listed residues of step 10, by party.
fn residues(landed: &Landed, parties: usize) -> Result<Vec<Zq>, Abort> {
    let mut out = Vec::with_capacity(parties);
    for j in 0..parties {
        out.push(zq::unpack(landed.entry(1, j), 1).ok_or(Abort::Form)?[0]);
    }
    Ok(out)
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
        let spans = spans(&shape, round, own, reply, cut + summed(&shape, round, own))?;
        let before = self.channel.digest;
        if DEAL <= round && round < TOSS {
            if round == LISTS {
                self.listed = self.channel.receive(&reply[..cut])?.common(0).to_vec();
            }
            return Ok(Step::Send(self.linked(&shape, &before, reply, &spans)?));
        }
        let landed = self.channel.receive(&reply[..cut])?;
        let message = match round {
            0..9 => self.engine(crs, &shape, landed)?,
            9 => self.hand_over(&shape)?,
            LIFT => self.deal(&shape, &landed, &reply[cut..])?,
            TOSS => self.claim(&shape, &landed)?,
            CLAIMS => self.claimed(&shape, &before, &landed)?,
            TOSS_B => self.tie(&shape, &landed)?,
            TIED => self.tied(&shape, &before, landed)?,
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
        self.ends.reserve_exact(shape.parties - 1);
        self.proving.reserve_exact(shape.parties - 1);
        self.holding.reserve_exact(shape.parties - 1);
        for k in 0..shape.parties - 1 {
            let j = partner(own, k);
            let handed = share::of_pair(shape, draws, own, j, &values);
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
        let (size, mut out) = (shape.linked(round, own, j), Vec::new());
        let mut inner = Zeroizing::new(Vec::with_capacity(size));
        inner.extend_from_slice(&Zeroizing::new(self.ends[k].turn(round - DEAL, draws, turn)?));
        if shape.proves(round, own, j) {
            #[cfg(feature = "lab")]
            if let Some(mine) = &mut self.own {
                bend!(self, Spot::Own(j, &mut mine.secret, &mut mine.masks));
                bend!(self, Spot::Forced(&mut mine.forced));
            }
            let (strings, mine) = (due(self.ends[k].sending())?, due(self.own.as_ref())?);
            bend!(self, Spot::Strings(&strings));
            let (side, counters) = mine.commit(shape, sid, draws, [own, j], &strings, &mut inner)?;
            let mut bytes = Vec::new();
            counters.write(&mut bytes);
            let mut all = Zeroizing::new(Vec::with_capacity(size + bytes.len()));
            all.extend_from_slice(&inner);
            all.extend_from_slice(&bytes);
            bend!(self, Spot::Keys(j, &mut all));
            let length = all.len() - inner.len();
            check(Abort::Nobody, length <= u16::MAX as usize)?;
            out.extend_from_slice(&(length as u16).to_le_bytes());
            (inner, self.proving[k]) = (all, Some(side));
        }
        if size > 0 {
            let sealed = links::seal(&self.pairs, sid, &self.channel.digest, j, round as u8, &inner);
            out.extend_from_slice(&sealed);
        }
        Ok(out)
    }

    /// The share, the values and their samples, on the sums of step 3.
    fn list(&mut self, shape: &Shape, sums: &[u8]) -> Result<Vec<u8>, Abort> {
        share::dealt(shape, &mut self.share, sums)?;
        bend!(self, Spot::Share(&mut self.share));
        let (draws, row, tied) =
            (due(self.draws.as_ref())?, due(self.row.as_ref())?, &self.share[..shape.form.keyed()]);
        #[allow(unused_mut)]
        let mut values = keys::values(&self.pairs, draws, &self.channel.digest, tied, row);
        bend!(self, Spot::Values(LISTS, &mut values));
        #[allow(unused_mut)]
        let (own, mut listed) = Own::new(shape, &self.channel.sid, self.pairs.place, draws, values);
        bend!(self, Spot::Listed(LISTS, &mut listed));
        self.own = Some(own);
        self.send(LISTS, vec![listed])
    }

    /// The replies to rounds 11 to 18. All tags are tested before any message is read.
    fn linked(
        &mut self,
        shape: &Shape,
        before: &Digest,
        reply: &[u8],
        spans: &[(usize, usize)],
    ) -> Result<Vec<u8>, Abort> {
        let (round, own, sid) = (self.round, self.pairs.place, self.channel.sid);
        let mut opened = Vec::with_capacity(spans.len());
        for k in 0..spans.len() {
            let bytes = &reply[spans[k].0..spans[k].1];
            if bytes.is_empty() {
                opened.push(Zeroizing::new(Vec::new()));
            } else if let Some(inner) =
                links::open(&self.pairs, &sid, before, partner(own, k), round as u8, bytes)
            {
                opened.push(inner);
            }
        }
        check(Abort::Tag, opened.len() == spans.len())?;
        let mut out = Vec::new();
        if round == DEAL {
            out = self.list(shape, &reply[..summed(shape, round, own)])?;
        }
        let mut passed = Ok(());
        for k in 0..spans.len() {
            if passed.is_ok() {
                passed = self.answer(shape, k, &opened[k], &mut out);
            }
        }
        passed?;
        if round + 1 < TOSS {
            ct::open_slice(&out);
            return Ok(out);
        }
        (self.ends, self.listed) = (WipedVec::new(), Vec::new());
        self.send(TOSS, vec![self.tosses.opening(4)])
    }

    /// Reads the message of the k-th partner, and appends the next message to it.
    fn answer(&mut self, shape: &Shape, k: usize, inner: &[u8], out: &mut Vec<u8>) -> Result<(), Abort> {
        let (round, own, sid) = (self.round, self.pairs.place, self.channel.sid);
        let j = partner(own, k);
        let cut = shape.turn(round, shape.grows(j, own));
        if shape.proves(round, j, own) {
            let ((choices, strings), size) =
                (due(self.ends[k].receiving())?, self.listed.len() / shape.parties);
            bend!(self, Spot::Strings(&strings));
            let listed = &self.listed[size * j..size * (j + 1)];
            self.holding[k] =
                Some(keys::hold(shape, &sid, [j, own], &choices, &strings, &inner[cut..], listed)?);
        }
        if round + 1 < TOSS {
            out.extend_from_slice(&self.toward(shape, k, round + 1, &inner[..cut])?);
        }
        Ok(())
    }

    /// Step 8, on toss A. The tags shrink to the long and the joined ones.
    fn claim(&mut self, shape: &Shape, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (toss, digest) = (self.tosses.open(&self.channel, landed, 4)?, self.channel.digest);
        let first = First::new(shape, &digest, toss.sum());
        #[cfg(feature = "lab")]
        if let Some(own) = &mut self.own {
            bend!(self, Spot::Own(self.pairs.place, &mut own.secret, &mut own.masks));
        }
        #[allow(unused_mut)]
        let mut listed = first.open(due(self.own.as_ref())?).write();
        bend!(self, Spot::Listed(CLAIMS, &mut listed));
        bend!(self, Spot::Values(CLAIMS, &mut due(self.own.as_mut())?.values));
        self.provers.reserve_exact(shape.parties - 1);
        #[allow(unused_mut)]
        let mut sums = shorten(&first, &mut self.proving, &mut self.provers)?;
        bend_sums!(self, sums);
        let (own, n, mut claims) = (due(self.own.as_ref())?, shape.form.keyed(), Vec::new());
        let (tied, y) = (&own.values[..n], &own.values[n..n + TIE_LANES]);
        zq::pack(&first.claims(&self.pairs, &digest, tied, y), &mut claims);
        let hashes = tie::hashes(&self.pairs, CLAIMS as u8, &digest, &listed, &sums);
        self.first = Some(first);
        self.send(CLAIMS, vec![listed, claims, hashes])
    }

    /// The tests of step 8, and then the own secret of toss B.
    fn claimed(&mut self, shape: &Shape, before: &Digest, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (first, opened) = (due(self.first.as_ref())?, openings(landed, shape.parties)?);
        tie::tagged(&self.pairs, CLAIMS as u8, before, landed.private(2))?;
        self.verifiers.reserve_exact(shape.parties - 1);
        #[allow(unused_mut)]
        let mut sums = shrink(first, self.pairs.place, &opened, &mut self.holding, &mut self.verifiers)?;
        bend_sums!(self, sums);
        tie::test(&self.pairs, before, landed.private(2), landed.common(0), &sums)?;
        self.lanes = tie::lanes(shape, &landed.forms(1)[0].read_words(landed.common(1)))?;
        self.send(TOSS_B, vec![self.tosses.opening(5)])
    }

    /// Step 10, on toss B.
    fn tie(&mut self, shape: &Shape, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (toss, digest) = (self.tosses.open(&self.channel, landed, 5)?, self.channel.digest);
        let (first, place) = (due(self.first.take())?, self.pairs.place);
        let second = Second::new(shape, &first, &self.pairs.set, &digest, toss.sum());
        bend!(self, Spot::Values(TIED, &mut due(self.own.as_mut())?.values));
        #[allow(unused_mut)]
        let mut listed = one(ct::open(second.sum(place, &due(self.own.as_ref())?.values))).to_vec();
        bend!(self, Spot::Listed(TIED, &mut listed));
        #[allow(unused_mut)]
        let mut sums = on_tags(&second, place, &self.provers);
        bend_sums!(self, sums);
        let element = second.element(&first, due(self.row.take())?, &self.lanes);
        let sets = vec![(element, Vec::new())];
        let (mac, mut round) =
            MacCheck::commit(&self.channel, &self.coins, [Echo::KeyCommit, Echo::KeyOpen], sets)?;
        let hashes = tie::hashes(&self.pairs, TIED as u8, &digest, &listed, &sums);
        (self.mac, self.second) = (mac, Some(second));
        self.send(TIED, vec![round.data.remove(0), listed, hashes])
    }

    /// The tests of step 10, and then the opening of the check share.
    fn tied(&mut self, shape: &Shape, before: &Digest, landed: Landed) -> Result<Vec<u8>, Abort> {
        let (second, rho) = (due(self.second.take())?, residues(&landed, shape.parties)?);
        tie::tagged(&self.pairs, TIED as u8, before, landed.private(2))?;
        let mut sums = Packed::with_capacity(shape.parties);
        for k in 0..self.verifiers.len() {
            let (j, on) = (partner(self.pairs.place, k), &self.verifiers[k]);
            sums.push(one(second.sum(j, &on.joined) - samples::digit_q(&on.digits) * rho[j]));
            bend!(self, Spot::Sums(&mut sums[k]));
        }
        tie::test(&self.pairs, before, landed.private(2), landed.common(1), &sums)?;
        second.ties(&rho, &self.lanes)?;
        let data = self.mac.open(landed, &[]).data;
        self.send(LAST, data)
    }

    /// C5 and C6, and step 11.
    fn store(&mut self, shape: &Shape, landed: &Landed) -> Result<Step, Abort> {
        self.mac.settle(&self.channel, landed)?;
        for k in 0..self.provers.len() {
            self.provers[k].joined = Secret::new(self.provers[k].joined[..shape.form.keyed()].to_vec());
            self.verifiers[k].joined = Secret::new(self.verifiers[k].joined[..shape.form.keyed()].to_vec());
        }
        Ok(Step::Done(Box::new(Store {
            form: shape.form,
            key: self.request.key,
            party: self.pairs.place,
            threshold: shape.threshold,
            name: self.channel.digest,
            sid: self.channel.sid,
            share: core::mem::replace(&mut self.share, Secret::new(Vec::new())),
            own: due(self.own.take())?.secret,
            provers: core::mem::take(&mut self.provers),
            verifiers: core::mem::take(&mut self.verifiers),
            own_key: self.own_key.clone(),
        })))
    }
}

#[cfg(feature = "lab")]
impl<E> Party<E> {
    /// For tests: the bytes of the box of a run, and of a place in each of its lists by partner.
    pub fn sizes() -> (usize, [usize; 3]) {
        (size_of::<Run<E>>(), [size_of::<Pair>(), size_of::<Option<Side>>(), size_of::<Option<Held>>()])
    }
}
