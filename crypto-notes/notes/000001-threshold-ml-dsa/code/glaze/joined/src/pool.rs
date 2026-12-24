//! The pool: one session of the engine, with List, Toss and Link inside it, and in the tossed form Roots and the early toss before them. The rounds are the nonces, three rounds of
//! the engine, the program's rounds, List, Toss, Link and the five rounds of the final check, which weighs the links
//! like all opened values. The name of the pool is the session's sid.
use crate::form::Form;
use crate::gates::Gates;
use crate::keys::{Group, Key, Name, blank};
use crate::listing;
use crate::listing::{Lister, Setting, Shares};
use crate::place::Placement;
use crate::slots;
use crate::slots::Slots;
use crate::squares::Squares;
use crate::toss;
use glaze::draw::Draw;
use glaze_proof::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, PAIR_KEY, Round, Wiped};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Step as Move};
use moulin_mpc::error::{Abort, check, due};
use moulin_mpc::hash::Digest;
use moulin_mpc::layout::Layout;
use moulin_mpc::parties::Side;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::program::Program;
use moulin_mpc::rounds::{around, commitments, nonces};
use moulin_mpc::session::{Coordinator, Next, Party, Session};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::wire::{Field, Route, Vector, write_values};
use zeroize::Zeroize;

/// The name of the design, with which the pool's tasks begin.
pub const DESIGN: [u8; 8] = *b"glaze/jn";
/// The same for a pool on squares.
pub const DESIGN_ON_SQUARES: [u8; 8] = *b"glaze/sq";
/// The number of the call that starts a pool, among the calls that take fresh bytes.
const START: u8 = 0;
/// The most blocks of a pool.
pub const MOST_BLOCKS: usize = 1 << 16;
/// Bounds on the chain and on the size of a block, which each row meets.
const LONGEST: [usize; 2] = [23, 1 << 10];

/// What a signer holds once its pool is ready. It cannot be copied, serves one signer, and is wiped when dropped.
/// It has no padding, which would take old bytes of the stack along, so the name lies in a box.
pub struct Ready {
    pub(crate) sid: [u8; 64],
    /// The digest of the session after the final check.
    pub(crate) last: [u8; 64],
    pub(crate) toss: [u8; 64],
    pub(crate) set: Vec<usize>,
    pub(crate) party: usize,
    pub(crate) group: [u8; 64],
    pub(crate) name: Box<Name>,
    pub(crate) blocks: usize,
    pub(crate) per_block: usize,
    /// Padded shares of E, 4 G of them, and of mu, by quartet.
    pub(crate) e: Vec<Fp>,
    pub(crate) mu: Vec<[Fp; 4]>,
    /// The own shares of the links, and the links.
    pub(crate) own_links: Vec<[Fp; 4]>,
    pub(crate) links: Vec<[Fp; 4]>,
    /// By place in the set: the nodes of the blocks in a row, and the tie. Only the own place and the verified ones are filled.
    pub(crate) nodes: Vec<Vec<u8>>,
    pub(crate) ties: Vec<[Fp; 4]>,
    /// By block: the seed, the cap and the digests of the leaves in a row.
    pub(crate) seeds: Vec<[u8; 32]>,
    pub(crate) caps: Vec<Vec<u8>>,
    pub(crate) leaves: Vec<Vec<u8>>,
    pub(crate) nu: [Fp; 4],
    /// In the tossed form: the early seed, the roots of the verified members by place, and the own halves in a row.
    /// There the nodes of all members are filled.
    pub(crate) early: [u8; 64],
    pub(crate) roots: Vec<Vec<u8>>,
    pub(crate) halves: Vec<u8>,
}

impl Drop for Ready {
    fn drop(&mut self) {
        self.e.zeroize();
        self.mu.zeroize();
        self.seeds.zeroize();
        self.caps.zeroize();
        self.leaves.zeroize();
        self.nu.zeroize();
        self.halves.zeroize();
    }
}

impl Ready {
    pub(crate) fn empty(s: &Setting, place: usize) -> Ready {
        Ready {
            sid: [0; 64],
            last: [0; 64],
            toss: [0; 64],
            set: s.set.clone(),
            party: s.set[place],
            group: s.group,
            name: Box::new(s.name),
            blocks: s.blocks,
            per_block: s.per_block,
            e: Vec::new(),
            mu: Vec::new(),
            own_links: Vec::with_capacity(s.quartets()),
            links: Vec::with_capacity(s.quartets()),
            nodes: vec![Vec::new(); s.set.len()],
            ties: vec![[Fp::ZERO; 4]; s.set.len()],
            seeds: vec![[0; 32]; s.blocks],
            caps: Vec::with_capacity(s.blocks),
            leaves: Vec::with_capacity(s.blocks),
            nu: [Fp::ZERO; 4],
            early: [0; 64],
            roots: vec![Vec::new(); s.set.len()],
            halves: Vec::new(),
        }
    }

    /// What is public of the pool.
    pub fn public(&self) -> Public {
        Public { sid: self.sid, last: self.last, set: self.set.clone(), blocks: self.blocks }
    }
}

/// What the coordinator holds of a ready pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Public {
    /// The name of the pool.
    pub sid: [u8; 64],
    /// The last digest.
    pub last: [u8; 64],
    /// The signer set.
    pub set: Vec<usize>,
    /// The count of blocks.
    pub blocks: usize,
}

/// The family of layouts that the caller approves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// Values lie in groups by their kind, which suits large pools.
    Kinds,
    /// Each product takes one square or a cross of two ciphertexts, which suits small pools.
    Squares,
    /// The same with a prefix tree in the chain. It saves rounds from 11 bits on, and in some pools below.
    Tree,
}

/// The places of a pool's values, by kinds or on squares.
enum Plan {
    Kinds(Placement),
    Squares(Slots),
}

impl Plan {
    fn layout(&self) -> &Layout {
        match self {
            Plan::Kinds(p) => p.layout(),
            Plan::Squares(p) => p.layout(),
        }
    }
}

/// The program of a pool, by kinds or on squares.
enum Steps {
    Kinds(Wiped<Gates>),
    Squares(Wiped<Squares>),
}

impl Steps {
    fn stage(&mut self, program: &mut Program) -> Result<bool, Abort> {
        match self {
            Steps::Kinds(x) => x.stage(program),
            Steps::Squares(x) => x.stage(program),
        }
    }

    fn keep(&self, program: &Program) -> Shares {
        match self {
            Steps::Kinds(x) => x.keep(program),
            Steps::Squares(x) => x.keep(program),
        }
    }

    fn links(&self, program: &mut Program, lambda: &[[Fp; 4]; 4]) {
        match self {
            Steps::Kinds(x) => x.links(program, lambda),
            Steps::Squares(x) => x.links(program, lambda),
        }
    }
}

/// A pool as its signers make it: the signer set, the count of blocks and the family, with what the group fixes.
#[derive(Clone, PartialEq, Eq)]
pub struct Request {
    setting: Setting,
    chain: usize,
    far: u64,
    comb: usize,
    signers: usize,
    parties: usize,
    form: Form,
    family: Family,
}

impl Request {
    /// The request for this many blocks of the group's row, among this signer set, on the layout by kinds.
    pub fn new(group: &Group, set: &[usize], blocks: usize) -> Self {
        Self::of(group, set, blocks, Family::Kinds)
    }

    /// The same in a family of layouts.
    pub fn of(group: &Group, set: &[usize], blocks: usize, family: Family) -> Self {
        let row = &group.row.core;
        let setting = Setting {
            set: set.to_vec(),
            group: group.digest,
            name: group.name,
            blocks,
            per_block: row.per_block,
            threshold: row.t,
            layout: group.follows.numbers.layout,
            secret: group.row.form.secret(),
            tossed: group.row.form.tossed(),
        };
        let (far, comb, form) = (group.follows.far, group.row.comb, group.row.form);
        Self { setting, chain: row.chain, far, comb, signers: row.signers, parties: row.n, form, family }
    }

    /// What the request fixes for List, Toss and Link.
    pub fn setting(&self) -> &Setting {
        &self.setting
    }

    /// The task: the design's name, the group, the set as indices from 1, and a name that binds the blocks, their size,
    /// the chain, far, the comb, the steering name and, on squares, the shape of the layout.
    fn task(&self, plan: &Plan) -> Task {
        let s = &self.setting;
        let mut name = [0u8; 64];
        let counts = [s.blocks as u32, s.per_block as u32, self.chain as u32, self.comb as u32];
        let mut bytes = Vec::with_capacity(16);
        for i in 0..counts.len() {
            bytes.extend_from_slice(&counts[i].to_le_bytes());
        }
        Draw::new("glaze-joined/pool-task", &[&bytes, &self.far.to_le_bytes(), &s.name]).fill(&mut name);
        let mut design = DESIGN;
        if let Plan::Squares(p) = plan {
            let (plain, shape) = (name, p.shape.bytes());
            Draw::new("glaze-joined/squares-task", &[&plain, &shape]).fill(&mut name);
            design = DESIGN_ON_SQUARES;
        }
        let mut signers = Vec::with_capacity(s.set.len());
        for i in 0..s.set.len() {
            signers.push((s.set[i] + 1) as u8);
        }
        let (kind, name) = (Kind::Batch, Some(name));
        Task { design, kind, attempts: 0, committee: s.group, signers, name, resharing: None }
    }

    /// The engine's reference seed, from the group: its escrow matrices are the key's.
    fn seed(&self) -> Digest {
        let mut seed = [0u8; 64];
        Draw::new("glaze-joined/engine-crs", &[&self.setting.group]).fill(&mut seed);
        seed
    }

    /// The placement, if the set rises, has the row's count of signers, two or more, and names parties of the row below
    /// 128, and if the pool fits the engine's caps.
    fn placement(&self) -> Result<Plan, Abort> {
        let s = &self.setting;
        let mut fits = s.set.len() >= 2 && s.set.len() == self.signers && s.blocks <= MOST_BLOCKS;
        fits &= self.chain <= LONGEST[0] && s.per_block <= LONGEST[1];
        fits &= s.threshold >= 2 && s.threshold <= s.set.len();
        for i in 0..s.set.len() {
            fits &= s.set[i] < 128 && s.set[i] < self.parties && (i == 0 || s.set[i - 1] < s.set[i]);
        }
        check(Abort::Task, fits)?;
        let (quartets, tree) = (s.quartets(), self.family == Family::Tree);
        if self.family == Family::Kinds {
            return Ok(Plan::Kinds(Placement::new(quartets, self.chain, self.comb).ok_or(Abort::Task)?));
        }
        // No statement covers squares under another form.
        check(Abort::Task, self.form == Form::PLAIN || self.form == Form::TOSSED)?;
        let shape = slots::choose(quartets, self.chain, self.comb, s.set.len(), tree).ok_or(Abort::Task)?;
        Ok(Plan::Squares(Slots::new(quartets, self.chain, self.comb, shape).ok_or(Abort::Task)?))
    }

    /// Expands what the pool's session reads of the reference string.
    pub fn expand(&self, crs: &mut Crs) -> Result<(), Abort> {
        let place = self.placement()?;
        crs.expand_for(Some(self.seed()), &self.task(&place).signers, place.layout());
        Ok(())
    }

    /// The place of the key's party, if the task is that of this request and the key serves it.
    pub(crate) fn admits(&self, key: &Key, task: &[u8]) -> Result<usize, Abort> {
        let place = self.placement()?;
        self.task(&place).is(task)?;
        self.place_of(key)
    }

    /// Whether the reference string holds what the session reads.
    pub(crate) fn held(&self, crs: &Crs) -> bool {
        match self.placement() {
            Ok(place) => crs.holds(Some(self.seed()), &self.task(&place).signers, place.layout()),
            Err(_) => false,
        }
    }

    /// The place of the key's party, if the key was dealt for this public key, set and row. The set is not empty.
    fn place_of(&self, key: &Key) -> Result<usize, Abort> {
        let s = &self.setting;
        let mut at = s.set.len();
        for i in 0..s.set.len() {
            if s.set[i] == key.id {
                at = i;
            }
        }
        check(Abort::Task, at < s.set.len() && key.pairs.len() > s.set[s.set.len() - 1])?;
        check(Abort::Task, key.group == s.group && key.set == s.set && key.row == s.name[0])?;
        check(Abort::Task, key.form == self.form)?;
        check(Abort::Task, crate::keys::keys_apart(&key.pairs, &key.set, key.id))?;
        Ok(at)
    }
}

/// The pair keys with the other members of the set, by place, with zeros at the own place.
fn by_place(key: &Key) -> Secret<Vec<u8>> {
    let mut keys = Secret::new(vec![0u8; PAIR_KEY * key.set.len()]);
    for place in 0..key.set.len() {
        if key.set[place] != key.id {
            keys[PAIR_KEY * place..PAIR_KEY * (place + 1)].copy_from_slice(&key.pairs[key.set[place]]);
        }
    }
    keys
}

/// The keys of the engine's channel, by place, with zeros at the own place.
fn engine_keys(pairs: &[u8], own: usize) -> Secret<Vec<u8>> {
    let mut keys = Secret::new(vec![0u8; pairs.len()]);
    for place in 0..pairs.len() / PAIR_KEY {
        if place != own {
            let (start, end) = (PAIR_KEY * place, PAIR_KEY * (place + 1));
            Draw::new("glaze-joined/engine-pair", &[&pairs[start..end]]).fill(&mut keys[start..end]);
        }
    }
    keys
}

fn lister(setting: &Setting, place: usize, key: &Key, coins: &[u8; 64]) -> Lister {
    let mut kappa = key.kappa();
    let out = Lister::new(setting, place, &kappa, coins);
    kappa.zeroize();
    out
}

fn listed(bytes: usize) -> Field {
    Field::new(Route::Listed, &[Vector::bytes(bytes)])
}

/// The round whose reply a session awaits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    /// The nonces and the engine's three rounds, by number.
    Engine(usize),
    Program,
    Roots,
    Early,
    List,
    Toss,
    Link,
    /// The final check's rounds, by number.
    Check(usize),
}

/// What a signer holds beside the engine: its pair keys by place, until List, and its state in the steps after the program.
struct Own {
    pairs: Secret<Vec<u8>>,
    lister: Lister,
}

/// One pool's session at a signer, or at the coordinator, which holds no secret.
pub struct Pool<E> {
    channel: Channel,
    coins: Coins,
    prep: Prep<E>,
    gates: Steps,
    phase: Phase,
    setting: Setting,
    own: Option<Own>,
}

impl<E: Engine> Pool<E> {
    fn new(channel: Channel, coins: Coins, place: Plan, request: &Request, own: Option<Own>) -> Self {
        let prep = Prep::new(place.layout());
        let gates = match place {
            Plan::Kinds(p) => Steps::Kinds(Wiped::new(Gates::new(&p, request.far))),
            Plan::Squares(p) => Steps::Squares(Wiped::new(Squares::new(p, request.far))),
        };
        Self { channel, coins, prep, gates, phase: Phase::Engine(0), setting: request.setting.clone(), own }
    }

    /// A signer's start on the coordinator's task, which must be that of the request the caller approved, for
    /// the group of its key, with 64 fresh secret bytes, not all zero. The caller raises the count in lasting
    /// storage before each start under this key. It gives the first message, a nonce. It serves bare forms.
    pub fn party(
        crs: &Crs,
        key: &Key,
        request: &Request,
        task: &[u8],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            check(Abort::Task, key.form.bare())?;
            let (pool, first) = Self::begin(crs, key, request, task, count, fresh)?;
            Party::begin(pool, first)
        })
    }

    /// The same for a key of any kind, with the first round. The caller wipes the stack.
    pub(crate) fn begin(
        crs: &Crs,
        key: &Key,
        request: &Request,
        task: &[u8],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<(Self, Round), Abort> {
        let place = request.placement()?;
        let expected = request.task(&place);
        expected.is(task)?;
        let at = request.place_of(key)?;
        check(Abort::Task, crs.holds(Some(request.seed()), &expected.signers, place.layout()))?;
        check(Abort::Draw, !blank(fresh))?;
        // Equal requests have one task, so only the count and the fresh bytes make the stream new.
        let mut asked = task.to_vec();
        asked.extend_from_slice(&count.to_le_bytes());
        let seed = Secret::new(key.hedge(START, &asked, fresh));
        let mut stream = Draw::new("glaze-joined/pool-coins", &[&seed[..]]);
        let mut parts = Secret::new([0u8; 192]);
        stream.fill(&mut parts[..]);
        let (mut string, mut later) = (Secret::new([0u8; 64]), Secret::new([0u8; 64]));
        string.copy_from_slice(&parts[64..128]);
        later.copy_from_slice(&parts[128..]);
        let coins = Coins::new(&parts[..64], &string);
        let first = Round::new(nonces(Side::Signers), vec![coins.nonce(&expected)]);
        let pairs = by_place(key);
        let channel = Channel::party(expected, 0, at, engine_keys(&pairs, at), Some(request.seed()));
        let own = Own { pairs, lister: lister(&request.setting, at, key, &later) };
        Ok((Self::new(channel, coins, place, request, Some(own)), first))
    }

    /// Whether the common part of the awaited reply holds the own entry at the own place, if this is the reply to List.
    pub(crate) fn lists_own(&self, common: &[u8]) -> bool {
        match &self.own {
            Some(own) if self.phase == Phase::List => own.lister.listed_in(common),
            _ => true,
        }
    }

    /// The coordinator of a pool, and the task to send to the signers.
    pub fn coordinator(request: &Request) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        let place = request.placement()?;
        let task = request.task(&place);
        let bytes = task.write();
        let channel = Channel::coordinator(task, 0, Some(request.seed()));
        let pool = Self::new(channel, Coins::none(), place, request, None);
        Ok((Coordinator::begin(pool, Round::silent(nonces(Side::Signers))), bytes))
    }

    /// The engine's rounds 1 to 3, on the replies to the nonces, the upload and the joint key.
    fn engine(&mut self, crs: &Crs, number: usize, landed: Landed) -> Result<Round, Abort> {
        let (before, step) = match number {
            0 => (vec![commitments(3)], Move::Upload),
            1 => (vec![moulin_mpc::rounds::toss(1)], Move::JointKey),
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

    /// The program's next round of openings, or the step after it once it has none.
    fn program(&mut self) -> Result<Round, Abort> {
        self.phase = Phase::Program;
        if self.gates.stage(&mut self.prep.program)? {
            return Ok(self.prep.opening(&self.channel));
        }
        if !self.setting.tossed {
            return self.list();
        }
        self.phase = Phase::Roots;
        let mut data = Vec::new();
        if let Some(own) = &mut self.own {
            data.push(own.lister.roots(&self.channel.sid)?);
        }
        Ok(Round::with_first(vec![listed(self.setting.rooted())], data))
    }

    /// The early toss, on the roots.
    fn early(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::Early;
        let mut data = Vec::new();
        if let Some(own) = &mut self.own {
            data.push(own.lister.early(landed.common(0), &self.channel.digest)?);
        }
        Ok(Round::with_first(vec![listed(crate::tossed::SECRET)], data))
    }

    fn list(&mut self) -> Result<Round, Abort> {
        self.phase = Phase::List;
        let mut data = Vec::new();
        if let Some(own) = &mut self.own {
            let (mut shares, sid) = (self.gates.keep(&self.prep.program), self.channel.sid);
            listing::pad(&mut shares, &own.pairs, self.channel.place, &self.setting.set, &sid);
            own.pairs = Secret::new(Vec::new());
            data.push(own.lister.list(&sid, shares)?);
        }
        Ok(Round::with_first(vec![listed(self.setting.entry())], data))
    }

    /// Toss, on the list.
    fn toss(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::Toss;
        let mut data = Vec::new();
        if let Some(own) = &mut self.own {
            data.push(own.lister.toss(landed.common(0), &self.channel.digest)?);
        }
        Ok(Round::with_first(vec![listed(self.setting.secret)], data))
    }

    /// Link, on the secrets. The links join the opened values of the program. The shares carry the pads of List and
    /// no pad of the engine. The coordinator only counts the links, so it needs no lambda'.
    fn link(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::Link;
        let (mut data, mut lambda) = (Vec::new(), [[Fp::ZERO; 4]; 4]);
        if let Some(own) = &mut self.own {
            let (seed, shares, entry) = own.lister.link(landed.common(0))?;
            let mut values = Vec::with_capacity(shares.len());
            for i in 0..shares.len() {
                values.push(moulin_core::field::Fp::from_i64(shares[i].to_u64() as i64));
            }
            (data, lambda) = (vec![write_values(&values), entry], toss::lambda(&seed));
        }
        self.gates.links(&mut self.prep.program, &lambda);
        Ok(Round::with_first(
            vec![Field::values(4 * self.setting.quartets()), listed(self.setting.tied())],
            data,
        ))
    }

    /// The start of the final check, on the links and the proofs on the key blocks.
    fn settle(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::Check(0);
        let sums: Vec<moulin_core::field::Fp> = landed.values(0);
        self.prep.program.receive(&sums);
        if let Some(own) = &mut self.own {
            let mut links = Vec::with_capacity(sums.len());
            for i in 0..sums.len() {
                links.push(Fp::new(sums[i].value()));
            }
            own.lister.settle(&links, landed.common(1))?;
        }
        self.prep.final_check(0, crs, &self.channel, &mut self.coins, landed)
    }
}

impl<E: Engine> Session for Pool<E> {
    type Context = Crs;
    type AtParty = Box<Ready>;
    type AtCoordinator = Public;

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
                self.program()?
            }
            Phase::Program => {
                self.prep.program.receive(&landed.values(0));
                self.program()?
            }
            Phase::Roots => self.early(landed)?,
            Phase::Early => {
                if let Some(own) = &mut self.own {
                    own.lister.seed(landed.common(0))?;
                }
                self.list()?
            }
            Phase::List => self.toss(landed)?,
            Phase::Toss => self.link(landed)?,
            Phase::Link => self.settle(crs, landed)?,
            Phase::Check(number) if number + 1 == CHECK_ROUNDS => return Ok(Next::Done),
            Phase::Check(number) => {
                self.phase = Phase::Check(number + 1);
                self.prep.final_check(number + 1, crs, &self.channel, &mut self.coins, landed)?
            }
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<moulin_core::field::Fp>> {
        self.prep.hand_out(self.channel.parties.count(), sums)
    }

    /// The ready pool, once the final check has passed.
    fn party_result(&mut self) -> Result<Box<Ready>, Abort> {
        due(self.own.take())?.lister.ready(&self.channel.digest)
    }

    fn coordinator_result(&mut self) -> Result<Public, Abort> {
        let (sid, last) = (self.channel.sid, self.channel.digest);
        Ok(Public { sid, last, set: self.setting.set.clone(), blocks: self.setting.blocks })
    }
}

#[cfg(feature = "lab")]
pub use lab::{View, dealt};

/// For tests alone: a pool on coins from a dealer, and a view of a ready pool.
#[cfg(feature = "lab")]
mod lab {
    use super::*;
    use glaze::params::{P, UNITS_PER_LN2};

    /// Copies of what a ready pool holds.
    pub struct View {
        /// The padded shares of E.
        pub e: Vec<Fp>,
        /// The padded shares of mu.
        pub mu: Vec<[Fp; 4]>,
        /// The own shares of the links.
        pub own_links: Vec<[Fp; 4]>,
        /// The links.
        pub links: Vec<[Fp; 4]>,
        /// The toss seed.
        pub toss: [u8; 64],
        /// The seeds of the blocks.
        pub seeds: Vec<[u8; 32]>,
        /// The mask of the tie.
        pub nu: [Fp; 4],
        /// The caps of the blocks.
        pub caps: Vec<Vec<u8>>,
        /// The digests of the leaves.
        pub leaves: Vec<Vec<u8>>,
        /// The own halves.
        pub halves: Vec<u8>,
    }

    impl Ready {
        /// The copies.
        pub fn view(&self) -> View {
            View {
                e: self.e.clone(),
                mu: self.mu.clone(),
                own_links: self.own_links.clone(),
                links: self.links.clone(),
                toss: self.toss,
                seeds: self.seeds.clone(),
                nu: self.nu,
                caps: self.caps.clone(),
                leaves: self.leaves.clone(),
                halves: self.halves.clone(),
            }
        }
    }

    fn exponential(d: &mut Draw, r: &Request) -> Fp {
        let k = (d.u64() | u64::MAX << 63).trailing_ones().min(r.chain as u32) as u64;
        let table = crate::gates::comb(r.comb.ilog2() as usize);
        let point = Fp::new(table[d.below(r.comb as u64) as usize]);
        point + Fp::new(if k as usize == r.chain { r.far } else { k * UNITS_PER_LN2 })
    }

    /// The work of each party in turn.
    fn each<T>(
        listers: &mut [Lister],
        mut work: impl FnMut(usize, &mut Lister) -> Result<T, Abort>,
    ) -> Result<Vec<T>, Abort> {
        listers.iter_mut().enumerate().map(|(p, l)| work(p, l)).collect()
    }

    /// A ready pool for the keys of one set, in the order of the set, with no engine: a dealer draws each E, lets change
    /// move the values, and shares them. The parties then run List, Toss and Link.
    #[allow(clippy::vec_box)]
    pub fn dealt(
        group: &Group,
        keys: &[Key],
        blocks: usize,
        seed: &[u8; 32],
        change: &dyn Fn(&mut [Fp]),
    ) -> Result<(Vec<Box<Ready>>, Public), Abort> {
        let r = Request::new(group, &keys[0].set, blocks);
        r.placement()?;
        let (s, mut d, mut sid) = (&r.setting, Draw::new("glaze-joined/test-dealer", &[seed]), [0u8; 64]);
        d.fill(&mut sid);
        let (members, coins) = (s.set.len(), 4 * s.quartets());
        let mut rest: Vec<Fp> = (0..coins).map(|_| exponential(&mut d, &r)).collect();
        change(&mut rest);
        let (mut shares, mut listers) = (Vec::new(), Vec::new());
        for p in 0..members {
            check(Abort::Task, keys.len() == members && r.place_of(&keys[p])? == p)?;
            let mut draw = || Fp::new(d.below(P));
            let e: Vec<Fp> = rest.iter().map(|&x| if p + 1 == members { x } else { draw() }).collect();
            let mu = (0..coins / 4).map(|_| [draw(), draw(), draw(), draw()]).collect();
            rest.iter_mut().zip(&e).for_each(|(x, &y)| *x -= y);
            let mut own = Shares { e, mu };
            listing::pad(&mut own, &by_place(&keys[p]), p, &s.set, &sid);
            shares.push(Some(own));
            let mut bytes = [0u8; 64];
            d.fill(&mut bytes);
            listers.push(lister(s, p, &keys[p], &bytes));
        }
        let digest = |part: &[u8]| {
            let mut out = [0u8; 64];
            Draw::new("glaze-joined/test-view", &[&sid, part]).fill(&mut out);
            out
        };
        if s.tossed {
            let roots = each(&mut listers, |_, l| l.roots(&sid))?.concat();
            let secrets = each(&mut listers, |_, l| l.early(&roots, &digest(&roots)))?.concat();
            each(&mut listers, |_, l| l.seed(&secrets))?;
        }
        let list = each(&mut listers, |p, l| l.list(&sid, due(shares[p].take())?))?.concat();
        let secrets = each(&mut listers, |_, l| l.toss(&list, &digest(&list)))?.concat();
        let linked = each(&mut listers, |_, l| l.link(&secrets))?;
        let links: Vec<Fp> = (0..coins).map(|i| linked.iter().fold(Fp::ZERO, |x, l| x + l.1[i])).collect();
        let entries: Vec<u8> = linked.iter().flat_map(|l| l.2.iter().copied()).collect();
        each(&mut listers, |_, l| l.settle(&links, &entries))?;
        let ready = each(&mut listers, |_, l| l.ready(&digest(&entries)))?;
        let public = ready[0].public();
        Ok((ready, public))
    }
}
