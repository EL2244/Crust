//! A pool: its request, the fields of its rounds, and its session at a signer, with List and Toss in the early order.
use crate::draws::Draws;
use crate::error::{Abort, check};
use crate::form::Params;
use crate::layout::Layout;
use crate::member::Member;
use crate::pairs::{Digest, Pairs};
use crate::params::{Form, MOST_PARTIES};
use crate::program::{Program, Record};
use crate::relation::{self, Block, Short};
use crate::session::{self, Plan, Session, Step as Move};
use crate::store::{Load, Loaded, Write};
use crate::strings::{self, SECRET, SHORT};
use glaze::draw::Draw;
use glaze_joined::keys::{Group, Key, Name, blank};
use glaze_joined::{toss, tossed};
use glaze_proof::Fp;
use moulin_core::field::Fp as Residue;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round, same};
use moulin_mpc::coins::{self, Coins};
use moulin_mpc::commitment;
use moulin_mpc::labels::Echo;
use moulin_mpc::pads::pad_openings;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::{commitments, nonces};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::toss::{Coin, Tosses};
use moulin_mpc::wire::{Field, Route, Vector, write_values};
use zeroize::{Zeroize, Zeroizing};

/// The name of the design, with which the tasks of pools begin.
pub const DESIGN: [u8; 8] = *b"glaze/lp";
/// The number of the call that starts a pool, for the hedge.
const START: u8 = 16;
/// The round of Multiply. The rounds of the program follow.
pub(crate) const MULTIPLY: usize = 6;
/// Bytes of a commitment to a piece of a toss.
const PIECE: usize = 128;

/// A pool as the caller approves it, with what group and store fix.
#[derive(Clone)]
pub struct Request {
    pub(crate) set: Vec<usize>,
    pub(crate) layout: Layout,
    pub(crate) plan: Plan,
    pub(crate) tossed: bool,
    pub(crate) far: u64,
    key: Digest,
    name: Name,
    store: Digest,
    form: Form,
}

impl Request {
    /// The request for so many blocks and groups among this set, on the named store. It refuses a set that does not
    /// rise, has another size than the row names or leaves the committee, and a pool outside the caps.
    pub fn new(
        group: &Group,
        store: &Digest,
        form: Form,
        set: &[usize],
        blocks: usize,
        groups: usize,
        tree: bool,
    ) -> Result<Request, Abort> {
        let (row, kind) = (&group.row.core, group.row.form);
        let mut fits = kind.bare() && kind.level == 192 && set.len() == row.signers;
        fits &= 2 <= row.t && row.t <= set.len() && set.len() <= MOST_PARTIES;
        for i in 0..set.len() {
            fits &= set[i] < row.n && (i == 0 || set[i - 1] < set[i]);
        }
        check(Abort::Task, fits)?;
        let layout = Layout::new(row.per_block, blocks, groups, row.chain, group.row.comb, tree);
        let (layout, tossed) = (layout.ok_or(Abort::Task)?, kind.tossed());
        let plan = layout.plan(if tossed { 3 } else { 5 });
        let (key, name, far) = (group.digest, group.name, group.follows.far);
        Ok(Request { set: set.to_vec(), layout, plan, tossed, far, key, name, store: *store, form })
    }

    /// The signer set.
    pub fn set(&self) -> &[usize] {
        &self.set
    }

    /// The counts of blocks and groups.
    pub fn counts(&self) -> [usize; 2] {
        [self.layout.blocks, self.layout.groups]
    }

    /// The rounds of the session, with round 0.
    pub fn rounds(&self) -> usize {
        MULTIPLY + self.layout.rounds() + 2
    }

    /// The round whose reply gives the toss seed. Commit may ride with the next one.
    pub fn seeded(&self) -> usize {
        if self.tossed { 4 } else { 2 }
    }

    pub(crate) fn task(&self) -> Task {
        let l = &self.layout;
        let counts = [l.blocks, l.per_block, l.groups, l.chain, l.index, l.tree as usize, self.plan.lanes];
        let (mut bytes, mut name) = (Vec::with_capacity(28), [0u8; 64]);
        for i in 0..counts.len() {
            bytes.extend_from_slice(&(counts[i] as u32).to_le_bytes());
        }
        let parts: [&[u8]; 5] =
            [&bytes, &self.far.to_le_bytes(), &self.name, &self.store, &self.form.bytes()];
        Draw::new("glaze-lasting/pool-task", &parts).fill(&mut name);
        let mut signers = Vec::with_capacity(self.set.len());
        for i in 0..self.set.len() {
            signers.push((self.set[i] + 1) as u8);
        }
        let (kind, name) = (Kind::Batch, Some(name));
        Task { design: DESIGN, kind, attempts: 0, committee: self.key, signers, name, resharing: None }
    }

    /// Bytes of an entry of List or of Roots: 48 for each block, and a commitment.
    fn entry(&self) -> usize {
        SHORT * self.layout.blocks + 64
    }

    /// The fields of a round.
    pub(crate) fn fields(&self, round: usize) -> Vec<Field> {
        let (listed, size) = (Field::new(Route::Listed, &[Vector::bytes(self.entry())]), self.set.len());
        match round {
            0 => nonces(Side::Signers),
            1 => {
                let mut out = vec![commitments(2), listed];
                out.append(&mut session::fields(Move::Upload, &self.plan, size));
                out
            }
            2 => echo(1, 64 + SECRET),
            3 => {
                let mut out = if self.tossed { vec![listed] } else { Vec::new() };
                out.append(&mut session::fields(Move::Project, &self.plan, size));
                out
            }
            4 => echo(2, if self.tossed { 64 + SECRET } else { 64 }),
            5 => session::fields(Move::Early, &self.plan, size),
            MULTIPLY => session::fields(Move::Multiply, &self.plan, size),
            _ => vec![Field::values(self.layout.openings(round - MULTIPLY - 1))],
        }
    }
}

/// The echo of a toss, on entries of so many bytes.
fn echo(toss: u8, bytes: usize) -> Vec<Field> {
    vec![Field::new(Route::Echo(Echo::Toss(toss)), &[Vector::bytes(bytes)])]
}

/// What List fixes, and the steps of a block read.
pub(crate) struct Listed {
    /// The padded shares of u by attempt, and of mu by block.
    pub(crate) e: Vec<Fp>,
    pub(crate) mu: Vec<[Fp; 4]>,
    /// By block: the seed, the cap and the digests of the leaves.
    pub(crate) seeds: Vec<[u8; 32]>,
    pub(crate) caps: Vec<Vec<u8>>,
    pub(crate) leaves: Vec<Vec<u8>>,
    /// All entries of List and, in the tossed form, of Roots, the early seed and the own halves.
    pub(crate) list: Vec<u8>,
    pub(crate) roots: Vec<u8>,
    pub(crate) early: Digest,
    pub(crate) halves: Vec<u8>,
    /// The secrets of Toss and of the early toss.
    secrets: [[u8; SECRET]; 2],
}

impl Drop for Listed {
    fn drop(&mut self) {
        self.e.zeroize();
        self.mu.zeroize();
        self.seeds.zeroize();
        self.caps.zeroize();
        self.secrets.zeroize();
        // Hash values. The translation to Lean leaves their wipe out.
        #[cfg(not(lean))]
        self.leaves.zeroize();
        #[cfg(not(lean))]
        self.halves.zeroize();
    }
}

/// What a step of the session gives.
pub(crate) enum Next {
    Send(Vec<u8>),
    Write(Write),
    Ready,
}

/// The session of a pool at a signer.
pub(crate) struct Run {
    pub(crate) request: Request,
    pub(crate) load: Load,
    pub(crate) place: usize,
    channel: Channel,
    coins: Coins,
    tosses: Tosses,
    /// The bytes behind List and behind the draws of the session, until round 1.
    later: Zeroizing<[[u8; 64]; 2]>,
    pairs: Option<Pairs>,
    pub(crate) session: Option<Session>,
    program: Option<Program>,
    pieces: Vec<u8>,
    /// The round whose reply comes next.
    round: usize,
    pub(crate) listed: Listed,
    pub(crate) toss: Option<Digest>,
    /// The opened values, once the pool is ready.
    pub(crate) record: Option<Record>,
}

fn due<T>(x: Option<T>) -> Result<T, Abort> {
    x.ok_or(Abort::State)
}

/// The same residue in the field of the proofs.
pub(crate) fn moved(x: Residue) -> Fp {
    Fp::new(x.value())
}

/// Whether the request names this key, its set and its kind, and this store.
fn names(group: &Group, key: &Key, loaded: &Loaded, request: &Request) -> bool {
    let ours = request.key == key.group && request.name == group.name && request.set == key.set;
    let stored = *loaded.name() == request.store && loaded.form() == request.form;
    ours && stored && request.tossed == key.form.tossed()
}

/// The tests of a start on key, task and store.
fn tested(
    group: &Group,
    key: &Key,
    loaded: &Loaded,
    request: &Request,
    task: &[u8],
) -> Result<(Member, Task, Load), Abort> {
    let (member, expected, load) = (Member::of(group, key)?, request.task(), loaded.load_name());
    check(Abort::Task, same(&expected.write(), task))?;
    check(Abort::Task, names(group, key, loaded, request))?;
    check(Abort::Task, loaded.serves(&member))?;
    loaded.admits(&load, &request.set)?;
    check(Abort::Task, relation::in_range(&Zeroizing::new(key.kappa())))?;
    Ok((member, expected, load))
}

/// The four strings of a start.
fn drawn(key: &Key, task: &[u8], count: u64, fresh: &[u8; 64]) -> Zeroizing<[[u8; 64]; 4]> {
    let mut asked = task.to_vec();
    asked.extend_from_slice(&count.to_le_bytes());
    let seed = Zeroizing::new(key.hedge(START, &asked, fresh));
    let (mut d, mut parts) =
        (Draw::new("glaze-lasting/pool-coins", &[&seed[..]]), Zeroizing::new([[0u8; 64]; 4]));
    for i in 0..4 {
        d.fill(&mut parts[i]);
    }
    parts
}

/// The layout of a block in this kind of proof.
fn shape(tossed: bool) -> Params {
    if tossed { relation::TOSSED } else { relation::PLAIN }
}

/// The shares of u by coin and of mu by block, under their pad.
fn padded(layout: &Layout, blocks: usize, session: &Session, sid: Digest) -> Secret<Vec<Residue>> {
    let coins = layout.coins();
    let mut shares = Secret::new(Vec::with_capacity(coins + 4 * blocks));
    for k in 0..coins {
        shares.push(session.slots()[layout.plain(k)]);
    }
    for x in 0..4 * blocks {
        shares.push(session.slots()[layout.mu(x / 4, x % 4)]);
    }
    session.pairs.add_zero_p("glaze-lasting/coin-pad", &[&sid], &mut shares);
    shares
}

impl Listed {
    /// The two secrets, the seeds of the blocks and the padded shares.
    fn fill(&mut self, d: &mut Draw, shares: &[Residue], coins: usize, blocks: usize) {
        d.fill(&mut self.secrets[0]);
        d.fill(&mut self.secrets[1]);
        for b in 0..blocks {
            d.fill(&mut self.seeds[b]);
        }
        self.e.reserve(coins);
        for k in 0..coins {
            self.e.push(moved(shares[k]));
        }
        for x in 0..4 * blocks {
            self.mu[x / 4][x % 4] = moved(shares[coins + x]);
        }
    }
}

impl Run {
    /// Round 0, on a task that equals the own one.
    pub(crate) fn start(
        group: &Group,
        key: &Key,
        loaded: &Loaded,
        request: &Request,
        task: &[u8],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<(Run, Vec<u8>), Abort> {
        let (member, expected, load) = tested(group, key, loaded, request, task)?;
        check(Abort::Bytes, !blank(fresh))?;
        let parts = drawn(key, task, count, fresh);
        let (coins, pairs) = (Coins::new(&parts[0], &parts[1]), Pairs::new(&member, &request.set));
        let first = Round::new(request.fields(0), vec![coins.nonce(&expected)]);
        let keys = Pairs::channel_keys(&member, &request.set);
        let (place, blocks) = (pairs.place, request.layout.blocks);
        let listed = Listed {
            e: Vec::new(),
            mu: vec![[Fp::ZERO; 4]; blocks],
            seeds: vec![[0; 32]; blocks],
            caps: Vec::with_capacity(blocks),
            leaves: Vec::with_capacity(blocks),
            list: Vec::new(),
            roots: Vec::new(),
            early: [0; 64],
            halves: Vec::new(),
            secrets: [[0; SECRET]; 2],
        };
        let mut run = Run {
            request: request.clone(),
            load,
            place,
            channel: Channel::party(expected, 0, place, keys, None),
            coins,
            tosses: Tosses::new(1, 2),
            later: Zeroizing::new([parts[2], parts[3]]),
            pairs: Some(pairs),
            session: None,
            program: None,
            pieces: Vec::new(),
            round: 0,
            listed,
            toss: None,
            record: None,
        };
        let message = due(run.channel.send(first))?;
        Ok((run, message))
    }

    pub(crate) fn sid(&self) -> &Digest {
        &self.channel.sid
    }

    /// The last digest of the session, once the pool is ready.
    pub(crate) fn last(&self) -> &Digest {
        &self.channel.digest
    }

    fn party(&self) -> usize {
        self.request.set[self.place]
    }

    fn blocks(&self) -> usize {
        self.request.layout.blocks
    }

    /// Bytes of an entry of List or of Roots.
    fn size(&self) -> usize {
        self.request.entry()
    }

    fn send(&mut self, data: Vec<Vec<u8>>) -> Result<Next, Abort> {
        self.round += 1;
        let round = Round::new(self.request.fields(self.round), data);
        Ok(Next::Send(due(self.channel.send(round))?))
    }

    /// Takes a reply. The caller ends the run at a refusal.
    pub(crate) fn take(
        &mut self,
        key: &Key,
        loaded: &mut Loaded,
        last: Option<Digest>,
        reply: &[u8],
    ) -> Result<Next, Abort> {
        let before = self.channel.digest;
        let landed = self.channel.receive(reply)?;
        check(Abort::State, self.round > 0 || last != Some(self.channel.sid))?;
        match self.round {
            0 => self.upload(key, loaded),
            1 => self.uploaded(loaded, &before, &landed),
            2 => self.project(key, &before, &landed),
            3 => self.projected(&landed),
            4 => self.early(loaded, &before, &landed),
            5 => self.test(loaded, &before, &landed),
            MULTIPLY => self.multiplied(&landed),
            _ => self.opened(&landed),
        }
    }

    /// The column tests of the early test, after which a write is owed.
    fn test(&mut self, loaded: &mut Loaded, before: &Digest, landed: &Landed) -> Result<Next, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        Ok(Next::Write(session.test_early(loaded, before, landed, 0)?))
    }

    /// The sums of a round of openings.
    fn opened(&mut self, landed: &Landed) -> Result<Next, Abort> {
        let Some(program) = &mut self.program else { return Err(Abort::State) };
        program.take(&landed.values(0));
        self.open()
    }

    /// Multiply, once the marks of the early test are written.
    pub(crate) fn multiply(&mut self, loaded: &Loaded) -> Result<Vec<u8>, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let data = session.multiply(loaded)?;
        match self.send(data)? {
            Next::Send(message) => Ok(message),
            _ => Err(Abort::State),
        }
    }

    fn upload(&mut self, key: &Key, loaded: &Loaded) -> Result<Next, Abort> {
        let (sid, party) = (self.channel.sid, self.party());
        self.coins.derive(&sid);
        let pieces = self.tosses.draw(&self.channel, &self.coins)?;
        self.coins.erase(coins::Key::Early);
        let (draws, pairs) = (Draws::new(&self.later[1], &sid), due(self.pairs.take())?);
        let (session, mut data) =
            Session::upload(loaded, pairs, self.request.plan.clone(), &sid, &self.channel.digest, draws)?;
        let mut d = Draw::new("glaze-lasting/list", &[&self.later[0], &sid, &(party as u16).to_le_bytes()]);
        self.later.zeroize();
        let layout = &self.request.layout;
        let shares = padded(layout, layout.blocks, &session, sid);
        self.listed.fill(&mut d, &shares, layout.coins(), layout.blocks);
        self.session = Some(session);
        let entry = if self.request.tossed { self.roots(key) } else { self.list(key) };
        let mut all = vec![pieces, entry];
        all.append(&mut data);
        self.send(all)
    }

    fn block(&self, key: &Key, b: usize) -> Block {
        let context = toss::context(self.sid(), self.party(), b as u32);
        Block { context, seed: self.listed.seeds[b], kappa: key.kappa() }
    }

    /// Roots, in the tossed form.
    fn roots(&mut self, key: &Key) -> Vec<u8> {
        let mut entry = Vec::with_capacity(self.size());
        for b in 0..self.blocks() {
            entry.extend_from_slice(&self.root(key, b)[..SHORT]);
        }
        entry.extend_from_slice(&tossed::early_commit(self.sid(), self.party(), &self.listed.secrets[1]));
        entry
    }

    /// The root of block b. Its cap stays.
    fn root(&mut self, key: &Key, b: usize) -> Short {
        let (root, cap) = relation::tossed::root(&self.block(key, b));
        self.listed.caps.push(cap);
        root
    }

    /// List: a node for each block, and the commitment to the secret of Toss.
    fn list(&mut self, key: &Key) -> Vec<u8> {
        let mut entry = Vec::with_capacity(self.size());
        for b in 0..self.blocks() {
            entry.extend_from_slice(&self.node(key, b)[..SHORT]);
        }
        entry.extend_from_slice(&strings::toss_commit(self.sid(), self.party(), &self.listed.secrets[0]));
        entry
    }

    /// The digests of the leaves of block b.
    fn leaves(&self, block: &Block, b: usize) -> Vec<Short> {
        let per = self.request.layout.per_block;
        let mut pre = Vec::with_capacity(per);
        for k in b * per..(b + 1) * per {
            let mut fixed = strings::fixed(&block.context, &block.seed, k);
            pre.push(strings::pre(&fixed, self.listed.e[k], &self.listed.mu[b]));
            fixed.direction.zeroize();
        }
        relation::leaves(&shape(self.request.tossed), block, (b * per) as u64, &pre)
    }

    /// The node of block b. The digests of its leaves stay, with its cap or its half.
    fn node(&mut self, key: &Key, b: usize) -> Short {
        let block = self.block(key, b);
        let leaves = self.leaves(&block, b);
        #[cfg(not(lean))]
        let leaves = Zeroizing::new(leaves);
        let over = strings::root_and_path(&block.context, &leaves, 0).0;
        self.listed.leaves.push(strings::packed(&leaves));
        if self.request.tossed {
            let at = self.size() * self.place + SHORT * b;
            let root = strings::shorts(&self.listed.roots[at..at + SHORT])[0];
            let gamma = relation::tossed::coefficients(&self.listed.early, &block.context);
            let half = tossed::half(&block.context, &relation::tossed::digest(&block, &root, &gamma), &over);
            // The halves get their room at once, since a list that grows leaves copies behind.
            #[cfg(not(lean))]
            self.listed.halves.reserve_exact(SHORT * (self.request.layout.blocks - b));
            self.listed.halves.extend_from_slice(&half[..SHORT]);
            tossed::node(
                &block.context,
                &half[..SHORT],
                &tossed::call_secret(&block.context, &block.seed)[..],
            )
        } else {
            let (digest, cap) = relation::commit(&block);
            self.listed.caps.push(cap);
            strings::node(&block.context, &digest, &over)
        }
    }

    /// The own piece of a toss, and the secret that its echo carries.
    fn opening(&mut self, toss: u8, secret: Option<usize>) -> Result<Next, Abort> {
        let mut entry = self.tosses.opening(toss);
        if let Some(i) = secret {
            entry.extend_from_slice(&self.listed.secrets[i]);
            self.listed.secrets[i].zeroize();
        }
        self.send(vec![entry])
    }

    fn uploaded(&mut self, loaded: &Loaded, before: &Digest, landed: &Landed) -> Result<Next, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        session.uploaded(loaded, before, landed, 2)?;
        self.pieces = landed.common(0).to_vec();
        if self.request.tossed {
            self.listed.roots = landed.common(1).to_vec();
        } else {
            self.listed.list = landed.common(1).to_vec();
        }
        self.opening(1, Some(self.request.tossed as usize))
    }

    /// C5: the toss, and the secrets that came with the openings.
    fn total(&self, number: u8, landed: &Landed) -> Result<(Coin, Vec<u8>), Abort> {
        let (mut sum, mut secrets, mut opens) = ([0u8; 64], Vec::new(), true);
        for l in 0..self.request.set.len() {
            let (at, entry) = (PIECE * (2 * l + number as usize - 1), landed.entry(0, l));
            let listed = &self.pieces[at..at + PIECE];
            let (piece, holds) =
                commitment::open(&self.channel, l, Echo::Toss(number), listed, &entry[..64], 64);
            let mut carry = 0u32;
            for i in 0..64 {
                carry += sum[i] as u32 + piece[i] as u32;
                sum[i] = carry as u8;
                carry >>= 8;
            }
            opens &= holds;
            secrets.extend_from_slice(&entry[64..]);
        }
        check(Abort::Opening, opens)?;
        Ok((Coin::on(self.channel.sid, number as u16, sum), secrets))
    }

    /// Whether each secret opens the commitment at the end of its member's entry.
    fn opens(&self, entries: &[u8], secrets: &[u8], early: bool) -> Result<(), Abort> {
        let (size, sid, set, mut opens) = (self.size(), self.sid(), &self.request.set, true);
        for l in 0..set.len() {
            let (party, secret) = (set[l], &secrets[SECRET * l..SECRET * (l + 1)]);
            let due = if early {
                tossed::early_commit(sid, party, secret)
            } else {
                strings::toss_commit(sid, party, secret)
            };
            opens &= same(&due, &entries[size * (l + 1) - 64..size * (l + 1)]);
        }
        check(Abort::Opening, opens)
    }

    fn seed(&mut self, before: &Digest, secrets: &[u8]) -> Result<(), Abort> {
        self.opens(&self.listed.list, secrets, false)?;
        self.toss = Some(strings::toss_seed(&self.request.key, &self.request.name, before, secrets));
        Ok(())
    }

    /// The seed that the secrets of round 2 give.
    fn first_seed(&mut self, before: &Digest, secrets: Vec<u8>) -> Result<(), Abort> {
        if self.request.tossed {
            self.opens(&self.listed.roots, &secrets, true)?;
            self.listed.early = tossed::early(&self.request.key, &self.request.name, before, &secrets);
            Ok(())
        } else {
            self.seed(before, &secrets)
        }
    }

    /// The same for round 4, whose secrets come in the tossed form alone.
    fn second_seed(&mut self, before: &Digest, secrets: Vec<u8>) -> Result<(), Abort> {
        if self.request.tossed { self.seed(before, &secrets) } else { Ok(()) }
    }

    fn project(&mut self, key: &Key, before: &Digest, landed: &Landed) -> Result<Next, Abort> {
        let (coin, secrets) = self.total(1, landed)?;
        self.first_seed(before, secrets)?;
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let mut data = session.project(&coin)?;
        let mut all = if self.request.tossed { vec![self.list(key)] } else { Vec::new() };
        all.append(&mut data);
        self.send(all)
    }

    fn projected(&mut self, landed: &Landed) -> Result<Next, Abort> {
        let tossed = self.request.tossed;
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        session.projected(landed, tossed as usize)?;
        if tossed {
            self.listed.list = landed.common(0).to_vec();
        }
        self.opening(2, if tossed { Some(0) } else { None })
    }

    fn early(&mut self, loaded: &Loaded, before: &Digest, landed: &Landed) -> Result<Next, Abort> {
        let (coin, secrets) = self.total(2, landed)?;
        self.second_seed(before, secrets)?;
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let data = session.early(loaded, &coin, &self.channel.digest)?;
        self.send(data)
    }

    fn multiplied(&mut self, landed: &Landed) -> Result<Next, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let (opened, r) = (session.multiplied(landed, 0)?, &self.request);
        let (slots, squares) = (session.slots(), session.squares());
        self.program = Some(Program::start(&r.layout, r.far, slots, squares, self.place == 0, opened)?);
        self.open()
    }

    /// The next round of openings, or the end of the session.
    fn open(&mut self) -> Result<Next, Abort> {
        let Some(program) = &mut self.program else { return Err(Abort::State) };
        match program.next() {
            Some(mut shares) => {
                pad_openings(&self.channel, &mut shares);
                self.send(vec![write_values(&shares)])
            }
            None => {
                self.record = Some(due(self.program.take())?.record());
                Ok(Next::Ready)
            }
        }
    }

    /// The 48 bytes of member l for block b among the entries of List or of Roots.
    pub(crate) fn entry_of<'a>(&self, entries: &'a [u8], l: usize, b: usize) -> &'a [u8] {
        let at = self.request.entry() * l + SHORT * b;
        &entries[at..at + SHORT]
    }
}

/// Changes for a cheating signer in tests.
#[cfg(feature = "lab")]
impl Run {
    pub(crate) fn bend_secret(&mut self, which: usize) {
        self.listed.secrets[which][0] ^= 1;
    }

    pub(crate) fn rename(&mut self, sid: &Digest) {
        self.channel.sid = *sid;
    }

    pub(crate) fn bend_pieces(&mut self) {
        let mut coins = Coins::new(&[1; 64], &[2; 64]);
        coins.derive(&self.channel.sid);
        self.tosses = Tosses::new(1, 2);
        self.tosses.draw(&self.channel, &coins).expect("pieces");
    }
}
