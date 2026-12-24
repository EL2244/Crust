//! A pool: its request, the fields of its rounds, and its session at a signer. Names (far, C5) are those of
//! specs/glaze-lasting.md.
use crate::chain::{Chain, fold};
use crate::class::Class;
use crate::draws::Draws;
use crate::error::{Abort, WipedVec, check};
use crate::layout::Layout;
use crate::member::Member;
use crate::pairs::{Digest, Pairs};
use crate::params::{Form, MOST_PARTIES};
use crate::program::{self, Program, Record};
use crate::relation::{self, Block, Numbers, Places};
use crate::session::{self, Plan, Session, Step as Move};
use crate::store::{Load, Loaded, Write};
use crate::strings::{self, SECRET, SHORT};
use glaze::draw::Draw;
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key, Name, blank};
use glaze_joined::toss;
use glaze_proof::Fp;
use moulin_core::field::Fp as Slot;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round, same};
use moulin_mpc::coins::{self, Coins};
use moulin_mpc::commitment;
use moulin_mpc::labels::Echo;
use moulin_mpc::pads::pad_openings;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::{commitments, nonces};
use moulin_mpc::task::Kind::Batch;
use moulin_mpc::task::Task;
use moulin_mpc::toss::{Coin, Tosses};
use moulin_mpc::wire::{Field, Route, Vector, common_to, fits, len, private_to, read_into, write_values};
use zeroize::{Zeroize, Zeroizing};

/// The name of the design, with which the tasks of pools begin.
pub const DESIGN: [u8; 8] = *b"glaze/lv";
/// The number of the call that starts a pool, for the hedge.
const START: u8 = 16;
/// The most rounds of a program under one block ahead.
const MOST_AHEAD: usize = 4;
/// Bytes of a commitment to a piece of a toss.
const PIECE: usize = 128;

/// The rounds of a session. All rounds from Multiply on form the chain.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stage {
    Nonces,
    Upload,
    Toss,
    Project,
    Early,
    Chain,
}

/// The fields that the caller picks beside the counts.
#[derive(Clone, Copy, Debug)]
pub struct Levers {
    /// The class.
    pub class: Class,
    /// Whether the halves of a coin take the tree.
    pub tree: bool,
    /// Whether later blocks open on a word.
    pub ahead: bool,
}

/// A pool as the caller approves it, with what group and store fix.
#[derive(Clone)]
pub struct Request {
    pub(crate) set: Vec<usize>,
    pub(crate) layout: Layout,
    pub(crate) plan: Plan,
    pub(crate) numbers: Numbers,
    pub(crate) far: u64,
    pub(crate) ahead: bool,
    key: Digest,
    name: Name,
    store: Digest,
    form: Form,
}

/// The numbers of the group's row that the proof reads.
fn numbers(group: &Group) -> Numbers {
    let (n, tau) = (&group.follows.numbers, group.row.core.format.tau() as i64);
    Numbers { m0: n.m0, m1: n.m1, b: n.b, constant: n.constant, slack: n.slack, tau }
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
        levers: Levers,
    ) -> Result<Request, Abort> {
        let (row, kind) = (&group.row.core, group.row.form);
        let numbers = numbers(group);
        let mut fits = kind == Kind::PLAIN && set.len() == row.signers && relation::takes(&numbers);
        fits &= 2 <= row.t && row.t <= set.len() && set.len() <= MOST_PARTIES;
        for i in 0..set.len() {
            fits &= set[i] < row.n && (i == 0 || set[i - 1] < set[i]);
        }
        check(Abort::Task, fits)?;
        let Levers { class, tree, ahead } = levers;
        let layout = Layout::new(row.per_block, blocks, groups, row.chain, group.row.comb, tree, class);
        let layout = layout.ok_or(Abort::Task)?;
        check(Abort::Task, !ahead || layout.rounds() <= MOST_AHEAD)?;
        let plan = layout.plan();
        let (key, name, far) = (group.digest, group.name, group.follows.far);
        Ok(Request { set: set.to_vec(), layout, plan, numbers, far, ahead, key, name, store: *store, form })
    }

    /// The signer set.
    pub fn set(&self) -> &[usize] {
        &self.set
    }

    /// The counts of blocks and groups.
    pub fn counts(&self) -> [usize; 2] {
        [self.layout.blocks, self.layout.groups]
    }

    /// What a round holds. With hashed projections z leaves beside the toss.
    pub(crate) fn stage(&self, round: usize) -> Stage {
        let order = [Stage::Nonces, Stage::Upload, Stage::Toss, Stage::Project, Stage::Early];
        let at = round + (round > 2 && self.plan.class.hashed()) as usize;
        if at < order.len() { order[at] } else { Stage::Chain }
    }

    pub(crate) fn task(&self) -> Task {
        let l = &self.layout;
        let (class, tree, ahead) = (self.plan.class.number() as usize, l.tree as usize, self.ahead as usize);
        let counts = [l.blocks, l.per_block, l.groups, l.chain, l.index, tree, class, ahead];
        let (mut bytes, mut name) = (Vec::with_capacity(32), [0u8; 64]);
        for i in 0..counts.len() {
            bytes.extend_from_slice(&(counts[i] as u32).to_le_bytes());
        }
        let parts: [&[u8]; 5] =
            [&bytes, &self.far.to_le_bytes(), &self.name, &self.store, &self.form.bytes()];
        Draw::new("glaze-levers/pool-task", &parts).fill(&mut name);
        let mut signers = Vec::with_capacity(self.set.len());
        for i in 0..self.set.len() {
            signers.push((self.set[i] + 1) as u8);
        }
        let (kind, name) = (Batch, Some(name));
        Task { design: DESIGN, kind, attempts: 0, committee: self.key, signers, name, resharing: None }
    }

    /// Bytes of an entry of List: 48 for each block, and a commitment.
    fn entry(&self) -> usize {
        SHORT * self.layout.blocks + 64
    }

    /// Bytes of the listed part of a proof, with its path.
    pub(crate) fn listed(&self, group: &Group) -> usize {
        SHORT * strings::depth(group.row.core.per_block) + relation::listed_bytes(&self.numbers)
    }

    /// The fields of a round on the channel. The chain has none.
    pub(crate) fn fields(&self, round: usize) -> Vec<Field> {
        let listed = Field::new(Route::Listed, &[Vector::bytes(self.entry())]);
        let (mut out, more) = match self.stage(round) {
            Stage::Nonces => (nonces(Side::Signers), None),
            Stage::Upload => (vec![commitments(1), listed], Some(Move::Listed)),
            Stage::Toss => {
                let echo = Field::new(Route::Echo(Echo::Toss(1)), &[Vector::bytes(64 + SECRET)]);
                (vec![echo], if self.plan.class.hashed() { Some(Move::Project) } else { None })
            }
            Stage::Project => (Vec::new(), Some(Move::Project)),
            Stage::Early => (Vec::new(), Some(Move::Early)),
            Stage::Chain => (Vec::new(), None),
        };
        if let Some(step) = more {
            out.append(&mut session::fields(step, &self.plan));
        }
        out
    }
}

/// What List fixes, and the steps of a block read.
pub(crate) struct Listed {
    /// The padded shares of u by attempt, and of mu by block.
    pub(crate) e: Vec<Fp>,
    pub(crate) mu: Vec<[Fp; 4]>,
    /// By block: the seed and the digests of the leaves.
    pub(crate) seeds: Vec<[u8; 32]>,
    pub(crate) leaves: Vec<Vec<u8>>,
    /// All entries of List.
    pub(crate) list: Vec<u8>,
    /// The secret of Toss.
    secret: [u8; SECRET],
}

impl Drop for Listed {
    fn drop(&mut self) {
        self.e.zeroize();
        self.mu.zeroize();
        self.seeds.zeroize();
        self.secret.zeroize();
        // Hash values. The translation to Lean leaves their wipe out.
        #[cfg(not(lean))]
        self.leaves.zeroize();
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
    chain: Chain,
    /// By block: its program while it runs.
    programs: WipedVec<Option<Program>>,
    /// The bytes of toss 1.
    tossed: Digest,
    pieces: Vec<u8>,
    /// The round whose reply comes next.
    round: usize,
    pub(crate) listed: Listed,
    pub(crate) toss: Option<Digest>,
    /// By block, once it is ready: the opened values, and the digest after its last openings.
    pub(crate) ready: WipedVec<Option<(Record, Digest)>>,
    /// The spare sums.
    pub(crate) spare: Vec<Slot>,
}

fn due<T>(x: Option<T>) -> Result<T, Abort> {
    x.ok_or(Abort::State)
}

/// The same residue in the field of the proofs.
pub(crate) fn moved(x: Slot) -> Fp {
    Fp::new(x.value())
}

/// The node of a block, on its name and the root over its leaves.
pub(crate) fn node(context: &[u8], root: &relation::Short) -> [u8; SHORT] {
    let mut out = [0u8; SHORT];
    Draw::new("glaze-samples/node", &[context, &root[..SHORT]]).fill(&mut out);
    out
}

/// Whether the request names this group, key and store.
fn names(group: &Group, key: &Key, loaded: &Loaded, request: &Request) -> bool {
    let ours = request.key == key.group && request.name == group.name && request.set == key.set;
    let stored = *loaded.name() == request.store && loaded.form() == request.form;
    ours && stored && key.form == Kind::PLAIN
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
    check(Abort::Task, request.numbers == numbers(group))?;
    check(Abort::Task, loaded.serves(&member))?;
    loaded.admits(&load, &request.set)?;
    Ok((member, expected, load))
}

/// The four strings of a start.
fn drawn(key: &Key, task: &[u8], count: u64, fresh: &[u8; 64]) -> Zeroizing<[[u8; 64]; 4]> {
    let mut asked = task.to_vec();
    asked.extend_from_slice(&count.to_le_bytes());
    let seed = Zeroizing::new(key.hedge(START, &asked, fresh));
    let (mut d, mut parts) =
        (Draw::new("glaze-samples/pool-coins", &[&seed[..]]), Zeroizing::new([[0u8; 64]; 4]));
    for i in 0..4 {
        d.fill(&mut parts[i]);
    }
    parts
}

/// The shares of u by coin and of mu by block, under their pad.
fn padded(layout: &Layout, blocks: usize, session: &Session, sid: Digest) -> Secret<Vec<Slot>> {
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

/// Shares to send. Squares enter under their pad, later openings and spare sums before theirs.
type Shares = Secret<Vec<Slot>>;

/// Appends the shares of the squares of block b, under their pad.
fn add_squares(layout: &Layout, session: &Session, digest: &Digest, b: usize, out: &mut Shares) {
    let mut shares = program::squares(layout, b, session.products());
    session.pairs.add_zero_p("glaze-levers/square", &[&(b as u32).to_le_bytes(), digest], &mut shares);
    out.extend_from_slice(&shares);
}

/// The same for these blocks.
fn all_squares(layout: &Layout, session: &Session, digest: Digest, blocks: &[usize], out: &mut Shares) {
    for i in 0..blocks.len() {
        add_squares(layout, session, &digest, blocks[i], out);
    }
}

/// Appends the next openings of a program. False, with nothing added, if it has none.
fn add_openings(program: &Option<Program>, out: &mut Shares) -> bool {
    let Some(program) = program else { return false };
    let Some(shares) = program.next() else { return false };
    out.extend_from_slice(&shares);
    true
}

/// The same for the programs that run. False if one has none.
fn all_openings(programs: &[Option<Program>], running: &[[usize; 2]], out: &mut Shares) -> bool {
    let mut runs = true;
    for i in 0..running.len() {
        runs &= add_openings(&programs[running[i][0]], out);
    }
    runs
}

/// Appends the spare sums, in their round.
fn add_spare(layout: &Layout, session: &Session, now: bool, out: &mut Shares) {
    if now {
        out.extend_from_slice(&program::spare_sums(layout, session.slots(), session.products()));
    }
}

impl Listed {
    /// The secret, the seeds of the blocks and the padded shares.
    fn fill(&mut self, d: &mut Draw, shares: &[Slot], coins: usize, blocks: usize) {
        d.fill(&mut self.secret);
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
            leaves: Vec::with_capacity(blocks),
            list: Vec::new(),
            secret: [0; SECRET],
        };
        let (mut programs, mut ready) = (WipedVec::with_capacity(blocks), WipedVec::with_capacity(blocks));
        for _ in 0..blocks {
            programs.push(None);
            ready.push(None);
        }
        let mut run = Run {
            request: request.clone(),
            load,
            place,
            channel: Channel::party(expected, 0, place, keys, None),
            coins,
            tosses: Tosses::new(1, 1),
            later: Zeroizing::new([parts[2], parts[3]]),
            pairs: Some(pairs),
            session: None,
            chain: Chain::new(&request.layout, request.ahead),
            programs,
            tossed: [0; 64],
            pieces: Vec::new(),
            round: 0,
            listed,
            toss: None,
            ready,
            spare: Vec::new(),
        };
        let message = due(run.channel.send(first))?;
        Ok((run, message))
    }

    pub(crate) fn sid(&self) -> &Digest {
        &self.channel.sid
    }

    /// Whether no reply is due any more.
    pub(crate) fn over(&self) -> bool {
        self.chain.over()
    }

    /// The opened values and the digest of a ready block.
    pub(crate) fn of_block(&self, b: usize) -> Result<(&Record, &Digest), Abort> {
        match &self.ready[b] {
            Some((record, digest)) => Ok((record, digest)),
            None => Err(Abort::State),
        }
    }

    fn party(&self) -> usize {
        self.request.set[self.place]
    }

    fn blocks(&self) -> usize {
        self.request.layout.blocks
    }

    /// The message of the next round: the fields, and what rides beside them.
    fn send(&mut self, data: Vec<Vec<u8>>, beside: &[u8]) -> Result<Vec<u8>, Abort> {
        self.round += 1;
        let mut message = due(self.channel.send(Round::new(self.request.fields(self.round), data)))?;
        message.extend_from_slice(beside);
        Ok(message)
    }

    /// Takes a reply. The caller ends the run at a refusal.
    pub(crate) fn take(
        &mut self,
        key: &Key,
        loaded: &mut Loaded,
        last: Option<Digest>,
        reply: &[u8],
    ) -> Result<Next, Abort> {
        let (before, stage) = (self.channel.digest, self.request.stage(self.round));
        let (fields, parties) = (self.request.fields(self.round), &self.channel.parties);
        let cut =
            len(&common_to(&fields, parties, self.place)) + len(&private_to(&fields, parties, self.place));
        let beside = stage == Stage::Upload || stage == Stage::Chain;
        check(Abort::Form, cut == reply.len() || (beside && cut < reply.len()))?;
        let landed = self.channel.receive(&reply[..cut])?;
        check(Abort::State, self.round > 0 || last != Some(self.channel.sid))?;
        match stage {
            Stage::Nonces => Ok(Next::Send(self.upload(key, loaded)?)),
            Stage::Upload => Ok(Next::Send(self.uploaded(loaded, &before, &landed, &reply[cut..])?)),
            Stage::Toss => Ok(Next::Send(self.toss(loaded, &before, &landed)?)),
            Stage::Project => Ok(Next::Send(self.early(loaded, &landed, 0)?)),
            Stage::Early => self.test(loaded, &before, &landed),
            Stage::Chain => self.chained(reply),
        }
    }

    /// The digit tests of the early test, after which a write is owed.
    fn test(&mut self, loaded: &mut Loaded, before: &Digest, landed: &Landed) -> Result<Next, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        Ok(Next::Write(session.test_early(loaded, before, landed, 0)?))
    }

    /// Multiply, once the marks of the early test are written.
    pub(crate) fn multiply(&mut self, loaded: &Loaded) -> Result<Vec<u8>, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let mut beside = session.multiply(loaded)?;
        beside.extend_from_slice(&self.values()?);
        self.send(Vec::new(), &beside)
    }

    fn upload(&mut self, key: &Key, loaded: &Loaded) -> Result<Vec<u8>, Abort> {
        let (sid, party) = (self.channel.sid, self.party());
        self.coins.derive(&sid);
        let pieces = self.tosses.draw(&self.channel, &self.coins)?;
        self.coins.erase(coins::Key::Early);
        let (draws, pairs) = (Draws::new(&self.later[1], &sid), due(self.pairs.take())?);
        let (session, masks, mut beside, frames) =
            Session::upload(loaded, pairs, self.request.plan.clone(), &sid, &self.channel.digest, draws)?;
        let mut d = Draw::new("glaze-samples/list", &[&self.later[0], &sid, &(party as u16).to_le_bytes()]);
        self.later.zeroize();
        let layout = &self.request.layout;
        let shares = padded(layout, layout.blocks, &session, sid);
        self.listed.fill(&mut d, &shares, layout.coins(), layout.blocks);
        self.session = Some(session);
        beside.extend_from_slice(&frames);
        let all = vec![pieces, self.list(key, loaded), masks];
        self.send(all, &beside)
    }

    /// What names the places of block b of a member.
    pub(crate) fn places(&self, loaded: &Loaded, prover: usize, block: usize) -> Places {
        Places { setup: loaded.store.sid, run: *self.sid(), prover, block, rank: loaded.form().own() }
    }

    pub(crate) fn block(&self, key: &Key, b: usize) -> Block {
        let context = toss::context(self.sid(), self.party(), b as u32);
        Block { context, seed: self.listed.seeds[b], kappa: key.kappa() }
    }

    /// List: a node for each block, and the commitment to the secret of Toss.
    fn list(&mut self, key: &Key, loaded: &Loaded) -> Vec<u8> {
        let mut entry = Vec::with_capacity(self.request.entry());
        for b in 0..self.blocks() {
            entry.extend_from_slice(&self.node(key, loaded, b));
        }
        entry.extend_from_slice(&strings::toss_commit(self.sid(), self.party(), &self.listed.secret));
        entry
    }

    /// The digests of the leaves of block b.
    fn leaves(&self, loaded: &Loaded, block: &Block, b: usize) -> Vec<relation::Short> {
        let per = self.request.layout.per_block;
        let mut pre = Vec::with_capacity(per);
        for k in b * per..(b + 1) * per {
            let mut fixed = strings::fixed(&block.context, &block.seed, k);
            pre.push(strings::pre(&fixed, self.listed.e[k], &self.listed.mu[b]));
            fixed.direction.zeroize();
        }
        let places = self.places(loaded, self.party(), b);
        relation::leaves(&places, &loaded.store.own, block, (b * per) as u64, &pre)
    }

    /// The node of block b. The digests of its leaves stay.
    fn node(&mut self, key: &Key, loaded: &Loaded, b: usize) -> [u8; SHORT] {
        let block = self.block(key, b);
        let leaves = self.leaves(loaded, &block, b);
        #[cfg(not(lean))]
        let leaves = Zeroizing::new(leaves);
        let root = strings::root_and_path(&block.context, &leaves, 0).0;
        self.listed.leaves.push(strings::packed(&leaves));
        node(&block.context, &root)
    }

    /// The sums enter the digest. Quotients and handed messages do not. The own piece of the toss and the secret of
    /// Toss leave after all tests.
    fn uploaded(
        &mut self,
        loaded: &Loaded,
        before: &Digest,
        landed: &Landed,
        beside: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let (plan, size) = (&self.request.plan, self.request.set.len());
        let cut = session::summed(plan, size);
        let end = cut + session::quotients(plan, size, self.place);
        check(Abort::Form, end <= beside.len())?;
        self.channel.digest = fold(&self.channel.digest, &beside[..cut]);
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        session.uploaded(loaded, before, landed, 2, &beside[..cut], &beside[cut..end], &beside[end..])?;
        let mut data = self.hashed()?;
        (self.pieces, self.listed.list) = (landed.common(0).to_vec(), landed.common(1).to_vec());
        let mut entry = self.tosses.opening(1);
        entry.extend_from_slice(&self.listed.secret);
        self.listed.secret.zeroize();
        let mut all = vec![entry];
        all.append(&mut data);
        self.send(all, &[])
    }

    /// With hashed projections z, on the digest after the fold.
    fn hashed(&mut self) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        if self.request.plan.class.hashed() { session.project(&self.channel.digest) } else { Ok(Vec::new()) }
    }

    /// C5: the sum of the pieces, and the secrets. Each must open the commitment at the end of its member's entry.
    fn total(&self, landed: &Landed) -> Result<([u8; 64], Vec<u8>), Abort> {
        let (size, mut sum, mut secrets, mut opens) = (self.request.entry(), [0u8; 64], Vec::new(), true);
        for l in 0..self.request.set.len() {
            let (listed, entry) = (&self.pieces[PIECE * l..PIECE * (l + 1)], landed.entry(0, l));
            let (piece, holds) = commitment::open(&self.channel, l, Echo::Toss(1), listed, &entry[..64], 64);
            let mut carry = 0u32;
            for i in 0..64 {
                carry += sum[i] as u32 + piece[i] as u32;
                sum[i] = carry as u8;
                carry >>= 8;
            }
            let due = strings::toss_commit(&self.channel.sid, self.request.set[l], &entry[64..]);
            opens &= holds & same(&due, &self.listed.list[size * (l + 1) - 64..size * (l + 1)]);
            secrets.extend_from_slice(&entry[64..]);
        }
        check(Abort::Opening, opens)?;
        Ok((sum, secrets))
    }

    /// The toss, and the toss seed.
    fn toss(&mut self, loaded: &Loaded, before: &Digest, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (sum, secrets) = self.total(landed)?;
        self.tossed = Coin::on(self.channel.sid, 1, sum).stream(0, 0).bytes::<64>();
        self.toss = Some(strings::toss_seed(&self.request.key, &self.request.name, before, &secrets));
        if self.request.plan.class.hashed() {
            return self.early(loaded, landed, 1);
        }
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        let data = session.project(&self.tossed)?;
        self.send(data, &[])
    }

    /// K3 on the sum z in this field, and the early test on the digest that holds it.
    fn early(&mut self, loaded: &Loaded, landed: &Landed, at: usize) -> Result<Vec<u8>, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        session.projected(landed, at)?;
        let data = session.early(loaded, &self.tossed, &self.channel.digest)?;
        self.send(data, &[])
    }

    /// The values of the coming round of the chain: squares under a pad for each block, and then all openings under
    /// one pad.
    fn values(&self) -> Result<Vec<u8>, Abort> {
        let Some(session) = &self.session else { return Err(Abort::State) };
        let (layout, squared, running) = (&self.request.layout, self.chain.squared(), self.chain.running());
        let mut out = Secret::new(Vec::with_capacity(self.chain.values(layout)));
        all_squares(layout, session, self.channel.digest, &squared, &mut out);
        let first = out.len();
        check(Abort::State, all_openings(&self.programs, &running, &mut out))?;
        add_spare(layout, session, self.chain.spare(), &mut out);
        pad_openings(&self.channel, &mut out[first..]);
        Ok(write_values(&out))
    }

    /// A reply of the chain: the sums, the word while a block is unopened, and after Multiply the carries. Sums and
    /// word enter the digest.
    fn chained(&mut self, reply: &[u8]) -> Result<Next, Abort> {
        check(Abort::State, self.session.is_some())?;
        let r = &self.request;
        let (form, waits) = (Vector::values(self.chain.values(&r.layout)), self.chain.waits());
        let cut = len(&[form]);
        let end = cut + waits as usize;
        let more = if self.chain.first() { session::carries(&r.plan, r.set.len(), self.place) } else { 0 };
        check(Abort::Form, reply.len() == end + more && fits(&[form], &reply[..cut]))?;
        let word = waits && reply[cut] == 1;
        check(Abort::Form, !waits || word || (reply[cut] == 0 && !self.chain.empty()))?;
        self.channel.digest = fold(&self.channel.digest, &reply[..end]);
        self.carried(&reply[end..])?;
        let mut sums = Vec::<Slot>::new();
        read_into(&reply[..cut], &mut sums);
        self.advance(&sums, word)
    }

    /// The carries, in the round of Multiply.
    fn carried(&mut self, carries: &[u8]) -> Result<(), Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        if self.chain.first() { session.multiplied(carries) } else { Ok(()) }
    }

    /// The programs take their sums, and the next round leaves, unless all blocks are ready.
    fn advance(&mut self, sums: &[Slot], word: bool) -> Result<Next, Abort> {
        let at = self.begin_all(sums)?;
        let at = self.step_all(sums, at)?;
        if self.chain.spare() {
            self.spare = sums[at..].to_vec();
        }
        self.chain.advance(word);
        if self.chain.over() {
            return self.finish();
        }
        let values = self.values()?;
        Ok(Next::Send(self.send(Vec::new(), &values)?))
    }

    /// All blocks are ready, and no step reads the shares of products again.
    fn finish(&mut self) -> Result<Next, Abort> {
        let Some(session) = &mut self.session else { return Err(Abort::State) };
        session.erase_products();
        Ok(Next::Ready)
    }

    /// The program of block b, on the sums of its squares.
    fn begin(&mut self, b: usize, opened: Vec<Slot>) -> Result<(), Abort> {
        let Some(session) = &self.session else { return Err(Abort::State) };
        let (r, slots, products) = (&self.request, session.slots(), session.products());
        self.programs[b] =
            Some(Program::start(&r.layout, r.far, b, slots, products, self.place == 0, opened)?);
        Ok(())
    }

    /// The programs of all blocks whose squares opened, up to the first refusal. It gives the count of values read.
    fn begin_all(&mut self, sums: &[Slot]) -> Result<usize, Abort> {
        let (squared, mut passed) = (self.chain.squared(), Ok(()));
        let count = self.request.layout.per_block * self.request.layout.sources();
        for i in 0..squared.len() {
            if passed.is_ok() {
                passed = self.begin(squared[i], sums[count * i..count * (i + 1)].to_vec());
            }
        }
        passed?;
        Ok(count * squared.len())
    }

    /// A round of the program of block b. After the last one the block is ready.
    fn step(&mut self, b: usize, round: usize, sums: &[Slot]) -> bool {
        let Some(mut program) = self.programs[b].take() else { return false };
        program.take(sums);
        if round == self.request.layout.rounds() {
            self.ready[b] = Some((program.record(), self.channel.digest));
        } else {
            self.programs[b] = Some(program);
        }
        true
    }

    /// The rounds of all programs that run, on the values from first on. It gives the place after them.
    fn step_all(&mut self, sums: &[Slot], first: usize) -> Result<usize, Abort> {
        let (running, mut at, mut runs) = (self.chain.running(), first, true);
        for i in 0..running.len() {
            let count = self.request.layout.openings(running[i][1]);
            runs &= self.step(running[i][0], running[i][1], &sums[at..at + count]);
            at += count;
        }
        check(Abort::State, runs)?;
        Ok(at)
    }

    /// The kept node of member l for block b.
    pub(crate) fn kept(&self, l: usize, b: usize) -> &[u8] {
        let at = self.request.entry() * l + SHORT * b;
        &self.listed.list[at..at + SHORT]
    }
}

/// Changes for a cheating signer in tests.
#[cfg(feature = "lab")]
impl Run {
    pub(crate) fn early_secrets(&self) -> ([u8; SECRET], [[u8; 64]; 2]) {
        (self.listed.secret, *self.later)
    }

    pub(crate) fn bend_secret(&mut self) {
        self.listed.secret[0] ^= 1;
    }

    pub(crate) fn digest(&self) -> Digest {
        self.channel.digest
    }

    pub(crate) fn bend_pieces(&mut self) {
        let mut coins = Coins::new(&[1; 64], &[2; 64]);
        coins.derive(&self.channel.sid);
        self.tosses = Tosses::new(1, 1);
        self.tosses.draw(&self.channel, &coins).expect("pieces");
    }
}
