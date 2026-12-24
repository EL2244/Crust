//! The session of a block. Its rounds, checks and loading are those of moulin-unaided's batch. The task, the layout, the
//! program and the parameter set differ, and the session keeps toss 1 for the public signs.
use core::marker::PhantomData;

use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_K, LEN_L};
use moulin_core::gauss::sample;
use moulin_core::params::Params;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, Round};
use moulin_mpc::check::MacCheck;
use moulin_mpc::coins::{Coins, Key};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::long::Serves;
use moulin_mpc::error::{Abort, check, due, held};
use moulin_mpc::labels::Echo;
use moulin_mpc::parties::Side;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::rounds;
use moulin_mpc::session::{Coordinator, Next, Party, Session};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::toss::Coin;
use moulin_mpc::wire::{Field, write_values};
use moulin_unaided::batch::lifting::{attempt, hide_commitment, loaded};
use moulin_unaided::batch::program::Kept;
use moulin_unaided::binding::{pad_key_share, pad_loading, pad_nonces};
use moulin_unaided::load;
use moulin_unaided::online::{Attempt, AttemptRows, PACKED};
use moulin_unaided::placement::KEY_WITH_MACS;
use moulin_unaided::prepare::expanded;
use moulin_unaided::rounds::batch_opening;
use moulin_unaided::{Committee, GroupKey, Identity, NAME, Prepared, Share};
use zeroize::Zeroize;

use crate::program::BlockProgram;
use crate::suite::{Suite, serving};
use crate::tables::Tables;
use crate::task;

/// The round whose reply the session awaits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Nonces,
    Upload,
    Key,
    Products,
    Program,
    FinalCheck(usize),
    Load,
    Commit,
    Open,
}

/// One block under the suite S, at a signer or at the coordinator, whose secrets are empty.
pub struct Block<E, S> {
    suite: PhantomData<S>,
    channel: Channel,
    task: Task,
    phase: Phase,
    params: Params,
    public: GroupKey,
    key_file: Vec<u8>,
    coins: Coins,
    prep: Prep<E>,
    /// Toss 1, from its opening until the program reads the public signs.
    toss: Option<Coin>,
    stages: Option<BlockProgram>,
    kept: Option<Kept>,
    /// The stored shares until the loading, and then the additive share of s1.
    mod_p: Secret<Vec<Fp>>,
    mod_q: Secret<Vec<Fq>>,
    /// The share of y in each attempt that is not void.
    lifted: Vec<Secret<Vec<Fq>>>,
    check: MacCheck,
    prepared: Option<Prepared>,
}

impl<E: Serves, S: Suite> Block<E, S> {
    fn new(
        tables: &Tables<S>,
        channel: Channel,
        task: Task,
        params: Params,
        public: &GroupKey,
        order: u64,
    ) -> Self {
        Self {
            suite: PhantomData,
            channel,
            phase: Phase::Nonces,
            prep: moulin_mpc::long_prep!(tables.placement.layout()),
            params,
            task,
            public: public.clone(),
            key_file: public.key_file(order),
            coins: Coins::none(),
            toss: None,
            stages: None,
            kept: None,
            mod_p: Secret::new(Vec::new()),
            mod_q: Secret::new(Vec::new()),
            lifted: Vec::new(),
            check: MacCheck::idle(),
            prepared: None,
        }
    }

    fn opening(&self, round: usize, data: Vec<Vec<u8>>) -> Round {
        let fields = batch_opening::<E>(round, self.prep.layout(), self.channel.parties.signers.len());
        Round::with_first(fields, data)
    }

    fn upload(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        task::name(&mut self.channel, &self.task, &landed);
        let mut data = Vec::new();
        if self.channel.is_party {
            self.coins.derive(&self.channel.sid);
            data = self.prep.upload(crs, &self.channel, &self.coins)?;
        }
        self.phase = Phase::Upload;
        Ok(self.opening(1, data))
    }

    fn key(&mut self, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        self.prep.tosses.keep(&landed, 0);
        if self.channel.is_party {
            data = self.prep.key(&self.channel, &self.coins, &landed, 1)?;
        }
        self.phase = Phase::Key;
        Ok(self.opening(2, data))
    }

    /// Round 3. Toss 1 has opened, and the session keeps it for the public signs.
    fn multiply(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        self.toss = Some(self.prep.tosses.open(&self.channel, &landed, 1)?);
        if self.channel.is_party {
            data = self.prep.multiply(crs, &self.channel, &self.coins, &landed)?;
        }
        self.phase = Phase::Products;
        Ok(self.opening(3, data))
    }

    fn start_program(&mut self, tables: &Tables<S>, landed: Landed) -> Result<Round, Abort> {
        self.prep.take_products(&self.channel, &landed, 0)?;
        let (toss, program) = (due(self.toss.take())?, &mut self.prep.program);
        self.stages =
            Some(BlockProgram::new(program, &tables.placement, &tables.mixer, &toss, &self.params)?);
        self.run_program(&tables.crs, landed)
    }

    /// The program's next opening, or the start of the final check once no opening is left.
    fn run_program(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut stages = due(self.stages.take())?;
        if stages.stage(&mut self.prep.program)? {
            self.stages = Some(stages);
            self.phase = Phase::Program;
            return Ok(self.prep.opening(&self.channel));
        }
        self.kept = Some(stages.keep(&self.prep.program));
        self.final_check(0, crs, landed)
    }

    fn final_check(&mut self, round: usize, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        if round == CHECK_ROUNDS {
            return self.load();
        }
        self.phase = Phase::FinalCheck(round);
        self.prep.final_check(round, crs, &self.channel, &mut self.coins, landed)
    }

    /// Lifts one attempt's nonce on fresh dithers. It keeps the share of y and appends the masked share of w.
    fn lift_attempt(
        &mut self,
        a: usize,
        rows: &AttemptRows,
        zero: &[Fp],
        values: &mut Vec<Fp>,
    ) -> Result<(), Abort> {
        let (number, digest) = (2 * a as u16, &self.channel.digest);
        let first = sample(self.coins.dither(number, digest)?, self.params.dithers[0], LEN_L);
        let second = sample(self.coins.dither(number + 1, digest)?, self.params.dithers[1], LEN_K);
        let (y, sent) = hide_commitment(&self.params, self.public.key.matrix(), rows, zero, &first, &second);
        values.extend_from_slice(&sent);
        self.lifted.push(y);
        Ok(())
    }

    /// A signer's loading: the weighted share of the key less its masks, and each attempt's masked share of w.
    fn loading(&mut self, kept: &Kept) -> Result<Vec<u8>, Abort> {
        let (place, count) = (self.channel.place, kept.attempts.len());
        let mut values = Secret::new(Vec::with_capacity(KEY_WITH_MACS + PACKED * count));
        values.extend_from_slice(&load::opened_share(
            self.channel.parties.lagrange(place),
            &self.mod_p,
            &kept.loaded,
        ));
        self.mod_p = Secret::new(Vec::new());
        self.mod_q = load::signing_share(self.channel.parties.lagrange(place), &self.mod_q);
        pad_key_share(&self.channel, &mut self.mod_q);
        let (mut zeros, mut drawn) = (Secret::new(vec![Fp::ZERO; COORDINATES * count]), true);
        pad_nonces(&self.channel, &mut zeros);
        for k in 0..count {
            let zero = &zeros[COORDINATES * k..COORDINATES * (k + 1)];
            drawn &= self.lift_attempt(kept.attempts[k].0, &kept.attempts[k].1, zero, &mut values).is_ok();
        }
        self.coins.erase(Key::Dither);
        check(Abort::OutOfTurn, drawn)?;
        pad_loading(&self.channel, &mut values);
        Ok(write_values(&values))
    }

    fn load(&mut self) -> Result<Round, Abort> {
        let (kept, mut data) = (due(self.kept.take())?, Vec::new());
        if self.channel.is_party {
            data.push(self.loading(&kept)?);
        }
        let field = Field::values(KEY_WITH_MACS + PACKED * kept.attempts.len());
        self.kept = Some(kept);
        self.phase = Phase::Load;
        Ok(Round::with_first(vec![field], data))
    }

    /// The attempts by number, with None for a void one. They are taken from the end of the lists.
    fn attempts(&mut self, mut rows: Vec<(usize, AttemptRows)>, sums: &[Fp]) -> Vec<Option<Box<Attempt>>> {
        let mut attempts = Vec::new();
        for _ in 0..S::PROFILE.attempts {
            attempts.push(None);
        }
        while let Some((number, own)) = rows.pop() {
            let at = KEY_WITH_MACS + PACKED * rows.len();
            let y = match self.lifted.pop() {
                Some(y) => y,
                None => Secret::new(Vec::new()),
            };
            attempts[number] = Some(Box::new(attempt(&self.params, own, y, &sums[at..at + PACKED])));
        }
        attempts
    }

    /// Forms the attempts from the returned sums, and starts the check that the key meets its MACs.
    fn check_key(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (sums, kept) = (landed.values::<Fp>(0), due(self.kept.take())?);
        let claims = vec![(load::key_claims(kept.loaded, &sums), Vec::new())];
        let (echoes, attempts) = ([Echo::LoadCommit, Echo::LoadOpen], self.attempts(kept.attempts, &sums));
        let (mac_check, round) = MacCheck::commit(&self.channel, &self.coins, echoes, claims)?;
        self.coins.erase(Key::Check);
        let (loaded, key_share) =
            (loaded(&self.public.key, &self.params, &sums), Secret::new(self.mod_q.to_vec()));
        let (channel, key_file) = (self.channel.kept(), self.key_file.to_vec());
        self.prepared = Some(Prepared::from_parts(channel, loaded, key_share, key_file, attempts));
        self.check = mac_check;
        self.phase = Phase::Commit;
        Ok(round)
    }

    /// The block is ready, on the digest at this point.
    fn ready(&mut self, landed: Landed) -> Result<Next, Abort> {
        self.check.settle(&self.channel, &landed)?;
        *held!(&mut self.prepared).channel_mut() = self.channel.kept();
        Ok(Next::Done)
    }
}

impl<E: Serves, S: Suite> Session for Block<E, S> {
    type Context = Tables<S>;
    type AtParty = Prepared;
    type AtCoordinator = Prepared;

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn served(&self, tables: &Tables<S>) -> bool {
        expanded(&tables.crs, &self.channel, self.prep.layout())
    }

    fn step(&mut self, tables: &Tables<S>, landed: Landed) -> Result<Next, Abort> {
        let crs = &tables.crs;
        let round = match self.phase {
            Phase::Nonces => self.upload(crs, landed)?,
            Phase::Upload => self.key(landed)?,
            Phase::Key => self.multiply(crs, landed)?,
            Phase::Products => self.start_program(tables, landed)?,
            Phase::Program => {
                self.prep.program.receive(&landed.values(0));
                self.run_program(crs, landed)?
            }
            Phase::FinalCheck(round) => self.final_check(round + 1, crs, landed)?,
            Phase::Load => self.check_key(landed)?,
            Phase::Commit => {
                self.phase = Phase::Open;
                self.check.open(landed, &[])
            }
            Phase::Open => return self.ready(landed),
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.channel.parties.signers.len(), sums)
    }

    fn party_result(&mut self) -> Result<Prepared, Abort> {
        due(self.prepared.take())
    }

    fn coordinator_result(&mut self) -> Result<Prepared, Abort> {
        due(self.prepared.take())
    }
}

/// C1: the parameters, if the task names this sharing, the attempts of the suite and a quorum that a key set for blocks
/// serves.
fn admit<S: Suite>(committee: &Committee, key: &GroupKey, task: &Task) -> Result<Params, Abort> {
    let named = task.name == Some(key.name) && task.committee == key.committee;
    check(Abort::Task, named && task.attempts as usize == S::PROFILE.attempts)?;
    serving(committee, key, &task.signers)
}

impl<E: Serves, S: Suite> Block<E, S> {
    /// Opens a block on these rising indices, and gives the task to send to them.
    pub fn coordinator(
        tables: &Tables<S>,
        committee: &Committee,
        key: &GroupKey,
        signers: &[u8],
    ) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        let (kind, name, signers, attempts) =
            (Kind::Batch, Some(key.name), signers.to_vec(), S::PROFILE.attempts as u8);
        let task =
            Task { design: NAME, kind, attempts, committee: key.committee, signers, name, resharing: None };
        let params = admit::<S>(committee, key, &task)?;
        let (bytes, channel) =
            (task::write(&task), Channel::coordinator(task.clone(), 0, Some(key.crs_seed)));
        let block = Block::new(tables, channel, task, params, key, committee.order());
        Ok((Coordinator::begin(block, Round::silent(rounds::nonces(Side::Signers))), bytes))
    }

    /// Starts a signer on the coordinator's task and 64 fresh secret bytes, and gives its first message.
    pub fn party(
        tables: &Tables<S>,
        identity: &Identity,
        share: &Share,
        task: &[u8],
        mut fresh: [u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        let started = Self::start(tables, identity, share, task, &fresh);
        fresh.zeroize();
        started
    }

    fn start(
        tables: &Tables<S>,
        identity: &Identity,
        share: &Share,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            let (read, coins) = (task::admit(task)?, Coins::new(identity.coin_secret(), fresh));
            let params = admit::<S>(share.committee(), share.group_key(), &read)?;
            let place = read.place(share.index())?;
            check(Abort::Task, share.committee().place_of(identity)? + 1 == share.index() as usize)?;
            let first = Round::new(rounds::nonces(Side::Signers), vec![coins.nonce_of(&task::parts(&read))]);
            let (keys, seed) =
                (share.keys_for(&read.signers, read.signers.len()), Some(*share.group_key().crs_seed()));
            check(Abort::Task, tables.crs.holds(seed, &read.signers, tables.placement.layout()))?;
            let channel = Channel::party(read.clone(), 0, place, keys, seed);
            let mut block =
                Block::new(tables, channel, read, params, share.group_key(), share.committee().order());
            block.coins = coins;
            block.mod_p = Secret::new(share.mod_p().to_vec());
            block.mod_q = Secret::new(share.mod_q().to_vec());
            Party::begin(block, first)
        })
    }
}
