//! Preprocessing. Before any message is known, the signers prepare a batch of attempts, run the final check, load
//! the stored key under fresh masks and check its MACs.
pub mod lifting;
pub mod program;

use moulin_core::gauss::sample;

use self::lifting::{attempt, hide_commitment, loaded};
use self::program::{BatchProgram, Kept};
use crate::binding::{pad_key_share, pad_loading, pad_nonces};
use crate::channel::{Channel, Landed, Round};
use crate::check::MacCheck;
use crate::classes::Params;
use crate::coins::{Coins, Key};
use crate::committee::{Committee, Identity};
use crate::crs::Crs;
use crate::engine::Engine;
use crate::error::{Abort, check, due, held};
use crate::field::{Fp, Fq};
use crate::fips::{LEN_K, LEN_L};
use crate::labels::{Echo, NAME};
use crate::load;
use crate::online::{Attempt, AttemptRows, PACKED};
use crate::parties::Side;
use crate::placement::{KEY_WITH_MACS, Placement};
use crate::prep::{CHECK_ROUNDS, Prep};
use crate::prepare::expanded;
use crate::rounds::{self, batch_opening};
use crate::secret::{Secret, erase};
use crate::session::{Coordinator, Next, Party, Session};
use crate::share::{GroupKey, Share};
use crate::sign::Prepared;
use crate::task::{Kind, Task, batch_size};
use crate::wire::{Field, write_values};

/// The values of a nonce.
const NONCE: usize = LEN_L + LEN_K;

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

/// One batch, at a signer or at the coordinator, whose secrets are empty.
pub struct Batch<E> {
    channel: Channel,
    phase: Phase,
    placement: Placement,
    params: Params,
    public: GroupKey,
    key_file: Vec<u8>,
    coins: Coins,
    prep: Prep<E>,
    stages: Option<BatchProgram>,
    kept: Option<Kept>,
    /// The stored shares until the loading, and then the additive share of s1.
    mod_p: Secret<Vec<Fp>>,
    mod_q: Secret<Vec<Fq>>,
    /// The share of y in each attempt that is not void.
    lifted: Vec<Secret<Vec<Fq>>>,
    check: MacCheck,
    prepared: Option<Prepared>,
}

impl<E: Engine> Batch<E> {
    fn new(channel: Channel, attempts: u8, params: Params, public: &GroupKey, order: u64) -> Self {
        let placement = Placement::batch(attempts as usize);
        Self {
            channel,
            phase: Phase::Nonces,
            prep: moulin_mpc::named_prep!(placement.layout()),
            placement,
            params,
            public: public.clone(),
            key_file: public.key_file(order),
            coins: Coins::none(),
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

    fn upload(&mut self, crs: &Crs) -> Result<Round, Abort> {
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

    fn multiply(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            data = self.prep.multiply(crs, &self.channel, &self.coins, &landed)?;
        }
        self.phase = Phase::Products;
        Ok(self.opening(3, data))
    }

    fn start_program(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        self.prep.take_products(&self.channel, &landed, 0)?;
        self.stages = Some(BatchProgram::new(&mut self.prep.program, &self.placement, &self.params)?);
        self.run_program(crs, landed)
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
        let (mut zeros, mut drawn) = (Secret::new(vec![Fp::ZERO; NONCE * count]), true);
        pad_nonces(&self.channel, &mut zeros);
        for k in 0..count {
            let zero = &zeros[NONCE * k..NONCE * (k + 1)];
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
        for _ in 0..self.placement.attempts() {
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
        self.prepared = Some(Prepared { channel, loaded, key_share, key_file, attempts });
        self.check = mac_check;
        self.phase = Phase::Commit;
        Ok(round)
    }

    /// The batch is ready, on the digest at this point.
    fn ready(&mut self, landed: Landed) -> Result<Next, Abort> {
        self.check.settle(&self.channel, &landed)?;
        held!(&mut self.prepared).channel = self.channel.kept();
        Ok(Next::Done)
    }
}

impl<E: Engine> Session for Batch<E> {
    type Context = Crs;
    type AtParty = Prepared;
    type AtCoordinator = Prepared;

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn served(&self, crs: &Crs) -> bool {
        expanded(crs, &self.channel, self.prep.layout())
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        let round = match self.phase {
            Phase::Nonces => self.upload(crs)?,
            Phase::Upload => self.key(landed)?,
            Phase::Key => self.multiply(crs, landed)?,
            Phase::Products => self.start_program(crs, landed)?,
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

/// C1: the parameters, if the task names this sharing, a quorum that the key set serves, and a size of batch.
fn admit(committee: &Committee, key: &GroupKey, task: &Task) -> Result<Params, Abort> {
    let named = task.kind == Kind::Batch && task.name == Some(key.name) && task.committee == key.committee;
    let sized = committee.is_quorum(&task.signers) && batch_size(task.attempts as usize);
    check(Abort::Task, named && sized && key.committee == committee.hash())?;
    committee.params(task.signers.len())
}

impl<E: Engine> Batch<E> {
    /// Opens a batch of 4, 8, ..., 32 attempts on these rising indices, and gives the task to send to them.
    pub fn coordinator(
        committee: &Committee,
        key: &GroupKey,
        signers: &[u8],
        attempts: u8,
    ) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        let (kind, name, signers) = (Kind::Batch, Some(key.name), signers.to_vec());
        let task = Task {
            design: design!(E),
            kind,
            attempts,
            committee: key.committee,
            signers,
            name,
            resharing: None,
        };
        let (params, bytes) = (admit(committee, key, &task)?, task.write());
        let channel = Channel::coordinator(task, 0, Some(key.crs_seed));
        let batch = Batch::new(channel, attempts, params, key, committee.order());
        let first = Round::silent(rounds::nonces(Side::Signers));
        Ok((Coordinator::begin(batch, first), bytes))
    }
}

impl<E: Engine> Batch<E> {
    /// Starts a signer on the coordinator's task and 64 fresh secret bytes, and gives its first message.
    pub fn party(
        crs: &Crs,
        identity: &Identity,
        share: &Share,
        task: &[u8],
        mut fresh: [u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        let started = Self::start(crs, identity, share, task, &fresh);
        erase(&mut fresh);
        started
    }

    fn start(
        crs: &Crs,
        identity: &Identity,
        share: &Share,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            let (read, coins) = (Task::admit(design!(E), task)?, Coins::new(&identity.coins, fresh));
            let (params, place) = (admit(&share.committee, &share.public, &read)?, read.place(share.index)?);
            check(Abort::Task, share.committee.place_of(identity)? + 1 == share.index as usize)?;
            let (first, attempts) =
                (Round::new(rounds::nonces(Side::Signers), vec![coins.nonce(&read)]), read.attempts);
            let (keys, seed) =
                (share.keys_for(&read.signers, read.signers.len()), Some(share.public.crs_seed));
            let mut batch = Batch::new(
                Channel::party(read, 0, place, keys, seed),
                attempts,
                params,
                &share.public,
                share.committee.order(),
            );
            batch.coins = coins;
            check(Abort::Task, crs.holds(seed, &batch.channel.parties.signers, batch.prep.layout()))?;
            batch.mod_p = Secret::new(share.mod_p.to_vec());
            batch.mod_q = Secret::new(share.mod_q.to_vec());
            Party::begin(batch, first)
        })
    }
}
