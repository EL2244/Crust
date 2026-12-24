//! Resharing at the old signers and the coordinator. T or more signers run the engine, deal masks to the new
//! committee, open the key under these masks, check its MACs and convert the shares of s1. Nothing is revoked.
pub mod join;
pub mod program;

use self::program::{Kept, ReshareProgram};
use crate::binding::{bind_vectors, bind_weights, may_follow, pad_loading, pad_reveal};
use crate::channel::{Channel, Landed, Round};
use crate::check::MacCheck;
use crate::coins::{Coins, Key};
use crate::committee::{Committee, Identity};
use crate::convert::{self, BASE, WIDE, Weights};
use crate::crs::Crs;
use crate::deal::{self, Encapsulated};
use crate::engine::{Engine, Long};
use crate::error::{Abort, check, due, held};
use crate::field::{F3, Fp};
use crate::hash::Digest;
use crate::keygen::program::dealing_weights;
use crate::labels::{Echo, NAME};
use crate::load;
use crate::mac::{Opening, Rows};
use crate::parties::Side;
use crate::placement::{KEY_WITH_MACS, Placement};
use crate::prep::{CHECK_ROUNDS, Prep};
use crate::prepare::expanded;
use crate::rounds::{self, reshare_opening};
use crate::secret::{Secret, erase};
use crate::session::{Coordinator, Next, Party, Session};
use crate::share::{Consent, GroupKey, Share, key_hash};
use crate::task::{Kind, Task};
use crate::toss::{Coin, Tosses};
use crate::wire::{Field, write_values};

/// The round whose reply the session awaits. New parties pass through the same rounds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Nonces,
    Upload,
    Key,
    Products,
    DealTest,
    Program,
    FinalCheck(usize),
    Load,
    Seed,
    SeedCommit,
    SeedOpen,
    Sums,
    SumsCommit,
    SumsOpen,
    Handed,
    Stored,
}

pub const SEED_CHECK: [Echo; 2] = [Echo::SeedCommit, Echo::SeedOpen];
pub const SUMS_CHECK: [Echo; 2] = [Echo::ConvertCommit, Echo::ConvertOpen];

/// One resharing, at an old signer or at the coordinator, whose secrets are empty.
pub struct Reshare<E> {
    channel: Channel,
    phase: Phase,
    task_hash: Digest,
    old: Committee,
    new: Committee,
    public: GroupKey,
    placement: Placement,
    coins: Coins,
    kem_seed: Secret<Vec<u8>>,
    encapsulated: Encapsulated,
    mod_p: Secret<Vec<Fp>>,
    wide: Long,
    prep: Prep<E>,
    /// Toss 4, whose pieces the new parties draw.
    tosses: Tosses,
    fourth: Option<Coin>,
    stages: Option<ReshareProgram>,
    kept: Option<Kept>,
    /// The sums of loading and conversion, the weights, and the revealed sums of the test mod q.
    sums: Vec<Fp>,
    weights: Weights,
    tested: Vec<Fp>,
    /// The rows that wait for the seed, those whose values are being revealed, and the check on them.
    loaded: Option<load::Kept>,
    conversion: Option<Rows>,
    claim: Option<Opening>,
    check: MacCheck,
}

/// The ciphertexts that came in the last two fields of round 1, by rising sender.
pub fn ciphertexts(landed: &Landed) -> Vec<u8> {
    let mut got = landed.private(landed.count() - 2).to_vec();
    got.extend_from_slice(landed.private(landed.count() - 1));
    got
}

/// C11, on the sums that the new parties list beside the last openings.
pub fn test_mod_q(
    sums: &[Fp],
    weights: &Weights,
    tested: &[Fp],
    landed: &Landed,
    threshold: usize,
) -> Result<(), Abort> {
    let dq = convert::dq(&sums[KEY_WITH_MACS..], &sums[..BASE]);
    convert::test(tested, weights, &dq, &landed.listed(1), threshold)
}

impl<E: Engine> Reshare<E> {
    fn new(channel: Channel, task_hash: Digest, old: &Committee, new: &Committee, key: &GroupKey) -> Self {
        let placement = Placement::reshare();
        Self {
            channel,
            phase: Phase::Nonces,
            task_hash,
            old: old.clone(),
            new: new.clone(),
            public: key.clone(),
            prep: moulin_mpc::named_prep!(placement.layout()),
            placement,
            coins: Coins::none(),
            kem_seed: Secret::new(Vec::new()),
            encapsulated: Encapsulated::none(),
            mod_p: Secret::new(Vec::new()),
            wide: Secret::new(Vec::new()),
            tosses: Tosses::new(4, 1),
            fourth: None,
            stages: None,
            kept: None,
            sums: Vec::new(),
            weights: Vec::new(),
            tested: Vec::new(),
            loaded: None,
            conversion: None,
            claim: None,
            check: MacCheck::idle(),
        }
    }

    fn opening(&self, round: usize, data: Vec<Vec<u8>>) -> Round {
        let fields = reshare_opening::<E>(round, self.prep.layout(), self.channel.parties.signers.len());
        Round::with_first(fields, data)
    }

    /// Round 1, whose first and last fields are the new parties'.
    fn upload(&mut self, crs: &Crs) -> Result<Round, Abort> {
        let mut data = vec![Vec::new()];
        if self.channel.is_party {
            self.coins.derive(&self.channel.sid);
            self.coins.erase(Key::Dither);
            self.encapsulated = Encapsulated::new(&self.channel, &self.old, &self.new, &self.coins)?;
            data.append(&mut self.prep.upload(crs, &self.channel, &self.coins)?);
            data.push(self.encapsulated.ciphertexts.to_vec());
        }
        self.phase = Phase::Upload;
        Ok(self.opening(1, data))
    }

    /// Makes pair keys with the new parties, and deals them shares of the loading's masks.
    fn dealt(&mut self, stages: &ReshareProgram, landed: &Landed) -> Result<Vec<u8>, Abort> {
        self.encapsulated.set_keys(
            &mut self.channel,
            &self.kem_seed,
            &self.task_hash,
            &ciphertexts(landed),
        )?;
        self.kem_seed = Secret::new(Vec::new());
        let dealt = stages.dealt(&mut self.prep.program);
        let sums = self.placement.sum_masks(&mut self.prep.program);
        let masks = self.prep.program.concat(&[dealt, sums]);
        let masks = self.prep.program.shares_of(masks);
        self.wide = deal::wide_integers(&self.coins)?;
        Ok(deal::deal(&self.channel, &self.coins, Side::New, &self.new, &masks, &self.wide)?.0)
    }

    fn deal(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (stages, mut data) = (ReshareProgram::new(&mut self.prep.program, &self.placement), Vec::new());
        self.tosses.keep(&landed, 0);
        self.prep.tosses.keep(&landed, 1);
        if self.channel.is_party {
            let sent = self.dealt(&stages, &landed)?;
            data = self.prep.key(&self.channel, &self.coins, &landed, 2)?;
            data.push(sent);
        }
        self.stages = Some(stages);
        self.phase = Phase::Key;
        Ok(self.opening(2, data))
    }

    fn multiply(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut data = vec![Vec::new()];
        if self.channel.is_party {
            data.append(&mut self.prep.multiply(crs, &self.channel, &self.coins, &landed)?);
        }
        self.phase = Phase::Products;
        Ok(self.opening(3, data))
    }

    /// Starts the program, whose first round also tests the dealt shares mod P.
    fn start_program(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (toss, mut stages) = (self.tosses.open(&self.channel, &landed, 4)?, due(self.stages.take())?);
        self.prep.take_products(&self.channel, &landed, 1)?;
        stages.stage(&mut self.prep.program, &toss)?;
        bind_vectors(&mut self.channel, &dealing_weights(&toss)?);
        self.stages = Some(stages);
        self.fourth = Some(toss);
        self.phase = Phase::DealTest;
        Ok(deal::test_round(&self.prep.pending(&self.channel), Side::New, Vec::new()))
    }

    fn test_dealt(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        deal::test_degree(&landed, self.new.threshold())?;
        deal::receive_test(&mut self.prep.program, &landed);
        self.run_program(crs, landed)
    }

    /// The program's next opening, or the start of the final check once no opening is left.
    fn run_program(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut stages = due(self.stages.take())?;
        if stages.stage(&mut self.prep.program, held!(&self.fourth))? {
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

    /// A signer's weighted share of the key less its masks, and the masks of s1 less the wide integers.
    fn loading(&mut self, kept: &Kept) -> Vec<u8> {
        let mut values = Secret::new(Vec::with_capacity(KEY_WITH_MACS + WIDE));
        let weight = self.channel.parties.lagrange(self.channel.place);
        values.extend_from_slice(&load::opened_share(weight, &self.mod_p, &kept.loaded));
        values.extend_from_slice(&convert::masked(&kept.conversion, &self.wide));
        self.mod_p = Secret::new(Vec::new());
        self.wide = Secret::new(Vec::new());
        pad_loading(&self.channel, &mut values);
        write_values(&values)
    }

    fn load(&mut self) -> Result<Round, Abort> {
        let (kept, mut data) = (due(self.kept.take())?, Vec::new());
        if self.channel.is_party {
            data.push(self.loading(&kept));
        }
        self.claim = Some(kept.seed.elements(&[F3::ZERO; 4]));
        self.loaded = Some(kept.loaded);
        self.conversion = Some(kept.conversion);
        self.phase = Phase::Load;
        Ok(Round::with_first(vec![rounds::loading()], data))
    }

    /// The first round of Reveal on the rows that wait.
    fn reveal(&mut self, phase: Phase, fields: Vec<Field>) -> Result<Round, Abort> {
        let mut shares = held!(&self.claim).shares();
        pad_reveal(&self.channel, &mut shares);
        self.phase = phase;
        Ok(Round::with_first(fields, vec![write_values(&shares)]))
    }

    fn commit(
        &mut self,
        phase: Phase,
        echoes: [Echo; 2],
        sets: Vec<(Opening, Vec<Fp>)>,
    ) -> Result<Round, Abort> {
        let (mac_check, round) = MacCheck::commit(&self.channel, &self.coins, echoes, sets)?;
        self.check = mac_check;
        self.phase = phase;
        Ok(round)
    }

    /// One check covers the seed and the key's MACs, so the weights serve only on a key that has passed.
    fn check_seed(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (seed, key) = (landed.values::<Fp>(0), load::key_claims(due(self.loaded.take())?, &self.sums));
        self.weights = convert::weights(&self.channel.sid, &seed);
        bind_weights(&mut self.channel, &self.weights);
        let claim = due(self.claim.take())?;
        self.commit(Phase::SeedCommit, SEED_CHECK, vec![(claim, seed), (key, Vec::new())])
    }

    fn reveal_sums(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.check.settle(&self.channel, &landed)?;
        let rows = due(self.conversion.take())?;
        self.claim =
            Some(convert::claims(rows, &self.weights, &self.sums[KEY_WITH_MACS..], &self.sums[..BASE]));
        self.reveal(Phase::Sums, rounds::conversion_sums())
    }

    fn check_sums(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.tested = landed.values(0);
        let claim = due(self.claim.take())?;
        let sets = vec![(claim, self.tested.to_vec())];
        let round = self.commit(Phase::SumsCommit, SUMS_CHECK, sets);
        self.coins.erase(Key::Check);
        round
    }

    /// After C11, the echo of the next CRS seed, which is a signer's last message.
    fn hand_over(&mut self, landed: Landed) -> Result<Next, Abort> {
        self.check.settle(&self.channel, &landed)?;
        test_mod_q(&self.sums, &self.weights, &self.tested, &landed, self.new.threshold())?;
        let round = Round::new(vec![rounds::handed()], vec![self.prep.next_seed.to_vec()]);
        self.phase = Phase::Handed;
        if self.channel.is_party { Ok(Next::Last(round)) } else { Ok(Next::Round(round)) }
    }

    /// The coordinator names the new sharing, and carries the new parties' last echo.
    fn name(&mut self) -> Round {
        self.public.committee = self.new.hash();
        self.public.name = self.channel.digest;
        self.public.crs_seed = self.prep.next_seed;
        self.phase = Phase::Stored;
        Round::silent(rounds::stored(Side::New))
    }
}

impl<E: Engine> Session for Reshare<E> {
    type Context = Crs;
    type AtParty = ();
    type AtCoordinator = GroupKey;

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn served(&self, crs: &Crs) -> bool {
        expanded(crs, &self.channel, self.prep.layout())
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        let round = match self.phase {
            Phase::Nonces => self.upload(crs)?,
            Phase::Upload => self.deal(landed)?,
            Phase::Key => self.multiply(crs, landed)?,
            Phase::Products => self.start_program(landed)?,
            Phase::DealTest => self.test_dealt(crs, landed)?,
            Phase::Program => {
                self.prep.program.receive(&landed.values(0));
                self.run_program(crs, landed)?
            }
            Phase::FinalCheck(round) => self.final_check(round + 1, crs, landed)?,
            Phase::Load => {
                self.sums = landed.values(0);
                self.reveal(Phase::Seed, vec![rounds::seed()])?
            }
            Phase::Seed => self.check_seed(landed)?,
            Phase::SeedCommit => {
                self.phase = Phase::SeedOpen;
                self.check.open(landed, &[])
            }
            Phase::SeedOpen => self.reveal_sums(landed)?,
            Phase::Sums => self.check_sums(landed)?,
            Phase::SumsCommit => {
                self.phase = Phase::SumsOpen;
                self.check.open(landed, &[rounds::listed_mod_q(Side::New)])
            }
            Phase::SumsOpen => return self.hand_over(landed),
            Phase::Handed => self.name(),
            Phase::Stored => return Ok(Next::Done),
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.channel.parties.signers.len(), sums)
    }

    fn party_result(&mut self) -> Result<(), Abort> {
        Err(Abort::OutOfTurn)
    }

    fn coordinator_result(&mut self) -> Result<GroupKey, Abort> {
        Ok(self.public.clone())
    }
}

/// C1: the task that moves this key from these signers to a new committee, if they are a quorum that the key set
/// serves, both committees have one key set, and the new one may follow the old one.
pub fn task_of(old: &Committee, key: &GroupKey, signers: &[u8], new: &Committee) -> Result<Task, Abort> {
    check(Abort::Task, key.committee == old.hash() && old.is_quorum(signers))?;
    old.key_params(signers.len())?;
    check(Abort::Task, old.set() == new.set() && may_follow(old, new))?;
    let (signers, name, resharing) =
        (signers.to_vec(), Some(key.name), Some([new.hash(), key_hash(&key.key)]));
    Ok(Task {
        design: NAME,
        kind: Kind::Reshare,
        attempts: 0,
        committee: key.committee,
        signers,
        name,
        resharing,
    })
}

/// C1: the coordinator's task, if it is the one that the caller's key and committees give for its signers.
pub fn admit(old: &Committee, key: &GroupKey, new: &Committee, bytes: &[u8]) -> Result<Task, Abort> {
    let task = task_of(old, key, &Task::admit(NAME, bytes)?.signers, new)?;
    task.is(bytes)?;
    Ok(task)
}

impl<E: Engine> Reshare<E> {
    /// Opens a resharing from these rising indices, and gives the task to send to them and to all new parties.
    pub fn coordinator(
        old: &Committee,
        key: &GroupKey,
        signers: &[u8],
        new: &Committee,
    ) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        let task = named!(E, task_of(old, key, signers, new)?);
        let (bytes, hash) = (task.write(), task.hash());
        let reshare =
            Reshare::new(Channel::coordinator(task, new.size(), Some(key.crs_seed)), hash, old, new, key);
        let first = Round::silent(rounds::nonces(Side::All));
        Ok((Coordinator::begin(reshare, first), bytes))
    }
}

impl<E: Engine> Reshare<E> {
    /// Starts an old signer on the coordinator's task and 64 fresh secret bytes. The consent must name this share and
    /// the new committee. A start that passes spends it, so the caller drops its record.
    pub fn party(
        crs: &Crs,
        identity: &Identity,
        share: &Share,
        new: &Committee,
        consent: &Consent,
        task: &[u8],
        mut fresh: [u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        let started = match consent.names(&share.key_file(), share.index, &new.hash()) {
            Ok(()) => Self::start(crs, identity, share, new, task, &fresh),
            Err(abort) => Err(abort),
        };
        erase(&mut fresh);
        started
    }

    fn start(
        crs: &Crs,
        identity: &Identity,
        share: &Share,
        new: &Committee,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            let (old, coins) = (&share.committee, Coins::new(&identity.coins, fresh));
            let read = admitted!(E, old, &share.public, new, task);
            check(Abort::Task, old.place_of(identity)? + 1 == share.index as usize)?;
            let (place, hash, seed) = (read.place(share.index)?, read.hash(), Some(share.public.crs_seed));
            let keys = share.keys_for(&read.signers, read.signers.len() + new.size());
            let first = Round::new(rounds::nonces(Side::All), vec![coins.nonce(&read)]);
            let channel = Channel::party(read, new.size(), place, keys, seed);
            let mut reshare = Reshare::new(channel, hash, old, new, &share.public);
            check(Abort::Task, crs.holds(seed, &reshare.channel.parties.signers, reshare.prep.layout()))?;
            reshare.coins = coins;
            reshare.kem_seed = Secret::new(identity.kem.to_vec());
            reshare.mod_p = Secret::new(share.mod_p.to_vec());
            Party::begin(reshare, first)
        })
    }
}
