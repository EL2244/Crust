//! Key generation with no dealer. All parties make the key, its Gram values and its MACs in the engine, and deal
//! Shamir shares of masks that turn into shares of these. After the final check they convert the shares of s1 from
//! mod P to mod q, draw the seed of A, test the key and open t.
pub mod program;

use self::program::{AfterSeed, Kept, KeygenProgram, dealing_weights, t_values, test_key};
use crate::binding::{bind_vectors, bind_weights, pad_conversion, pad_reveal};
use crate::channel::{Channel, Landed, PAIR_KEY, Round};
use crate::check::MacCheck;
use crate::classes::Params;
use crate::coins::{Coins, Key};
use crate::committee::{Committee, Identity};
use crate::convert::{self, BASE, CHECKS, WIDE, Weights};
use crate::crs::Crs;
use crate::deal::{self, Encapsulated, Points};
use crate::engine::{Engine, Long};
use crate::error::{Abort, check, due, held};
use crate::field::{Fp, Fq};
use crate::fips::{Matrix, PublicKey};
use crate::labels::{Echo, NAME};
use crate::mac::{KEYS, Opening};
use crate::parties::Side;
use crate::placement::Placement;
use crate::prep::{CHECK_ROUNDS, Prep};
use crate::prepare::expanded;
use crate::rounds::{self, keygen_opening};
use crate::secret::{Secret, erase};
use crate::session::{Coordinator, Next, Party, Session, Step};
use crate::share::{GroupKey, Mark, SHARE_P, SHARE_Q, Share, marked};
use crate::task::{Kind, Task};
use crate::toss::Coin;
use crate::wire::write_values;

/// The round whose reply the session awaits.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Nonces,
    Upload,
    Key,
    Products,
    DealTest,
    Program,
    FinalCheck(usize),
    Convert,
    Seed,
    SeedCommit,
    SeedOpen,
    Claims,
    ClaimsCommit,
    ClaimsOpen,
    Stored,
}

/// One key generation, at a party or at the coordinator, whose secrets are empty.
pub struct Keygen<E> {
    channel: Channel,
    phase: Phase,
    committee: Committee,
    placement: Placement,
    params: Params,
    coins: Coins,
    kem_seed: Secret<Vec<u8>>,
    encapsulated: Encapsulated,
    points: Points,
    wide: Long,
    prep: Prep<E>,
    stages: Option<KeygenProgram>,
    fourth: Option<Coin>,
    kept: Option<Kept>,
    /// The opened K - R, the conversion's sums, and the weights and the matrix that the seed gives.
    delta: Vec<Fp>,
    sums: Vec<Fp>,
    weights: Weights,
    matrix: Option<Matrix>,
    after_seed: Option<AfterSeed>,
    /// The rows whose values are being revealed, the check on them, and the values and lists that came back.
    claims: Vec<Opening>,
    check: MacCheck,
    revealed: Vec<Fp>,
    listed: Vec<Fq>,
    public: Option<GroupKey>,
    share: Option<Share>,
}

impl<E: Engine> Keygen<E> {
    fn new(channel: Channel, committee: &Committee, coins: Coins) -> Result<Self, Abort> {
        let params = committee.key_params(committee.threshold())?;
        let placement = Placement::keygen(params.key);
        Ok(Self {
            channel,
            phase: Phase::Nonces,
            committee: committee.clone(),
            prep: moulin_mpc::named_prep!(placement.layout()),
            placement,
            params,
            coins,
            kem_seed: Secret::new(Vec::new()),
            encapsulated: Encapsulated::none(),
            points: Points::zero(),
            wide: Secret::new(Vec::new()),
            stages: None,
            fourth: None,
            kept: None,
            delta: Vec::new(),
            sums: Vec::new(),
            weights: Vec::new(),
            matrix: None,
            after_seed: None,
            claims: Vec::new(),
            check: MacCheck::idle(),
            revealed: Vec::new(),
            listed: Vec::new(),
            public: None,
            share: None,
        })
    }

    fn opening(&self, round: usize, data: Vec<Vec<u8>>) -> Round {
        Round::with_first(keygen_opening::<E>(round, self.prep.layout(), self.committee.size()), data)
    }

    fn upload(&mut self, crs: &Crs) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            self.coins.derive(&self.channel.sid);
            self.coins.erase(Key::Dither);
            self.encapsulated =
                Encapsulated::new(&self.channel, &self.committee, &self.committee, &self.coins)?;
            data = self.prep.upload(crs, &self.channel, &self.coins)?;
            data.push(self.encapsulated.ciphertexts.to_vec());
        }
        self.phase = Phase::Upload;
        Ok(self.opening(1, data))
    }

    /// Makes the pair keys, and deals shares of the masks under them.
    fn dealt(&mut self, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (context, got) = (self.committee.hash(), landed.private(landed.count() - 1));
        self.encapsulated.set_keys(&mut self.channel, &self.kem_seed, &context, got)?;
        self.kem_seed = Secret::new(Vec::new());
        let dealt = self.placement.dealt_masks(&mut self.prep.program);
        let sums = self.placement.sum_masks(&mut self.prep.program);
        let masks = self.prep.program.concat(&[dealt, sums]);
        let masks = self.prep.program.shares_of(masks);
        self.wide = deal::wide_integers(&self.coins)?;
        let (sent, own) =
            deal::deal(&self.channel, &self.coins, Side::Signers, &self.committee, &masks, &self.wide)?;
        self.points = own;
        Ok(sent)
    }

    fn deal(&mut self, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        self.prep.tosses.keep(&landed, 0);
        if self.channel.is_party {
            let sent = self.dealt(&landed)?;
            data = self.prep.key(&self.channel, &self.coins, &landed, 1)?;
            data.push(sent);
        }
        self.phase = Phase::Key;
        Ok(self.opening(2, data))
    }

    /// Takes the dealt shares, and only then opens this party's piece of toss 4, which tests them.
    fn multiply(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            let mut products = self.prep.multiply(crs, &self.channel, &self.coins, &landed)?;
            self.points.add_dealt(&self.channel, &landed, landed.count() - 1)?;
            data.push(self.prep.tosses.opening(4));
            data.append(&mut products);
        }
        self.phase = Phase::Products;
        Ok(self.opening(3, data))
    }

    /// Starts the program, whose first round also tests the dealt shares mod P.
    fn start_program(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (toss, mut listed) = (self.prep.tosses.open(&self.channel, &landed, 4)?, Vec::new());
        self.prep.take_products(&self.channel, &landed, 1)?;
        let mut stages = KeygenProgram::new(&mut self.prep.program, &self.placement, &self.params)?;
        stages.stage(&mut self.prep.program, &toss)?;
        bind_vectors(&mut self.channel, &dealing_weights(&toss)?);
        if self.channel.is_party {
            listed = self.points.test_values(&toss)?;
        }
        self.stages = Some(stages);
        self.fourth = Some(toss);
        self.phase = Phase::DealTest;
        Ok(deal::test_round(&self.prep.pending(&self.channel), Side::Signers, listed))
    }

    fn test_dealt(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        deal::test_degree(&landed, self.committee.threshold())?;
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
            return self.convert();
        }
        self.phase = Phase::FinalCheck(round);
        self.prep.final_check(round, crs, &self.channel, &mut self.coins, landed)
    }

    /// Opens s1 and the masks of the test mod q, less the wide integers.
    fn convert(&mut self) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            let mut values = held!(&self.kept).masked(&self.wide);
            self.wide = Secret::new(Vec::new());
            pad_conversion(&self.channel, &mut values);
            data.push(write_values(&values));
        }
        self.phase = Phase::Convert;
        Ok(Round::with_first(vec![rounds::opened_to_all(WIDE)], data))
    }

    /// The first round of Reveal on these rows.
    fn reveal(&mut self, claims: Vec<Opening>) -> Round {
        let mut shares = Secret::new(Vec::new());
        for i in 0..claims.len() {
            shares.extend_from_slice(&claims[i].shares());
        }
        pad_reveal(&self.channel, &mut shares);
        self.claims = claims;
        Round::new(vec![rounds::opened_to_all(shares.len())], vec![write_values(&shares)])
    }

    /// The second round of Reveal. The sets of rows are taken from the end, each with its returned values.
    fn commit(&mut self, echoes: [Echo; 2]) -> Result<Round, Abort> {
        let (mut sets, mut end) = (Vec::new(), self.revealed.len());
        while let Some(claim) = self.claims.pop() {
            let start = end - KEYS * claim.rows();
            sets.push((claim, self.revealed[start..end].to_vec()));
            end = start;
        }
        let (mac_check, round) = MacCheck::commit(&self.channel, &self.coins, echoes, sets)?;
        self.check = mac_check;
        Ok(round)
    }

    fn reveal_seed(&mut self, landed: Landed) -> Result<Round, Abort> {
        let (seed, after_seed, delta) = due(self.kept.take())?.seed();
        self.sums = landed.values(0);
        self.after_seed = Some(after_seed);
        self.delta = delta;
        self.phase = Phase::Seed;
        Ok(self.reveal(vec![seed]))
    }

    fn check_seed(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.revealed = landed.values(0);
        self.weights = convert::weights(&self.channel.sid, &self.revealed);
        bind_weights(&mut self.channel, &self.weights);
        self.phase = Phase::SeedCommit;
        self.commit([Echo::SeedCommit, Echo::SeedOpen])
    }

    /// With the seed checked, reveals the test bits, the conversion's sums and t, and lists the sums mod q.
    fn reveal_key(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.check.settle(&self.channel, &landed)?;
        let matrix = Matrix::expand(&convert::rho(&self.revealed));
        let claims = due(self.after_seed.take())?.claims(&matrix, &self.weights, &self.sums);
        let mut round = self.reveal(claims);
        round.fields.push(rounds::listed_mod_q(Side::Signers));
        round.data.push(write_values(&convert::listed(&self.weights, &self.points.mod_q)));
        self.matrix = Some(matrix);
        self.phase = Phase::Claims;
        Ok(round)
    }

    fn check_key(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.revealed = landed.values(0);
        self.listed = landed.listed(1);
        self.phase = Phase::ClaimsCommit;
        let round = self.commit([Echo::KeyCommit, Echo::KeyOpen]);
        self.coins.erase(Key::Check);
        round
    }

    /// C10 on the revealed values, and the public key.
    fn public_key(&mut self) -> Result<PublicKey, Abort> {
        let masked = t_values(&self.revealed[KEYS + CHECKS..]);
        test_key(&self.revealed[..KEYS], &masked)?;
        let mut t = Vec::with_capacity(masked.len());
        for i in 0..masked.len() {
            t.push(Fq::reduce(masked[i].value()));
        }
        Ok(PublicKey::new(due(self.matrix.take())?, t))
    }

    /// C10 and C11. The party then stores its share and sends the last echo.
    fn store(&mut self, landed: Landed) -> Result<Next, Abort> {
        self.check.settle(&self.channel, &landed)?;
        let (key, dq) = (self.public_key()?, convert::dq(&self.sums, &[Fp::ZERO; BASE]));
        let (tested, threshold) = (&self.revealed[KEYS..KEYS + CHECKS], self.committee.threshold());
        convert::test(tested, &self.weights, &dq, &self.listed, threshold)?;
        let (committee, name, crs_seed) = (self.committee.hash(), self.channel.digest, self.prep.next_seed);
        let (public, mut bytes) = (GroupKey { committee, name, key, crs_seed }, Secret::new(Vec::new()));
        if self.channel.is_party {
            let share = Share {
                public: public.clone(),
                committee: self.committee.clone(),
                index: self.channel.index(),
                mod_p: convert::shifted(&self.points.mod_p[..SHARE_P], &self.delta),
                mod_q: convert::shifted(&self.points.mod_q[..SHARE_Q], &dq),
                keys: deal::stored_keys(&self.channel, Side::Signers),
            };
            bytes = share.write();
            self.share = Some(share);
        }
        self.public = Some(public);
        self.phase = Phase::Stored;
        Ok(Next::Store(bytes, Round::silent(rounds::stored(Side::Signers))))
    }
}

impl<E: Engine> Session for Keygen<E> {
    type Context = Crs;
    type AtParty = Share;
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
            Phase::Convert => self.reveal_seed(landed)?,
            Phase::Seed => self.check_seed(landed)?,
            Phase::SeedCommit => {
                self.phase = Phase::SeedOpen;
                self.check.open(landed, &[])
            }
            Phase::SeedOpen => self.reveal_key(landed)?,
            Phase::Claims => self.check_key(landed)?,
            Phase::ClaimsCommit => {
                self.phase = Phase::ClaimsOpen;
                self.check.open(landed, &[])
            }
            Phase::ClaimsOpen => return self.store(landed),
            Phase::Stored => return Ok(Next::Done),
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.committee.size(), sums)
    }

    fn party_result(&mut self) -> Result<Share, Abort> {
        due(self.share.take())
    }

    fn coordinator_result(&mut self) -> Result<GroupKey, Abort> {
        due(self.public.take())
    }
}

/// The one task of a key generation on a committee, in which all its parties compute.
fn task_of(committee: &Committee) -> Task {
    let (committee, signers) = (committee.hash(), committee.indices());
    Task { design: NAME, kind: Kind::KeyGen, attempts: 0, committee, signers, name: None, resharing: None }
}

impl<E: Engine> Keygen<E> {
    /// Opens a key generation, and gives the task to send to all parties.
    pub fn coordinator(committee: &Committee) -> Result<(Coordinator<Self>, Vec<u8>), Abort> {
        check(Abort::Task, committee.order() == 0)?;
        let task = named!(E, task_of(committee));
        let bytes = task.write();
        let keygen = Keygen::new(Channel::coordinator(task, 0, None), committee, Coins::none())?;
        let first = Round::silent(rounds::nonces(Side::Signers));
        Ok((Coordinator::begin(keygen, first), bytes))
    }
}

impl<E: Engine> Keygen<E> {
    /// Starts a party on the coordinator's task and 64 fresh secret bytes, and gives its first message. The call is
    /// the party's consent to serve this committee.
    pub fn party(
        crs: &Crs,
        identity: &Identity,
        committee: &Committee,
        task: &[u8],
        mut fresh: [u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        let started = Self::start(crs, identity, committee, task, &fresh);
        erase(&mut fresh);
        started
    }

    /// Party::round, which also gives the share's mark once the last echo has passed.
    pub fn round(party: &mut Party<Self>, crs: &Crs, incoming: &[u8]) -> Result<Step<(Share, Mark)>, Abort> {
        match party.round(crs, incoming) {
            Ok(step) => Ok(marked(step)),
            Err(abort) => Err(abort),
        }
    }

    fn start(
        crs: &Crs,
        identity: &Identity,
        committee: &Committee,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            check(Abort::Task, committee.order() == 0)?;
            let (due_task, coins) = (named!(E, task_of(committee)), Coins::new(&identity.coins, fresh));
            due_task.is(task)?;
            let first = Round::new(rounds::nonces(Side::Signers), vec![coins.nonce(&due_task)]);
            let (place, keys) =
                (committee.place_of(identity)?, Secret::new(vec![0; PAIR_KEY * committee.size()]));
            let mut keygen = Keygen::new(Channel::party(due_task, 0, place, keys, None), committee, coins)?;
            check(Abort::Task, crs.holds(None, &keygen.channel.parties.signers, keygen.prep.layout()))?;
            keygen.kem_seed = Secret::new(identity.kem.to_vec());
            Party::begin(keygen, first)
        })
    }
}
