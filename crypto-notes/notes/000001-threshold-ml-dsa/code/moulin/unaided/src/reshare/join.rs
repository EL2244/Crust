//! Resharing at a new party. It holds no share in the engine. It reads the fields that are sent to it, tests the
//! shares that it was dealt, and stores them once all signers have vouched for its transcript.
use core::marker::PhantomData;

use super::{Phase, SEED_CHECK, SUMS_CHECK, admit, ciphertexts, test_mod_q};
use crate::binding::{bind_vectors, bind_weights};
use crate::channel::{Channel, Landed, PAIR_KEY, Round, same};
use crate::coins::{Coins, Key};
use crate::committee::{Committee, Identity};
use crate::convert::{self, BASE, Weights};
use crate::deal::{self, Encapsulated, Points};
use crate::engine::Engine;
use crate::error::{Abort, check, due};
use crate::field::Fp;
use crate::hash::{Digest, digest};
use crate::keygen::program::dealing_weights;
use crate::parties::Side;
use crate::placement::{KEY_WITH_MACS, Placement};
use crate::prep::CHECK_ROUNDS;
use crate::rounds::{self, reshare_opening};
use crate::secret::{Secret, erase};
use crate::session::{Next, Party, Session, Step};
use crate::share::{GroupKey, Mark, SHARE_P, SHARE_Q, Share, marked};
use crate::toss::Tosses;
use crate::wire::{Field, write_values};

/// One resharing at a party of the new committee.
pub struct Join<E> {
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
    fourth: Tosses,
    points: Points,
    /// The sums of loading and conversion, the weights, and the revealed sums of the test mod q.
    sums: Vec<Fp>,
    weights: Weights,
    tested: Vec<Fp>,
    share: Option<Share>,
    engine: PhantomData<E>,
}

/// C4: the next CRS seed, if all signers sent the same one.
pub fn handed_seed(landed: &Landed) -> Result<Digest, Abort> {
    let mut alike = true;
    for place in 0..landed.senders(0) {
        alike &= same(landed.entry(0, place), landed.entry(0, 0));
    }
    check(Abort::Echo, alike)?;
    due(digest(landed.entry(0, 0)))
}

impl<E: Engine> Join<E> {
    fn opening(&self, round: usize, data: Vec<Vec<u8>>) -> Round {
        let fields = reshare_opening::<E>(round, self.placement.layout(), self.channel.parties.signers.len());
        Round::with_first(fields, data)
    }

    /// A round in which this party has no entry.
    fn follow(&mut self, phase: Phase, fields: Vec<Field>) -> Round {
        self.phase = phase;
        Round::silent(fields)
    }

    /// Round 1: the commitment to a piece of toss 4, and ciphertexts to all other parties. No draw follows.
    fn upload(&mut self) -> Result<Round, Abort> {
        self.coins.derive(&self.channel.sid);
        self.encapsulated = Encapsulated::new(&self.channel, &self.old, &self.new, &self.coins)?;
        let commitment = self.fourth.draw(&self.channel, &self.coins)?;
        self.coins.erase(Key::Early);
        self.coins.erase(Key::Dither);
        self.coins.erase(Key::Check);
        let mut round = self.opening(1, vec![commitment]);
        let last = round.data.len() - 1;
        round.data[last] = self.encapsulated.ciphertexts.to_vec();
        self.phase = Phase::Upload;
        Ok(round)
    }

    fn set_keys(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.encapsulated.set_keys(
            &mut self.channel,
            &self.kem_seed,
            &self.task_hash,
            &ciphertexts(&landed),
        )?;
        self.kem_seed = Secret::new(Vec::new());
        self.fourth.keep(&landed, 0);
        self.phase = Phase::Key;
        Ok(self.opening(2, Vec::new()))
    }

    /// Takes the dealt shares, and only then opens this party's piece of toss 4.
    fn take_dealt(&mut self, landed: Landed) -> Result<Round, Abort> {
        self.points.add_dealt(&self.channel, &landed, landed.count() - 1)?;
        self.phase = Phase::Products;
        Ok(self.opening(3, vec![self.fourth.opening(4)]))
    }

    /// Lists the sums for C9. The size of the signers' other openings does not matter to a party that skips them.
    fn list_mod_p(&mut self, landed: Landed) -> Result<Round, Abort> {
        let toss = self.fourth.open(&self.channel, &landed, 4)?;
        bind_vectors(&mut self.channel, &dealing_weights(&toss)?);
        let listed = self.points.test_values(&toss)?;
        self.phase = Phase::DealTest;
        Ok(Round::with_first(rounds::deal_test(Side::New, 0), vec![Vec::new(), listed]))
    }

    fn final_check(&mut self, round: usize) -> Round {
        if round == CHECK_ROUNDS {
            return self.follow(Phase::Load, vec![rounds::loading()]);
        }
        let fields =
            rounds::final_check::<E>(round, self.placement.layout(), self.channel.parties.signers.len());
        self.follow(Phase::FinalCheck(round), fields)
    }

    fn take_seed(&mut self, landed: Landed) -> Round {
        self.weights = convert::weights(&self.channel.sid, &landed.values(0));
        bind_weights(&mut self.channel, &self.weights);
        self.follow(Phase::SeedCommit, vec![rounds::check_commit(SEED_CHECK[0])])
    }

    /// Lists the sums for C11. All signers have by now tagged a digest that holds the checked seed.
    fn list_mod_q(&mut self) -> Round {
        let listed = write_values(&convert::listed(&self.weights, &self.points.mod_q));
        self.phase = Phase::SumsOpen;
        Round::new(
            vec![rounds::check_open(SUMS_CHECK[1]), rounds::listed_mod_q(Side::New)],
            vec![Vec::new(), listed],
        )
    }

    /// Forms the share. The party stores it and then sends the last echo.
    fn store(&mut self, landed: Landed) -> Result<Next, Abort> {
        let (crs_seed, dq) =
            (handed_seed(&landed)?, convert::dq(&self.sums[KEY_WITH_MACS..], &self.sums[..BASE]));
        let (committee, name, key) = (self.new.hash(), self.channel.digest, self.public.key.clone());
        let share = Share {
            public: GroupKey { committee, name, key, crs_seed },
            committee: self.new.clone(),
            index: self.channel.index(),
            mod_p: convert::shifted(&self.points.mod_p[..SHARE_P], &self.sums[..SHARE_P]),
            mod_q: convert::shifted(&self.points.mod_q[..SHARE_Q], &dq),
            keys: deal::stored_keys(&self.channel, Side::New),
        };
        let bytes = share.write();
        self.share = Some(share);
        self.phase = Phase::Stored;
        Ok(Next::Store(bytes, Round::silent(rounds::stored(Side::New))))
    }
}

impl<E: Engine> Session for Join<E> {
    type Context = ();
    type AtParty = Share;
    type AtCoordinator = ();

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn step(&mut self, _: &(), landed: Landed) -> Result<Next, Abort> {
        let round = match self.phase {
            Phase::Nonces => self.upload()?,
            Phase::Upload => self.set_keys(landed)?,
            Phase::Key => self.take_dealt(landed)?,
            Phase::Products => self.list_mod_p(landed)?,
            Phase::DealTest => {
                // The program has one more round of openings, which new parties do not read.
                deal::test_degree(&landed, self.new.threshold())?;
                self.follow(Phase::Program, vec![Field::values(0)])
            }
            Phase::Program => self.final_check(0),
            Phase::FinalCheck(round) => self.final_check(round + 1),
            Phase::Load => {
                self.sums = landed.values(0);
                self.follow(Phase::Seed, vec![rounds::seed()])
            }
            Phase::Seed => self.take_seed(landed),
            Phase::SeedCommit => self.follow(Phase::SeedOpen, vec![rounds::check_open(SEED_CHECK[1])]),
            Phase::SeedOpen => self.follow(Phase::Sums, rounds::conversion_sums()),
            Phase::Sums => {
                self.tested = landed.values(0);
                self.follow(Phase::SumsCommit, vec![rounds::check_commit(SUMS_CHECK[0])])
            }
            Phase::SumsCommit => self.list_mod_q(),
            Phase::SumsOpen => {
                test_mod_q(&self.sums, &self.weights, &self.tested, &landed, self.new.threshold())?;
                self.follow(Phase::Handed, vec![rounds::handed()])
            }
            Phase::Handed => return self.store(landed),
            Phase::Stored => return Ok(Next::Done),
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, _: &[u64]) -> Vec<Vec<Fp>> {
        Vec::new()
    }

    fn party_result(&mut self) -> Result<Share, Abort> {
        due(self.share.take())
    }

    fn coordinator_result(&mut self) -> Result<(), Abort> {
        Err(Abort::OutOfTurn)
    }
}

impl<E: Engine> Join<E> {
    /// Starts a new party on the coordinator's task and 64 fresh secret bytes. The caller vouches for both committees
    /// and for the key, and the call is its consent to take a share. It refuses first, and again at Step::Store, if it
    /// stores a share of another key for the new committee, which this call cannot see.
    pub fn party(
        identity: &Identity,
        old: &Committee,
        key: &GroupKey,
        new: &Committee,
        task: &[u8],
        mut fresh: [u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        let started = Self::start(identity, old, key, new, task, &fresh);
        erase(&mut fresh);
        started
    }

    /// Party::round, which also gives the share's mark once the last echo has passed.
    pub fn round(party: &mut Party<Self>, incoming: &[u8]) -> Result<Step<(Share, Mark)>, Abort> {
        match party.round(&(), incoming) {
            Ok(step) => Ok(marked(step)),
            Err(abort) => Err(abort),
        }
    }

    fn start(
        identity: &Identity,
        old: &Committee,
        key: &GroupKey,
        new: &Committee,
        task: &[u8],
        fresh: &[u8; 64],
    ) -> Result<(Party<Self>, Vec<u8>), Abort> {
        ct::wiped!(1 << 18, {
            let (read, coins) = (admitted!(E, old, key, new, task), Coins::new(&identity.coins, fresh));
            let (place, task_hash) = (read.signers.len() + new.place_of(identity)?, read.hash());
            let keys = Secret::new(vec![0; PAIR_KEY * (read.signers.len() + new.size())]);
            let first = Round::new(rounds::nonces(Side::All), vec![coins.nonce(&read)]);
            let join = Join {
                channel: Channel::party(read, new.size(), place, keys, Some(key.crs_seed)),
                phase: Phase::Nonces,
                task_hash,
                old: old.clone(),
                new: new.clone(),
                public: key.clone(),
                placement: Placement::reshare(),
                coins,
                kem_seed: Secret::new(identity.kem.to_vec()),
                encapsulated: Encapsulated::none(),
                fourth: Tosses::new(4, 1),
                points: Points::zero(),
                sums: Vec::new(),
                weights: Vec::new(),
                tested: Vec::new(),
                share: None,
                engine: PhantomData,
            };
            Party::begin(join, first)
        })
    }
}
