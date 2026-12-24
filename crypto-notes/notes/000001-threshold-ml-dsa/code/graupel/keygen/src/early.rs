//! Rounds 0 to 22: the engine, the pair keys, the program and the final check, as a session of moulin-mpc.
use graupel::hash::Digest;
use graupel::key::{Held, held};
use moulin_core::field::Fp;
use moulin_core::secret::Secret;
use moulin_mpc::channel::{Channel, Landed, PAIR_KEY, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Engine, Step};
use moulin_mpc::error::{Abort, check, due};
use moulin_mpc::mac::Rows;
use moulin_mpc::prep::{CHECK_ROUNDS, Prep};
use moulin_mpc::rounds::{around, commitments, toss};
use moulin_mpc::session::{Next, Session};
use moulin_mpc::task::{Kind, Task};
use moulin_mpc::wire::{Field, Route, Vector};

use crate::Committee;
use crate::claims::{digit_counts, numbers};
use crate::draws::{Masks, masks};
use crate::ext;
use crate::hash::pair_key_half;
use crate::layout::placement;
use crate::placement::Placement;
use crate::program::Secrets;

/// The name with which this design's tasks begin.
pub const DESIGN: [u8; 8] = *b"graupel1";
/// The bytes of an ML-KEM-1024 ciphertext.
const CAPSULE: usize = 1_568;

/// The one task of a key generation on a committee, in which all its parties compute.
pub fn task_of(committee: &Committee) -> Task {
    let (kind, signers) = (Kind::KeyGen, numbers(committee.keys.len()));
    Task {
        design: DESIGN,
        kind,
        attempts: 0,
        committee: committee.hash(),
        signers,
        name: None,
        resharing: None,
    }
}

/// Two capsules, the first one first if the test holds.
fn in_order<'a>(first: bool, a: &'a [u8], b: &'a [u8]) -> (&'a [u8], &'a [u8]) {
    if first { (a, b) } else { (b, a) }
}

/// The round whose reply the session awaits.
#[derive(Clone, Copy)]
enum Phase {
    Nonces,
    Upload,
    Key,
    Products,
    Program,
    FinalCheck(usize),
}

/// What a party takes into round 23.
pub struct Checked {
    /// The channel, with the pair keys and the digest.
    pub channel: Channel,
    /// The keys of its coins that are left.
    pub coins: Coins,
    /// The long row and the small rows.
    pub rows: (Rows, Rows),
    /// An uploader's masks.
    pub masks: Option<Masks>,
}

/// The session at a party, or at the coordinator, whose secrets are empty.
pub struct Early<E> {
    channel: Channel,
    phase: Phase,
    committee: Committee,
    placement: Placement,
    coins: Coins,
    kem_seed: Held<64>,
    /// The ciphertexts that this party sent, by rising place, and their secrets.
    capsules: Vec<u8>,
    secrets: Secret<Vec<u8>>,
    prep: Prep<E>,
    program: Option<Secrets>,
    rows: Option<(Rows, Rows)>,
    masks: Option<Masks>,
}

impl<E: Engine> Early<E> {
    /// The session before round 0.
    pub fn new(channel: Channel, committee: &Committee, coins: Coins, kem_seed: &[u8; 64]) -> Self {
        let placement = placement();
        Self {
            channel,
            phase: Phase::Nonces,
            committee: committee.clone(),
            prep: Prep::new(placement.layout()),
            placement,
            coins,
            kem_seed: held(kem_seed),
            capsules: Vec::new(),
            secrets: Secret::new(Vec::with_capacity(32 * committee.keys.len())),
            program: None,
            rows: None,
            masks: None,
        }
    }

    /// Whether the reference string serves this session.
    pub fn served_by(&self, crs: &Crs) -> bool {
        crs.holds(None, &self.channel.parties.signers, self.prep.layout())
    }

    fn engine_round(&self, before: Vec<Field>, step: Step, after: Vec<Field>, data: Vec<Vec<u8>>) -> Round {
        let fields = around::<E>(before, step, self.prep.layout(), self.committee.keys.len(), after);
        Round::with_first(fields, data)
    }

    /// C8 on another party's key, and one ciphertext to it, if no earlier one failed.
    fn encapsulate_to(&mut self, so_far: Result<(), Abort>, other: usize) -> Result<(), Abort> {
        so_far?;
        let random = Secret::new(self.coins.early(b"kem", other as u16 + 1)?.bytes::<32>());
        match ext::encapsulate(&self.committee.keys[other], &random) {
            Some((capsule, secret)) => {
                self.capsules.extend_from_slice(&capsule);
                self.secrets.extend_from_slice(&secret[..]);
                Ok(())
            }
            None => Err(Abort::KemKey),
        }
    }

    /// The same for each other party.
    fn encapsulate(&mut self) -> Result<(), Abort> {
        let (others, mut done) = (self.channel.parties.keyed(self.channel.place), Ok(()));
        for k in 0..others.len() {
            done = self.encapsulate_to(done, others[k]);
        }
        done
    }

    /// Sets the key with the k-th other party from the secrets of both directions, if no earlier one failed.
    fn set_key(
        &mut self,
        so_far: Result<(), Abort>,
        committee: &Digest,
        k: usize,
        other: usize,
        came: &[u8],
    ) -> Result<(), Abort> {
        so_far?;
        let (me, sent) = (self.channel.place, &self.capsules[CAPSULE * k..CAPSULE * (k + 1)]);
        let Some(theirs) = ext::decapsulate(&self.kem_seed, came) else { return Err(Abort::KemKey) };
        let (low, high) = in_order(me < other, sent, came);
        let ours = &self.secrets[32 * k..32 * (k + 1)];
        let mut key = pair_key_half(ours, me + 1, other + 1, committee, low, high);
        let part = pair_key_half(&theirs[..], other + 1, me + 1, committee, low, high);
        for i in 0..PAIR_KEY {
            key[i] ^= part[i];
        }
        self.channel.set_key(other, &key[..]);
        Ok(())
    }

    /// Sets each pair key, and erases what it came from.
    fn set_keys(&mut self, got: &[u8]) -> Result<(), Abort> {
        let (others, mut done) = (self.channel.parties.keyed(self.channel.place), Ok(()));
        let committee = self.committee.hash();
        for k in 0..others.len() {
            done = self.set_key(done, &committee, k, others[k], &got[CAPSULE * k..CAPSULE * (k + 1)]);
        }
        done?;
        self.secrets = Secret::new(Vec::new());
        self.kem_seed = held(&[0; 64]);
        Ok(())
    }

    fn upload(&mut self, crs: &Crs) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            self.coins.derive(&self.channel.sid);
            self.encapsulate()?;
            data = self.prep.upload(crs, &self.channel, &self.coins)?;
            data.push(self.capsules.clone());
        }
        self.phase = Phase::Upload;
        let capsules = Field::new(Route::Handed, &[Vector::bytes(CAPSULE)]);
        Ok(self.engine_round(vec![commitments(3)], Step::Upload, vec![capsules], data))
    }

    fn key(&mut self, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        self.prep.tosses.keep(&landed, 0);
        if self.channel.is_party {
            self.set_keys(landed.private(landed.count() - 1))?;
            data = self.prep.key(&self.channel, &self.coins, &landed, 1)?;
        }
        self.phase = Phase::Key;
        Ok(self.engine_round(vec![toss(1)], Step::JointKey, Vec::new(), data))
    }

    fn multiply(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut data = Vec::new();
        if self.channel.is_party {
            data = self.prep.multiply(crs, &self.channel, &self.coins, &landed)?;
        }
        self.phase = Phase::Products;
        Ok(self.engine_round(Vec::new(), Step::Multiply, Vec::new(), data))
    }

    /// The program's next opening, or the start of the final check once none is left. An uploader draws its masks
    /// here, since the final check erases the early key. They depend on that key alone.
    fn run_program(&mut self, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        let mut program = due(self.program.take())?;
        if program.stage(&mut self.prep.program)? {
            self.program = Some(program);
            self.phase = Phase::Program;
            return Ok(self.prep.opening(&self.channel));
        }
        if self.channel.is_party {
            self.rows = Some(program.keep(&self.prep.program));
            if self.channel.place < self.committee.threshold as usize {
                self.masks = Some(masks(&self.coins, &digit_counts())?);
            }
        }
        self.final_check(0, crs, landed)
    }

    fn final_check(&mut self, round: usize, crs: &Crs, landed: Landed) -> Result<Round, Abort> {
        self.phase = Phase::FinalCheck(round);
        self.prep.final_check(round, crs, &self.channel, &mut self.coins, landed)
    }
}

impl<E: Engine> Session for Early<E> {
    type Context = Crs;
    type AtParty = Checked;
    type AtCoordinator = ();

    fn channel(&mut self) -> &mut Channel {
        &mut self.channel
    }

    fn step(&mut self, crs: &Crs, landed: Landed) -> Result<Next, Abort> {
        check(Abort::Task, self.served_by(crs))?;
        let round = match self.phase {
            Phase::Nonces => self.upload(crs)?,
            Phase::Upload => self.key(landed)?,
            Phase::Key => self.multiply(crs, landed)?,
            Phase::Products => {
                self.prep.take_products(&self.channel, &landed, 0)?;
                self.program = Some(Secrets::new(&mut self.prep.program, &self.placement)?);
                self.run_program(crs, landed)?
            }
            Phase::Program => {
                self.prep.program.receive(&landed.values(0));
                self.run_program(crs, landed)?
            }
            Phase::FinalCheck(round) if round + 1 == CHECK_ROUNDS => return Ok(Next::Done),
            Phase::FinalCheck(round) => self.final_check(round + 1, crs, landed)?,
        };
        Ok(Next::Round(round))
    }

    fn hand_out(&self, sums: &[u64]) -> Vec<Vec<Fp>> {
        self.prep.hand_out(self.committee.keys.len(), sums)
    }

    fn party_result(&mut self) -> Result<Checked, Abort> {
        check(Abort::OutOfTurn, self.channel.is_party)?;
        let (rows, coins) = (due(self.rows.take())?, core::mem::replace(&mut self.coins, Coins::none()));
        Ok(Checked { channel: self.channel.kept(), coins, rows, masks: self.masks.take() })
    }

    fn coordinator_result(&mut self) -> Result<(), Abort> {
        Ok(())
    }
}
