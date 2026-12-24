//! Preprocessing at one party: the rounds before the message is known.
//!
//! No message before the commit point reads a share of the key, so a batch that fails early may disclose all that it
//! holds, and the coordinator can replay it. A party never both commits and discloses. It reads its key share only after
//! all honest parties of the batch have committed on the same transcript.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_L, PublicKey};
use moulin_core::hash::prf;
use moulin_core::ntt::forward_each;
use moulin_core::pack::Vector;
use moulin_core::params::Params;
use moulin_core::pick::OffsetTable;
use moulin_core::secret::Secret;

use crate::channel::{COMMITMENT, Channel, Entry, Message, empty, entry, key_commitments, single, source};
use crate::committee::{KEY, SHARE, Share, Task};
use crate::deal::Both;
use crate::group::{Group, has, position};
use crate::open::{gathered, own_symbols, spread, symbol_form};
use crate::packed::Packed;
use crate::plain::Plain;
use crate::rounding::{Audit, Dithers, candidates, rounded, seed_commitment};
use crate::sign::{Attempt, Batch, image};
use crate::suite::{FOR_BATCH, SEALED_SEED};
use crate::wire::{Field, Landed, Route};
use crate::{Abort, Step};

/// What both engines read before the commit point.
pub struct Early {
    /// The channel.
    pub ch: Channel,
    /// The task.
    pub task: Task,
    /// The parameters of the signing step.
    pub params: Params,
    /// A rounding party's dither seeds, one for each candidate.
    pub seeds: Secret<Vec<u8>>,
    /// What the dithers read beside the seeds.
    pub dithers: Dithers,
    /// The draw of the audit.
    pub audit: Audit,
}

/// An attempt as the engine leaves it.
pub struct Made {
    /// The coordinator's part of the public image under A.
    pub image: Vec<Fq>,
    /// The opened difference between the nonce and its candidate, which a packed batch leaves to the coordinator.
    pub told: Vec<Fp>,
    /// The points of the nonce mod P, of its correlation with the key's mask, of the coin, and of the mask mod q.
    pub nonce: Secret<Vec<Fp>>,
    /// See nonce.
    pub correlation: Secret<Vec<Fp>>,
    /// See nonce.
    pub coin: Secret<Vec<Fp>>,
    /// See nonce.
    pub mask_q: Secret<Vec<Fq>>,
}

/// What a holder keeps past the commit point.
#[derive(Default)]
pub struct Outputs {
    /// The points of the mask of the key.
    pub mask: Secret<Vec<Fp>>,
    /// The attempts, where a void one is None. They lie in boxes, so that an empty place holds no old bytes of the stack.
    pub attempts: Vec<Option<Box<Made>>>,
    /// The points of the further kept values.
    pub extra: Both,
}

/// The rounds from the deal to the check, as a program on the channel.
pub trait Program {
    /// The state before round 2.
    fn new(task: &Task) -> Self;
    /// The message of the next round, and none once the check has passed.
    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort>;
    /// The outputs. All other points go.
    fn outputs(self) -> Outputs;
}

/// The two programs of this crate. The task tells which one runs. Boxes give both one size.
pub enum Either {
    /// One value in each polynomial.
    Plain(Box<Plain>),
    /// Several values in each polynomial.
    Packed(Box<Packed>),
}

impl Program for Either {
    fn new(task: &Task) -> Self {
        if task.group.k == 0 {
            Self::Plain(Box::new(Plain::new(task)))
        } else {
            Self::Packed(Box::new(Packed::new(task)))
        }
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        match self {
            Self::Plain(plain) => plain.step(e, landed),
            Self::Packed(packed) => packed.step(e, landed),
        }
    }

    fn outputs(self) -> Outputs {
        match self {
            Self::Plain(plain) => plain.outputs(),
            Self::Packed(packed) => packed.outputs(),
        }
    }
}

/// Large parts lie in boxes, so that a stage leaves few bytes unused.
enum Stage<P> {
    Early(Box<P>),
    Committed(Box<Outputs>),
    Spread(Box<Outputs>, Box<Secret<Vec<Fp>>>),
    Listed(Box<Outputs>),
    Ended,
}

/// A party's side of a batch. The coordinator follows and replays on the same steps.
pub struct Prepare<P = Either> {
    early: Early,
    key: PublicKey,
    share: Secret<Vec<Fp>>,
    share_q: Secret<Vec<Fq>>,
    /// In a sealed session: the commitments to the seeds, which leave in round 2, and until then the nonce and the
    /// secret from which the seeds come.
    late: Entry,
    draw: Entry,
    stage: Stage<P>,
}

/// The pair keys of a share, by place in S.
pub fn placed(share: &Share, group: &Group) -> Secret<Vec<u8>> {
    let mut keys = Secret::new(vec![0; KEY * group.size()]);
    for i in 0..group.old.len() {
        let at = KEY * (group.old[i] as usize - 1);
        keys[KEY * i..KEY * (i + 1)].copy_from_slice(&share.pair_keys[at..at + KEY]);
    }
    keys
}

/// The place of an index in S, or the size of S.
pub fn place_of(group: &Group, index: u8) -> usize {
    let mut place = group.old.len();
    for i in 0..group.old.len() {
        if group.old[i] == index {
            place = i;
        }
    }
    place
}

/// The list of nonces, which opens each session.
pub fn nonces(group: &Group) -> Field {
    Field::plain(group, Route::List, &crate::group::span(0, group.size()), &[Vector::bytes(KEY)])
}

/// The field in which rounding parties commit to their seeds.
fn committed_seeds(task: &Task) -> Field {
    let form = [Vector::bytes(COMMITMENT * candidates(task))];
    Field::plain(&task.group, Route::Tell, &task.group.rounders(), &form)
}

/// The commitments to all seeds of a party.
fn seed_commitments(seeds: &[u8], nonce: &[u8], number: [u8; 2]) -> Entry {
    let mut commitments = empty();
    for c in 0..seeds.len() / KEY {
        commitments.extend_from_slice(&seed_commitment(&seeds[KEY * c..KEY * (c + 1)], nonce, number, c));
    }
    commitments
}

impl Prepare {
    /// Starts a batch on the coordinator's task. The seed must be uniform and must serve once.
    pub fn start(share: &Share, task: &[u8], seed: &[u8; 64]) -> Result<(Self, Vec<u8>), Abort> {
        crate::require(share.public.committee.is_own(), Abort::Task)?;
        match Task::read_batch(task, &share.public) {
            Some(task) => Self::start_on(share, task, seed),
            None => Err(Abort::Task),
        }
    }
}

impl<P: Program> Prepare<P> {
    fn new(task: Task, ch: Channel, key: PublicKey, nonce: &[u8], seeds: Secret<Vec<u8>>) -> (Self, Vec<u8>) {
        let (group, commitments) = (&task.group, seed_commitments(&seeds, nonce, task.group.number(ch.me)));
        let (mut fields, mut entries) = single(nonces(group), Secret::new(nonce.to_vec()));
        let (stage, share, share_q) =
            (Stage::Early(Box::new(P::new(&task))), Secret::new(Vec::new()), Secret::new(Vec::new()));
        let (dithers, params) = (Dithers::new(&task, ch.session), task.params);
        let mut early = Early { ch, task, params, seeds, dithers, audit: Audit::default() };
        let (mut late, draw) = (empty(), empty());
        if early.task.sealed {
            late = commitments;
        } else {
            fields.push(committed_seeds(&early.task));
            entries.push(commitments);
        }
        let message = early.ch.send((fields, entries));
        (Self { early, key, share, share_q, late, draw, stage }, message)
    }

    /// Starts a batch on a task that a crate above this one has read. The task must suit the share.
    pub fn start_on(share: &Share, task: Task, seed: &[u8; 64]) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let me = place_of(&task.group, share.index);
            crate::require(me < task.group.size() && task.suits(&share.public), Abort::Task)?;
            let count = if has(&task.group.rounders(), me) { candidates(&task) } else { 0 };
            let (mut stream, mut seeds) = (source(seed, FOR_BATCH), Secret::new(vec![0; KEY * count]));
            let nonce = stream.bytes::<KEY>();
            stream.fill(&mut seeds);
            let ch = Channel::new(task.group.clone(), me, placed(share, &task.group));
            let (mut party, message) = Self::new(task, ch, share.public.key.clone(), &nonce, seeds);
            (party.share, party.share_q) =
                (Secret::new(share.mod_p[..SHARE].to_vec()), Secret::new(share.mod_q[..LEN_L].to_vec()));
            Ok((party, message))
        })
    }

    /// Starts a sealed batch on a nonce and a secret of 64 bytes each, in a row.
    pub(crate) fn start_sealed(share: &Share, task: Task, draw: Entry) -> Result<(Self, Vec<u8>), Abort> {
        let me = place_of(&task.group, share.index);
        crate::require(me < task.group.size() && task.suits(&share.public), Abort::Task)?;
        let ch = Channel::new(task.group.clone(), me, placed(share, &task.group));
        let (mut party, message) = Self::new(task, ch, share.public.key.clone(), &draw[..KEY], empty());
        (party.share, party.share_q) =
            (Secret::new(share.mod_p[..SHARE].to_vec()), Secret::new(share.mod_q[..LEN_L].to_vec()));
        party.draw = draw;
        Ok((party, message))
    }

    /// In a sealed batch the seeds follow from the secret and the first transcript hash. The secret then goes.
    fn draw_seeds(&mut self) {
        let (e, draw) = (&mut self.early, core::mem::take(&mut self.draw));
        let (number, rounds) = (e.ch.group.number(e.ch.me), e.ch.among(&e.ch.group.rounders()));
        e.seeds = Secret::new(vec![0; if rounds { KEY * candidates(&e.task) } else { 0 }]);
        prf(&draw[KEY..], SEALED_SEED, &[&e.ch.view, &number]).fill(&mut e.seeds);
        self.late = seed_commitments(&e.seeds, &draw[..KEY], number);
    }

    /// The channel, for the sealed layer.
    pub(crate) fn channel(&mut self) -> &mut Channel {
        &mut self.early.ch
    }

    /// The coordinator's follower, which holds no points and makes each public test.
    pub fn follow(task: &Task, key: &PublicKey) -> Self {
        Self::new(
            task.clone(),
            Channel::follower(task.group.clone()),
            key.clone(),
            &[],
            Secret::new(Vec::new()),
        )
        .0
    }

    /// The coordinator's replay of the party at this place, on its nonce and what it disclosed.
    pub fn replay(
        task: &Task,
        key: &PublicKey,
        place: usize,
        nonce: &[u8],
        seeds: &[u8],
        keys: &[u8],
    ) -> Self {
        let ch = Channel::replay(task.group.clone(), place, keys);
        Self::new(task.clone(), ch, key.clone(), nonce, Secret::new(seeds.to_vec())).0
    }

    /// What both engines read, which the coordinator reads at its follower.
    pub fn early(&self) -> &Early {
        &self.early
    }

    /// Whether the batch has not reached the commit point.
    pub fn is_early(&self) -> bool {
        matches!(self.stage, Stage::Early(_))
    }

    /// Takes a reply before the commit point, with the session keys, the salt and the audit's draw.
    fn land(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        let e = &mut self.early;
        let landed = if e.ch.round == 1 { e.ch.open(&e.task, incoming)? } else { e.ch.take(incoming)? };
        let last = landed.common.at(landed.fields.len() - 1);
        if e.ch.round == 2 {
            e.ch.derive_session_keys();
            e.dithers.session = e.ch.session;
        } else if e.ch.round == 3 {
            e.dithers.salt = last.to_vec();
        } else if e.ch.round == 4 {
            e.audit = match Audit::draw(&e.task, &e.ch.session, last) {
                Some(audit) => audit,
                None => return Err(Abort::Spent),
            };
        }
        if !self.draw.is_empty() {
            self.draw_seeds();
        }
        Ok(landed)
    }

    /// Sends an early message. Round 2 commits to session keys, in a sealed batch also to seeds, and asks for the salt.
    fn send(&mut self, (mut fields, mut entries): Message) -> Vec<u8> {
        let ch = &mut self.early.ch;
        if ch.round == 2 {
            if self.early.task.sealed {
                fields.push(committed_seeds(&self.early.task));
                entries.push(core::mem::take(&mut self.late));
            }
            let mut field = Field::plain(&ch.group, Route::Tell, &ch.group.olds(), &[]);
            for i in 0..ch.group.size() {
                field.entry[i].push(Vector::bytes(COMMITMENT * ch.group.partners(i).len()));
            }
            let keys = ch.session_keys();
            fields.push(field);
            entries.push(if keys.is_empty() {
                empty()
            } else {
                Secret::new(key_commitments(&ch.group, &ch.session, ch.me, &keys))
            });
            fields.push(Field::plain(&ch.group, Route::Word, &[], &[Vector::bytes(64)]));
            entries.push(empty());
        }
        ch.send((fields, entries))
    }

    /// The commit point: all early secrets go, and the echo says so. A party that holds no output ends here.
    fn commit(&mut self, outputs: Outputs) -> Step<Option<Batch>> {
        let e = &mut self.early;
        e.ch.erase_session_keys();
        e.seeds = Secret::new(Vec::new());
        let message = e.ch.send(single(Field::echo(&e.ch.group, b"locked", &[]), empty()));
        if e.ch.is_party() && position(&e.ch.group.holders, e.ch.me) == e.ch.group.holders.len() {
            return Step::Done(None, message);
        }
        self.stage = Stage::Committed(Box::new(outputs));
        Step::Send(message)
    }

    /// After the pass of the commit point: the key less its mask opens.
    fn load(&mut self, mut outputs: Box<Outputs>) -> Vec<u8> {
        self.early.ch.narrow();
        let mut points = core::mem::take(&mut outputs.mask);
        for k in 0..points.len() {
            points[k] = self.share[k] - points[k];
        }
        let (message, own) = spread(&self.early.ch, b"load", &points, COORDINATES);
        self.stage = Stage::Spread(outputs, Box::new(own));
        self.early.ch.send(message)
    }

    /// The ready batch.
    fn ready(&mut self, mut outputs: Outputs, landed: &Landed) -> Result<Batch, Abort> {
        let (params, mut attempts) = (self.early.params, Vec::new());
        let mut difference = gathered::<Fp>(&self.early.ch, landed, COORDINATES)?;
        forward_each(&mut difference);
        for i in 0..outputs.attempts.len() {
            attempts.push(match outputs.attempts[i].take() {
                None => None,
                Some(made) => Some(Box::new(self.attempt(*made))),
            });
        }
        let (gram, s1) = (
            Secret::new(self.share[self.share.len().min(COORDINATES)..].to_vec()),
            core::mem::take(&mut self.share_q),
        );
        let (ch, table) = (self.early.ch.rest(), OffsetTable::new(self.key.matrix()));
        Ok(Batch {
            ch,
            key: self.key.clone(),
            table,
            params,
            difference,
            gram,
            s1,
            attempts,
            extra: outputs.extra,
        })
    }

    /// An attempt with the public part of its nonce mod q.
    fn attempt(&self, mut made: Made) -> Attempt {
        let mut public = vec![Fq::ZERO; LEN_L];
        if !made.told.is_empty() {
            let y = rounded(&self.early.params, &made.told, &[0; COORDINATES]);
            let more = image(&self.key, &y);
            for k in 0..more.len() {
                made.image[k] = made.image[k] + more[k];
            }
            public = y[..LEN_L].to_vec();
        }
        forward_each(&mut made.nonce);
        made.nonce.extend_from_slice(&made.correlation);
        Attempt { image: made.image, public, statistic: made.nonce, coin: made.coin, mask: made.mask_q }
    }

    /// Takes a reply and gives the next message. A holder ends with its batch, and another party with none. After an
    /// error the party sends nothing more, but for the byte of a complaint. Seeds, session keys and the copy of the share go
    /// when the batch ends or fails.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Batch>>, Abort> {
        ct::wiped!(131_072, {
            let step = self.step(incoming);
            if matches!(self.stage, Stage::Ended) {
                self.early.ch.erase_session_keys();
                self.early.seeds = empty();
                self.draw = empty();
                self.share = Secret::new(Vec::new());
                self.share_q = Secret::new(Vec::new());
            }
            step
        })
    }

    fn step(&mut self, incoming: &[u8]) -> Result<Step<Option<Batch>>, Abort> {
        match core::mem::replace(&mut self.stage, Stage::Ended) {
            Stage::Early(mut program) => {
                let landed = self.land(incoming)?;
                match program.step(&self.early, &landed)? {
                    None => Ok(self.commit(program.outputs())),
                    Some(message) => {
                        self.stage = Stage::Early(program);
                        Ok(Step::Send(self.send(message)))
                    }
                }
            }
            Stage::Committed(outputs) => {
                self.early.ch.take(incoming)?;
                Ok(Step::Send(self.load(outputs)))
            }
            Stage::Spread(outputs, own) => {
                let ch = &mut self.early.ch;
                let landed = ch.take(incoming)?;
                let symbols = own_symbols(ch, &landed, &own)?;
                let field = Field::echo(&ch.group, b"loaded", &[symbol_form::<Fp>(&ch.group, COORDINATES)]);
                self.stage = Stage::Listed(outputs);
                Ok(Step::Send(ch.send(single(field, entry(&symbols)))))
            }
            Stage::Listed(outputs) => {
                let landed = self.early.ch.take(incoming)?;
                Ok(Step::Done(Some(self.ready(*outputs, &landed)?), Vec::new()))
            }
            Stage::Ended => Err(Abort::OutOfTurn),
        }
    }

    /// Whether the reply to the echo that commits comes next.
    pub fn at_commit(&self) -> bool {
        matches!(self.stage, Stage::Committed(_))
    }

    /// Ends the batch on the coordinator's request. Between round 1 and the commit point the party discloses its seeds
    /// and session keys, and else nothing.
    pub fn disclose(self) -> Option<Vec<u8>> {
        ct::wiped!(131_072, {
            if !self.is_early() || self.early.ch.round < 2 {
                return None;
            }
            let mut shown = Secret::new(self.early.seeds.to_vec());
            shown.extend_from_slice(&self.early.ch.session_keys());
            Some(shown.to_vec())
        })
    }
}

#[cfg(test)]
pub(crate) mod tests;
