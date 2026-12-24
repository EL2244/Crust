//! Resharing to a new committee under the same public key, in 7 rounds.
//!
//! The old parties deal masks to the new ones, and open the key less these masks in one padded sum. A coin then weighs
//! the old shares and the new masks, and the new parties test that both fit and differ by the opened sum.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_L;
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;

use crate::channel::{Channel, Entry, Message, empty, entry, single};
use crate::committee::{Committee, KEY, SHARE, Share, Shared, Task};
use crate::deal::{Both, Deal, none};
use crate::extension::Ext;
use crate::group::span;
use crate::open::{at_zero, fit_sum, listed};
use crate::pairs::Greeting;
use crate::prepare::placed;
use crate::suite::{RESHARE_D, RESHARE_DQ};
use crate::wire::{Field, Landed, Route};
use crate::{Abort, Step, require};

/// The values of the coin in each field. Its blind has the same size.
const COINS: [usize; 2] = [RESHARE_D, RESHARE_DQ];
/// Coins and blinds for the old parties, and masks with their blinds for the new ones.
const DEALS: [Deal; 2] = [
    Deal { kept: false, counts: [2 * COINS[0], 2 * COINS[1]] },
    Deal { kept: true, counts: [SHARE + COINS[0], LEN_L + COINS[1]] },
];
const ELEMENTS: [Vector; 2] = [Vector::values(COINS[0]), Vector::values_q(COINS[1])];

/// An old or a new party's side of resharing, or the coordinator's follower.
pub struct Reshare {
    pub(crate) ch: Channel,
    task: Task,
    next: Shared,
    greeting: Greeting,
    own: [Both; 2],
    /// An old party's shares with their blinds, or a new party's masks.
    pub(crate) held: Both,
    /// The points of the coins, and then their values.
    coins: Both,
    sums: (Vec<Fp>, Vec<Fq>),
}

/// An old party's term of the sum: its share times its weight, less its part of the masks, under a pad.
fn term<F: Scalar>(ch: &Channel, held: &[F], own: &[F]) -> Secret<Vec<F>> {
    let (olds, mut out) = (ch.group.olds(), DEALS[1].part(ch, own));
    let weight: F = ch.group.weight(&olds, ch.me);
    for i in 0..out.len() {
        out[i] = weight * held[i] - out[i];
    }
    ch.pad("", 0, &olds, &mut out);
    out
}

/// Whether the combinations of old shares and of new masks differ by the combinations of the sums, if they fit.
fn agree<F: Scalar, const N: usize>(
    ch: &Channel,
    landed: &Landed,
    v: usize,
    coin: &[F],
    sums: &[F],
) -> Result<bool, Abort> {
    let old = listed::<F>(ch, landed, v)?;
    let new = at_zero::<F>(&ch.group, landed, 0, v, &ch.group.news(), ch.group.new_f)?;
    let due = fit_sum(Ext::<F, N>::at(coin, 0), &[], sums);
    Ok(Ext::<F, N>::at(&old, 0) - Ext::at(&new, 0) == Ext::at(&due, 0))
}

/// The masks plus the sums, without the blinds.
fn plus<F: Scalar>(masks: &[F], sums: &[F], count: usize) -> Secret<Vec<F>> {
    let mut out = Secret::new(Vec::with_capacity(count));
    for i in 0..masks.len().min(count) {
        out.push(masks[i] + sums[i]);
    }
    out
}

/// Whether this is the last message of an old party.
fn leaves(step: &Result<Step<Option<Share>>, Abort>) -> bool {
    matches!(step, Ok(Step::Done(None, _)))
}

impl Reshare {
    pub(crate) fn new(
        task: Task,
        from: &Shared,
        to: &Committee,
        (mut ch, greeting, first): (Channel, Greeting, Message),
    ) -> (Self, Vec<u8>) {
        let (message, next) =
            (ch.send(first), Shared { name: [0; 64], committee: to.clone(), key: from.key.clone() });
        let (own, sums) = ([none(), none()], (Vec::new(), Vec::new()));
        (Self { ch, task, next, greeting, own, held: none(), coins: none(), sums }, message)
    }

    /// Starts at an old party, which agrees to hand its key to this committee. The seeds must be uniform and serve once.
    pub fn give(
        share: &Share,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        seeds: &[[u8; 64]; 2],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(share.public.committee.is_own() && to.is_own(), Abort::Task)?;
            let Some(task) = Task::read_reshare(task, &share.public, to) else { return Err(Abort::Task) };
            let keys = placed(share, &task.group);
            let start = Greeting::start(
                &task,
                &share.public.committee,
                to,
                false,
                kem_seed,
                keys,
                [&seeds[0], &seeds[1]],
            )?;
            require(task.group.point(start.0.me) == share.index, Abort::Task)?;
            let (mut party, message) = Self::new(task, &share.public, to, start);
            party.held = (Secret::new(share.mod_p.to_vec()), Secret::new(share.mod_q.to_vec()));
            Ok((party, message))
        })
    }

    /// Starts at a new party, which trusts the public part of the old sharing.
    pub fn take(
        from: &Shared,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        seeds: &[[u8; 64]; 2],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(from.committee.is_own() && to.is_own(), Abort::Task)?;
            let Some(task) = Task::read_reshare(task, from, to) else { return Err(Abort::Task) };
            let start =
                Greeting::start(&task, &from.committee, to, true, kem_seed, empty(), [&seeds[0], &seeds[1]])?;
            Ok(Self::new(task, from, to, start))
        })
    }

    /// The coordinator's follower.
    pub fn follow(task: &Task, from: &Shared, to: &Committee) -> Self {
        let start = (
            Channel::follower(task.group.clone()),
            Greeting::default(),
            Greeting::fields(&task.group, empty(), &[]),
        );
        Self::new(task.clone(), from, to, start).0
    }

    fn echo(&self, name: &[u8], from: &[usize], to: &[usize], form: &[Vector]) -> Field {
        Field::new(&self.ch.group, Route::Echo, name, from, to, form)
    }

    /// Round 3: the points of the deal, and the echo on it.
    fn dealt(&mut self, landed: &Landed) -> Message {
        let (ch, all) = (&self.ch, span(0, self.ch.group.size()));
        let (plain, kept) =
            (DEALS[0].take(ch, &self.own[0], landed, 0), DEALS[1].take(ch, &self.own[1], landed, 1));
        if plain.0.is_empty() {
            self.held = kept;
        } else {
            self.held.0.extend_from_slice(&plain.0[COINS[0]..]);
            self.held.1.extend_from_slice(&plain.1[COINS[1]..]);
            self.coins =
                (Secret::new(plain.0[..COINS[0]].to_vec()), Secret::new(plain.1[..COINS[1]].to_vec()));
        }
        self.ch.erase_session_keys();
        single(self.echo(b"dealt", &all, &all, &[]), empty())
    }

    /// Round 2: the pair keys, and both deals.
    fn deal(&mut self, landed: &Landed) -> Result<Message, Abort> {
        core::mem::take(&mut self.greeting).finish(&mut self.ch, &self.task, landed)?;
        let ((a, first), (b, second)) = (DEALS[0].send(&self.ch), DEALS[1].send(&self.ch));
        let (mut fields, mut entries) = single(DEALS[0].field(&self.ch.group), first);
        self.own = [a, b];
        fields.push(DEALS[1].field(&self.ch.group));
        entries.push(second);
        Ok((fields, entries))
    }

    /// An old party's terms in both fields.
    fn terms(&self) -> Entry {
        let mut points = entry(&term(&self.ch, &self.held.0, &self.own[1].0));
        points.extend_from_slice(&entry(&term(&self.ch, &self.held.1, &self.own[1].1)));
        points
    }

    /// Round 4: the key less the masks opens.
    fn sum(&mut self) -> Message {
        let olds = self.ch.group.olds();
        let points = if self.ch.among(&olds) { self.terms() } else { empty() };
        self.own = [none(), none()];
        let form = [Vector::values(SHARE + COINS[0]), Vector::values_q(LEN_L + COINS[1])];
        single(Field::plain(&self.ch.group, Route::Sum, &olds, &form), points)
    }

    /// Round 5: the coins open.
    fn coin(&mut self, landed: &Landed) -> Message {
        self.sums = (landed.values(0, 0), landed.values(0, 1));
        let mut points = entry(&self.coins.0);
        points.extend_from_slice(&entry(&self.coins.1));
        let (olds, all) = (self.ch.group.olds(), span(0, self.ch.group.size()));
        single(self.echo(b"coin", &olds, &all, &ELEMENTS), points)
    }

    /// A party's combinations of its shares or masks.
    fn combined(&self) -> Entry {
        let mut points = entry(&fit_sum(Ext::<Fp, RESHARE_D>::at(&self.coins.0, 0), &[], &self.held.0));
        let mod_q = fit_sum(Ext::<Fq, RESHARE_DQ>::at(&self.coins.1, 0), &[], &self.held.1);
        points.extend_from_slice(&entry(&mod_q));
        points
    }

    /// Round 6: all list their combinations, and old parties end.
    fn rows(&mut self, landed: &Landed) -> Result<Step<Option<Share>>, Abort> {
        self.coins = (Secret::new(listed(&self.ch, landed, 0)?), Secret::new(listed(&self.ch, landed, 1)?));
        let points = if self.ch.is_party() { self.combined() } else { empty() };
        let (all, news) = (span(0, self.ch.group.size()), self.ch.group.news());
        let message = self.ch.send(single(self.echo(b"rows", &all, &news, &ELEMENTS), points));
        if !self.ch.among(&self.ch.group.olds()) {
            return Ok(Step::Send(message));
        }
        self.ch.close();
        self.held = none();
        Ok(Step::Done(None, message))
    }

    /// Round 7: the tests, and a new party's share.
    fn store(&mut self, landed: &Landed) -> Result<Step<Option<Share>>, Abort> {
        let p = agree::<Fp, RESHARE_D>(&self.ch, landed, 0, &self.coins.0, &self.sums.0)?;
        let q = agree::<Fq, RESHARE_DQ>(&self.ch, landed, 1, &self.coins.1, &self.sums.1)?;
        require(p && q, Abort::FalseRelation)?;
        self.next.name = self.ch.view;
        let (mod_p, mod_q) =
            (plus(&self.held.0, &self.sums.0, SHARE), plus(&self.held.1, &self.sums.1, LEN_L));
        let first = self.ch.pair_keys.len().min(KEY * self.ch.group.old.len());
        let pair_keys = Secret::new(self.ch.pair_keys[first..].to_vec());
        let (index, news) = (self.ch.group.point(self.ch.me), self.ch.group.news());
        let share = Share { public: self.next.clone(), index, mod_p, mod_q, pair_keys };
        Ok(Step::Done(Some(share), self.ch.send(single(self.echo(b"stored", &news, &news, &[]), empty()))))
    }

    /// Tests a reply, and takes it into the transcript.
    fn land(&mut self, incoming: &[u8]) -> Result<Landed, Abort> {
        if self.ch.round == 1 { self.ch.open(&self.task, incoming) } else { self.ch.take(incoming) }
    }

    /// The work of round but for its erasure, since the sealed layer reads the pair keys for the last message.
    pub(crate) fn step(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        ct::wiped!(131_072, {
            let landed = self.land(incoming)?;
            let message = match self.ch.round {
                2 => self.deal(&landed)?,
                3 => self.dealt(&landed),
                4 => self.sum(),
                5 => self.coin(&landed),
                6 => return self.rows(&landed),
                7 => return self.store(&landed),
                _ => return Err(Abort::OutOfTurn),
            };
            Ok(Step::Send(self.ch.send(message)))
        })
    }

    /// Takes a reply and gives the next message. An old party ends with none, and erases the pair keys of the run. A new
    /// party ends with its share, which the caller stores before the last message leaves, and the reply to that message
    /// goes to confirm.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        ct::wiped!(131_072, {
            let step = self.step(incoming);
            if leaves(&step) {
                self.ch.pair_keys = empty();
            }
            step
        })
    }

    /// Passes if all new parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            require(self.ch.round == 7, Abort::OutOfTurn)?;
            self.ch.take(incoming)?;
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests;
