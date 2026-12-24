//! Resharing from T parties, in 9 rounds. The old parties deal masks to the new ones, open the tagged share less these
//! masks in one padded sum, and leave. The new parties make the tag test on the result.
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;
use moulin_majority::channel::{Channel, Entry, Message, empty, entry, single};
use moulin_majority::committee::{Committee, KEY, Share, Shared, Task};
use moulin_majority::deal::{Both, Deal, none};
use moulin_majority::group::span;
use moulin_majority::pairs::Greeting;
use moulin_majority::prepare::placed;
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, Step, require};

use crate::committee::{ours, whole};
use crate::deposit::weigh;
use crate::tags::{HELD, TagTest, stored, triples};

/// A mask for each value of the share, six elements for the test, a blind and the coin.
const DEAL: Deal = Deal { kept: true, counts: [HELD[0] + 8 * D, HELD[1] + 8 * DQ] };

/// An old or a new party's side of resharing, or the coordinator's follower.
pub struct Reshare {
    pub(crate) ch: Channel,
    task: Task,
    next: Shared,
    greeting: Greeting,
    pub(crate) own: Both,
    /// An old party's share, or a new party's points of the deal.
    pub(crate) held: Both,
    pub(crate) test: Option<Box<TagTest>>,
}

/// An old party's term: its share times its weight, less its part of the masks, under a pad over the old parties.
fn old_term<F: Scalar>(ch: &Channel, held: &[F], own: &[F]) -> Entry {
    let (olds, part, mut out) = (ch.group.olds(), DEAL.part(ch, own), Secret::new(Vec::new()));
    let weight: F = ch.group.weight(&olds, ch.me);
    for k in 0..held.len() {
        out.push(weight * held[k] - part[k]);
    }
    ch.pad("", 0, &olds, &mut out);
    entry(&out)
}

/// A new party's term of the triples, at its weight among the first 2f + 1, under a pad over the new parties.
fn new_term<F: Scalar, const N: usize>(ch: &Channel, test: &[F]) -> Entry {
    let (news, mut out) = (ch.group.news(), triples::<F, N>(test));
    weigh(&ch.group, &news[..2 * ch.group.new_f + 1], ch.me, &mut out);
    ch.pad("", 0, &news, &mut out);
    entry(&out)
}

/// The masks plus the sums, the test's elements, and all dealt values but the coin of d values.
fn parts<F: Scalar>(dealt: &[F], sums: &[F], d: usize) -> (Secret<Vec<F>>, Secret<Vec<F>>, Secret<Vec<F>>) {
    let mut held = Secret::new(Vec::with_capacity(sums.len()));
    for k in 0..sums.len() {
        held.push(dealt[k] + sums[k]);
    }
    (held, Secret::new(dealt[sums.len()..].to_vec()), Secret::new(dealt[..dealt.len() - d].to_vec()))
}

impl Reshare {
    pub(crate) fn new(
        task: Task,
        from: &Shared,
        to: &Committee,
        start: (Channel, Greeting, Message),
    ) -> (Self, Vec<u8>) {
        let (mut ch, greeting, first) = start;
        let (message, next) =
            (ch.send(first), Shared { name: [0; 64], committee: to.clone(), key: from.key.clone() });
        (Self { ch, task, next, greeting, own: none(), held: none(), test: None }, message)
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
            require(whole(share) && ours(to), Abort::Task)?;
            let Some(task) = Task::read_reshare(task, &share.public, to) else { return Err(Abort::Task) };
            let (keys, from) = (placed(share, &task.group), &share.public);
            let start =
                Greeting::start(&task, &from.committee, to, false, kem_seed, keys, [&seeds[0], &seeds[1]])?;
            require(task.group.point(start.0.me) == share.index, Abort::Task)?;
            let (mut party, message) = Self::new(task, from, to, start);
            party.held = (Secret::new(share.mod_p.to_vec()), Secret::new(share.mod_q.to_vec()));
            Ok((party, message))
        })
    }

    /// Starts at a new party, which has the public part of the old sharing from a source that it trusts.
    pub fn take(
        from: &Shared,
        to: &Committee,
        kem_seed: &[u8; 64],
        task: &[u8],
        seeds: &[[u8; 64]; 2],
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(ours(&from.committee) && ours(to), Abort::Task)?;
            let Some(task) = Task::read_reshare(task, from, to) else { return Err(Abort::Task) };
            let start =
                Greeting::start(&task, &from.committee, to, true, kem_seed, empty(), [&seeds[0], &seeds[1]])?;
            Ok(Self::new(task, from, to, start))
        })
    }

    /// The coordinator's follower.
    pub fn follow(task: &Task, from: &Shared, to: &Committee) -> Self {
        let first = Greeting::fields(&task.group, empty(), &[]);
        Self::new(task.clone(), from, to, (Channel::follower(task.group.clone()), Greeting::default(), first))
            .0
    }

    /// The channel.
    pub fn channel(&self) -> &Channel {
        &self.ch
    }

    /// Erases the pair keys that serve no further message: all at an old party, and those with old parties at a new one.
    pub(crate) fn forget(&mut self) {
        let old = self.ch.group.old.len();
        let places = if self.ch.me < old { self.ch.group.size() } else { old };
        for k in 0..if self.ch.is_party() { KEY * places } else { 0 } {
            self.ch.pair_keys[k] = 0;
        }
    }

    /// Round 4: the sum of the old parties, and that of the new ones.
    fn sums(&self) -> Message {
        let (ch, olds, news, mut old, mut new) =
            (&self.ch, self.ch.group.olds(), self.ch.group.news(), empty(), empty());
        if ch.among(&olds) {
            old = old_term(ch, &self.held.0, &self.own.0);
            old.extend_from_slice(&old_term(ch, &self.held.1, &self.own.1));
        } else if ch.is_party() {
            new = new_term::<Fp, D>(ch, &self.held.0[HELD[0]..]);
            new.extend_from_slice(&new_term::<Fq, DQ>(ch, &self.held.1[HELD[1]..]));
        }
        let form = [Vector::values(HELD[0]), Vector::values_q(HELD[1])];
        let (mut fields, mut entries) = single(Field::plain(&ch.group, Route::Sum, &olds, &form), old);
        fields.push(Field::plain(
            &ch.group,
            Route::Sum,
            &news,
            &[Vector::values(2 * D), Vector::values_q(2 * DQ)],
        ));
        entries.push(new);
        (fields, entries)
    }

    /// Round 5: the new share, and the first list of its test.
    fn start_test(&mut self, landed: &Landed) -> Message {
        let sums = (landed.values::<Fp>(1, 0), landed.values::<Fq>(1, 1));
        let party = self.ch.is_party();
        let mut test = if party {
            let (p, test, dealt) = parts(&self.held.0, &landed.values(0, 0), D);
            let (q, test_q, dealt_q) = parts(&self.held.1, &landed.values(0, 1), DQ);
            TagTest::new((p, q), (test, test_q), sums, (dealt, dealt_q))
        } else {
            TagTest::new(none(), none(), sums, none())
        };
        let first = test.start(&self.ch);
        self.held = none();
        self.test = Some(Box::new(test));
        first
    }

    /// Rounds 6 to 9: the test, and the share once it has passed.
    fn testing(&mut self, landed: &Landed) -> Result<Step<Option<Share>>, Abort> {
        let Some(mut test) = self.test.take() else { return Err(Abort::OutOfTurn) };
        if let Some(message) = test.step(&self.ch, landed)? {
            self.test = Some(test);
            return Ok(Step::Send(self.ch.send(message)));
        }
        let (old, (mod_p, mod_q), mut pair_keys, mut index) =
            (self.ch.group.old.len(), test.held(), empty(), 0);
        if self.ch.is_party() {
            pair_keys.extend_from_slice(&self.ch.pair_keys[KEY * old..]);
            index = self.ch.group.point(self.ch.me);
        }
        self.next.name = self.ch.view;
        let (share, last) =
            (Share { public: self.next.clone(), index, mod_p, mod_q, pair_keys }, stored(&self.ch));
        Ok(Step::Done(Some(share), self.ch.send(last)))
    }

    /// Takes a reply and gives the next message. An old party ends with none. A new party ends with its share, which
    /// the caller stores before the last message leaves, and the reply to that message goes to confirm.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Share>>, Abort> {
        ct::wiped!(131_072, {
            let landed = if self.ch.round == 1 {
                self.ch.open(&self.task, incoming)?
            } else {
                self.ch.take(incoming)?
            };
            let old = self.ch.among(&self.ch.group.olds());
            let message = match self.ch.round {
                2 => {
                    core::mem::take(&mut self.greeting).finish(&mut self.ch, &self.task, &landed)?;
                    let (own, sent) = DEAL.send(&self.ch);
                    self.own = own;
                    single(DEAL.field(&self.ch.group), sent)
                }
                3 => {
                    if !old {
                        self.held = DEAL.take(&self.ch, &self.own, &landed, 0);
                    }
                    self.ch.erase_session_keys();
                    let all = span(0, self.ch.group.size());
                    single(Field::new(&self.ch.group, Route::Echo, b"dealt", &all, &all, &[]), empty())
                }
                4 => self.sums(),
                5 => self.start_test(&landed),
                _ => return self.testing(&landed),
            };
            let (bytes, leaves) = (self.ch.send(message), old && self.ch.round == 4);
            if self.ch.round == 4 && !self.task.sealed {
                self.forget();
            }
            if !leaves {
                return Ok(Step::Send(bytes));
            }
            self.ch.close();
            (self.held, self.own) = (none(), none());
            Ok(Step::Done(None, bytes))
        })
    }

    /// Passes if all new parties say that they stored their shares.
    pub fn confirm(mut self, incoming: &[u8]) -> Result<(), Abort> {
        ct::wiped!(131_072, {
            require(self.ch.round == 9, Abort::OutOfTurn)?;
            self.ch.take(incoming)?;
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use moulin_majority::group::{Group, Kind};

    #[test]
    fn old_terms_hide_the_share_and_sum_to_the_key() {
        let (old, holders, joining) = (vec![1, 2], vec![0, 1], vec![1, 2, 3]);
        let group = Group { kind: Kind::Reshare, old, new: 3, f: 1, new_f: 1, k: 0, holders, joining };
        let (shares, none) = ([[Fp::ONE; 4], [Fp::from_i64(2); 4]], vec![Fp::ZERO; DEAL.counts[0]]);
        let term =
            |i| old_term(&Channel::new(group.clone(), i, Secret::new(vec![7; KEY * 5])), &shares[i], &none);
        let [a, b] = [0, 1].map(|i| moulin_core::pack::read_values::<Fp>(&term(i)));
        // The line through (1, 1) and (2, 2) meets 0 at 0, with the weights 2 and -1.
        assert!((0..4).all(|k| a[k] + b[k] == Fp::ZERO && a[k] != Fp::from_i64(2)));
    }
}
