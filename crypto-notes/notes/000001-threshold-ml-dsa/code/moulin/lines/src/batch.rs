//! A batch of majority Moulin whose nonces are one block of lines: rounds 2 to 16. The deal, the rounding, the hidden coins of
//! the rejection test and the check are those of the plain batch. The public signs come from the pieces of the dealers,
//! whose binding hashes are listed in round 2 and which open in round 4, after the echo on the deal. The nonce takes
//! rounds 5 and 6, and its correlation with the mask of the key round 7. The module sealed starts the batch.
use core::marker::PhantomData;

use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::LEN_K;
use moulin_core::ntt::{N, forward_each};
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;
use moulin_majority::channel::{Message, empty};
use moulin_majority::coins::{COIN_BITS, Coins, STEPS, TIED, are_bits, first_one};
use moulin_majority::committee::{KEY, Share, Shared, Task};
use moulin_majority::engine::{Engine, Sizes, bits, coin_field};
use moulin_majority::group::has;
use moulin_majority::plain::correlation;
use moulin_majority::prepare::{Early, Made, Outputs, Prepare, Program};
use moulin_majority::rounding::candidates;
use moulin_majority::suite::PARAMS;
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, require};

use crate::hash::{BIND_BYTES, PIECE_BYTES, bind, piece};
use crate::paley::Paley;
use crate::signs::expand;
use crate::suite::{Accepted, Suite};
use crate::sums::factors;

/// The protocol's name, which each task holds.
pub const VERSION: &[u8] = b"moulin-m-lines-1";
/// The products of one hidden coin of the rejection test, over all its steps.
const COIN_PRODUCTS: usize = STEPS[0] + STEPS[1] + STEPS[2] + STEPS[3] + STEPS[4] + STEPS[5];
/// The kept masks of an attempt beside its candidate: for the correlation, and for the values of two mask candidates.
const KEPT: usize = N + 2 * TIED;
/// The place of the binding hashes among the fields of round 2, and of the pieces among those of round 4.
pub(crate) const BIND_FIELD: usize = 2;
pub(crate) const PIECE_FIELD: usize = 4;

/// Whether one byte names the suite, and it reads a stored key as majority Moulin made it. A false scale would give a bias that
/// no run shows.
pub(crate) fn fits(suite: &Suite) -> bool {
    let own = &suite.params;
    let scaled = own.scales == PARAMS.scales && own.lifts == PARAMS.lifts;
    own.id < 256 && own.key == PARAMS.key && scaled && own.caps == PARAMS.caps
}

/// The task of one block on the set S, for a key of majority Moulin. The audit of the rounding opens one candidate for four
/// attempts.
pub fn task(on: &Shared, set: &[u8], suite: &Suite) -> Option<Task> {
    if !on.committee.is_own() || !fits(suite) {
        return None;
    }
    let mut task = Task::sized(on, set, suite.profile.attempts, 0, 0)?;
    (task.audits, task.params) = (suite.profile.attempts / 4, suite.params);
    task.parts[0] = VERSION.to_vec();
    task.parts.push([suite.params.id as u8].to_vec());
    Some(task)
}

/// The task that these bytes ask for on this sharing under this suite, if they are the bytes of such a task.
pub fn read_task(bytes: &[u8], on: &Shared, suite: &Suite) -> Option<Task> {
    let parts = moulin_core::hash::spans(bytes, 8)?;
    if parts[4].of(bytes).is_empty() {
        return None;
    }
    let task = task(on, &parts[4].of(bytes)[1..], suite)?;
    if task.write() == bytes { Some(task) } else { None }
}

/// The task that these bytes ask of a share, which must hold its pair keys. Memory grows with the set, so the caller
/// names the most parties that it accepts.
pub fn admit(share: &Share, bytes: &[u8], suite: &Suite, most: usize) -> Result<Task, Abort> {
    require(share.pair_keys.len() == KEY * share.public.committee.n(), Abort::Task)?;
    let Some(task) = read_task(bytes, &share.public, suite) else { return Err(Abort::Task) };
    require(task.group.size() <= most, Abort::Task)?;
    Ok(task)
}

/// Whether these are so many parts, with the protocol's name and the number of a suite.
fn is_named(parts: &[Vec<u8>], count: usize, id: u8) -> bool {
    parts.len() == count && parts[0][..] == VERSION[..] && parts[7].len() == 1 && parts[7][0] == id
}

/// Whether a task has the name, the parameters and the sizes of this suite. The sealed layer adds a ninth part.
pub(crate) fn is_under(task: &Task, suite: &Suite) -> bool {
    let attempts = suite.profile.attempts;
    let named = is_named(&task.parts, 8 + task.sealed as usize, suite.params.id as u8);
    let sized = task.attempts == attempts && task.audits == attempts / 4 && task.group.k == 0;
    named && sized && task.params == suite.params
}

/// Starts a batch with the sealed layer off. The seed must be uniform, secret and used once, and the batch must never be
/// copied or resumed: one repeat can give the key away. sealed::start is made to bear this while one holder is sound.
pub fn start_unsealed<A: Accepted>(
    share: &Share,
    task: &[u8],
    seed: &[u8; 64],
    most: usize,
) -> Result<(Prepare<Lines<A>>, Vec<u8>), Abort> {
    Prepare::start_on(share, admit(share, task, &A::SUITE, most)?, seed)
}

/// The counts that a block takes from the engine.
pub fn sizes(suite: &Suite, task: &Task) -> Sizes {
    let (k, all, lines) = (task.attempts, candidates(task), suite.profile.lines());
    let (signs, first) = (suite.profile.signs() + COIN_BITS * k, (all + 1) * COORDINATES);
    Sizes {
        signs,
        masks: lines + COIN_PRODUCTS * k,
        kept: [first + KEPT * k, COORDINATES * all],
        first,
        products: signs + lines + (2 * COORDINATES + COIN_PRODUCTS) * k,
    }
}

/// The points of candidate c among the kept values, or none.
fn candidate<F>(all: &[F], c: usize) -> &[F] {
    if all.is_empty() { all } else { &all[COORDINATES * c..COORDINATES * (c + 1)] }
}

/// One party's state under the suite A.
pub struct Lines<A> {
    accepted: PhantomData<A>,
    engine: Engine,
    /// The secret signs of the block, and from round 5 on the outer signs alone.
    signs: Secret<Vec<Fp>>,
    coins: Coins,
    /// The coordinator's word, and the opened values of the nonces and of the correlations.
    images: Vec<Fq>,
    nonces: Vec<Fp>,
    correlations: Vec<Fp>,
    /// A dealer's own piece of the coin until it opens, and the binding hashes of all dealers.
    piece: Secret<Vec<u8>>,
    binds: Vec<u8>,
    outputs: Outputs,
}

impl<A: Accepted> Lines<A> {
    /// The points of the signs that the party holds, for tests.
    #[cfg(feature = "testing")]
    pub fn signs(&self) -> &[Fp] {
        &self.signs
    }

    /// The place of the next unused working value, for tests.
    #[cfg(feature = "testing")]
    pub fn next_mask(&self) -> usize {
        self.engine.work.next
    }

    /// Round 2: the deal, and the binding hash of a dealer's piece of the coin.
    fn second(&mut self, e: &Early) -> Message {
        let (mut fields, mut entries) = self.engine.deal(&e.ch);
        let (group, mut bound) = (&e.ch.group, empty());
        if has(&group.dealers(), e.ch.me) {
            self.piece = piece(&e.ch.session, &e.seeds);
            bound = Secret::new(bind(&e.ch.session, group.number(e.ch.me), &self.piece));
        }
        fields.push(Field::plain(group, Route::List, &group.dealers(), &[Vector::bytes(BIND_BYTES)]));
        entries.push(bound);
        (fields, entries)
    }

    /// Round 3: the squares, the echo on the deal, and the rounding. The binding hashes are kept.
    fn third(&mut self, e: &Early, landed: &Landed) -> Message {
        let dealers = e.ch.group.dealers();
        for d in 0..dealers.len() {
            self.binds.extend_from_slice(landed.entry(BIND_FIELD, dealers[d]));
        }
        let (mut fields, mut entries) = self.engine.squares(&e.ch, landed);
        let kept = &self.engine.kept;
        let (field, entry) =
            e.dithers.round(&e.ch, &e.params, &e.seeds, &kept.0, &kept.1, candidates(&e.task));
        fields.push(field);
        entries.push(entry);
        fields.push(Field::plain(&e.ch.group, Route::Word, &[], &[Vector::bytes(64)]));
        entries.push(empty());
        (fields, entries)
    }

    /// Round 4: the first products of the hidden coins, the audit, and the list of the pieces.
    fn fourth(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let k = e.task.attempts;
        self.signs = self.engine.signs(landed)?;
        let block = self.signs.len().min(A::SUITE.profile.signs());
        self.coins = Coins::under(bits(&self.signs[block..]), A::SUITE.thresholds);
        self.coins.open(0, &mut self.engine.work);
        let (mut message, kept) = (self.engine.open(&e.ch, STEPS[0] * k), &self.engine.kept);
        e.audit.answer(&e.ch, &e.params, &e.seeds, &kept.0, &kept.1, &mut message);
        message.0.push(Field::plain(&e.ch.group, Route::Word, &[], &[Vector::values_q(LEN_K * k)]));
        message.1.push(empty());
        message.0.push(coin_field(&e.ch, &[Vector::bytes(PIECE_BYTES)]));
        message.1.push(core::mem::replace(&mut self.piece, Secret::new(Vec::new())));
        Ok(message)
    }

    /// Round 5: the entry of each line, which is the product of its two factors under the public signs.
    fn entries(&mut self, e: &Early, coin: &[u8]) {
        let profile = &A::SUITE.profile;
        let public = expand(profile, &e.ch.session, coin);
        let (short, long) = factors(profile, &public, &self.signs);
        for l in 0..short.len() {
            self.engine.work.times(short[l], long[l]);
        }
        self.signs = Secret::new(self.signs[profile.outer()..profile.signs()].to_vec());
    }

    /// Round 6: each nonce, which is the outer sign times the mixed entries, less its rounded candidate.
    fn nonces(&mut self, e: &Early, entries: &[Fp]) {
        let mixed = Paley::new(entries.len()).apply(entries);
        for v in 0..self.signs.len() {
            let mask = self.engine.kept.0[COORDINATES * e.audit.live[v / COORDINATES] + v % COORDINATES];
            self.engine.work.relations.product(self.signs[v], mixed[v]);
            self.engine.work.relations.close(Fp::ZERO, mask);
        }
        self.signs = Secret::new(Vec::new());
    }

    /// Round 7: the correlation of each nonce with the mask of the key.
    fn correlate(&mut self, e: &Early, nonces: &[Fp]) {
        let mut mask = Secret::new(candidate(&self.engine.kept.0, candidates(&e.task)).to_vec());
        let mut slots = Secret::new(nonces.to_vec());
        forward_each(&mut mask);
        forward_each(&mut slots);
        for n in 0..N * (nonces.len() / COORDINATES) {
            correlation(&mut self.engine.work.relations, &e.params, candidate(&slots, n / N), &mask, n % N);
            self.engine.tie(Fp::ZERO);
        }
    }

    /// Round 10: the bits [r < P] open, and the values of each candidate are tied to kept masks.
    fn tie(&mut self, k: usize) {
        for c in 0..2 * k {
            self.engine.work.relations.close(self.coins.in_range(c), Fp::ZERO);
        }
        for c in 0..2 * k {
            let tied = self.coins.tied(c);
            for j in 0..TIED {
                self.engine.tie(tied[j]);
            }
        }
        self.coins = Coins::default();
    }

    /// The pieces of all dealers in the order of their numbers, each tested against its binding hash.
    fn pieces(&self, e: &Early, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (group, mut coin) = (&e.ch.group, Vec::new());
        let dealers = group.dealers();
        for d in 0..dealers.len() {
            let piece = landed.entry(PIECE_FIELD, dealers[d]);
            let due = &self.binds[BIND_BYTES * d..BIND_BYTES * (d + 1)];
            require(bind(&e.ch.session, group.number(dealers[d]), piece) == due, Abort::Inconsistent)?;
            coin.extend_from_slice(piece);
        }
        Ok(coin)
    }

    /// Rounds 5 to 10, on the reply to the round before. All parties test the pieces.
    fn program(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (k, step, opened) = (e.task.attempts, e.ch.round - 5, landed.values::<Fp>(0, 0));
        let (lead, out, mut coin) = (opened.len() - STEPS[step] * k, self.engine.land(&opened), Vec::new());
        if step == 0 {
            coin = self.pieces(e, landed)?;
            self.images = landed.values(3, 0);
        } else if step == 2 {
            self.nonces = opened[..lead].to_vec();
        } else if step == 3 {
            self.correlations = opened[..lead].to_vec();
        }
        if self.engine.deals_in() {
            self.coins.land(step, &out[lead..]);
            if step == 0 {
                self.entries(e, &coin);
            } else if step == 1 {
                self.nonces(e, &out[..lead]);
            } else if step == 2 {
                self.correlate(e, &out[..lead]);
            }
            if step < 5 { self.coins.open(step + 1, &mut self.engine.work) } else { self.tie(k) }
        }
        let own = [A::SUITE.profile.lines(), COORDINATES * k, N * k, 0, 0, 0][step];
        let coins = [STEPS[1], STEPS[2], STEPS[3], STEPS[4], STEPS[5], 2 + 2 * TIED][step];
        Ok(self.engine.open(&e.ch, own + coins * k))
    }

    /// The outputs: each is a kept mask plus the value that opened under it. An attempt with no candidate in range is void.
    fn keep(&mut self, e: &Early, landed: &Landed) -> Result<(), Abort> {
        let (k, all, opened, engine) =
            (e.task.attempts, candidates(&e.task), landed.values::<Fp>(0, 0), &mut self.engine);
        require(are_bits(&opened[..2 * k]), Abort::NoBit)?;
        engine.land(&opened);
        let first = (all + 1) * COORDINATES;
        self.outputs.mask = Secret::new(candidate(&engine.kept.0, all).to_vec());
        for i in 0..k {
            let (c, live) = (first_one(&opened, 2 * i, 2 * i + 2), e.audit.live[i]);
            let told = candidate(&self.nonces, i).to_vec();
            self.outputs.attempts.push(if c == 2 * i + 2 {
                None
            } else {
                Some(Box::new(Made {
                    image: self.images[LEN_K * i..LEN_K * (i + 1)].to_vec(),
                    nonce: engine.unmasked(COORDINATES * live, &told),
                    correlation: engine.unmasked(first + N * i, &self.correlations[N * i..N * (i + 1)]),
                    coin: engine.unmasked(
                        first + N * k + TIED * c,
                        &opened[2 * k + TIED * c..2 * k + TIED * (c + 1)],
                    ),
                    mask_q: Secret::new(candidate(&engine.kept.1, live).to_vec()),
                    told,
                }))
            });
        }
        Ok(())
    }
}

impl<A: Accepted> Program for Lines<A> {
    /// Round 2 refuses a task under another suite.
    fn new(task: &Task) -> Self {
        Self {
            accepted: PhantomData,
            engine: Engine::new(sizes(&A::SUITE, task)),
            signs: Secret::new(Vec::new()),
            coins: Coins::default(),
            images: Vec::new(),
            nonces: Vec::new(),
            correlations: Vec::new(),
            piece: Secret::new(Vec::new()),
            binds: Vec::new(),
            outputs: Outputs::default(),
        }
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        match e.ch.round {
            2 => {
                require(is_under(&e.task, &A::SUITE), Abort::Task)?;
                Ok(Some(self.second(e)))
            }
            3 => Ok(Some(self.third(e, landed))),
            4 => Ok(Some(self.fourth(e, landed)?)),
            5..=10 => Ok(Some(self.program(e, landed)?)),
            11 => {
                self.keep(e, landed)?;
                Ok(Some(self.engine.check_start(&e.ch)))
            }
            round => self.engine.check(&e.ch, landed, round - 11),
        }
    }

    fn outputs(self) -> Outputs {
        self.outputs
    }
}
