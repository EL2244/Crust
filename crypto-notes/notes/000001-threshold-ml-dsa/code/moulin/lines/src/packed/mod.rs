//! A packed batch of lines, rounds 2 to 17: k blocks in the k slots of each polynomial, each under public signs of its
//! own. The roots of all squares are public. For slot s a party scales its points of the sources by the inverse roots of
//! that slot and applies the maps of lines, which gives polynomials that are right in slot s. A factor is the sum of
//! these, each times the public polynomial that is 1 in its slot and 0 in the others. It opens under a mask and returns
//! at the degree of plain values, so all degrees and the check are those of packed Moulin.
use core::marker::PhantomData;

use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_K;
use moulin_core::ntt::{N, forward_each};
use moulin_core::pack::{Vector, len, read_values};
use moulin_core::secret::{Secret, Wipe};
use moulin_core::shamir::numbers;
use moulin_majority::channel::{Channel, Entry, Message, empty, entry, single};
use moulin_majority::coins::{Coins, TIED, Work};
use moulin_majority::committee::{KEY, Share, Shared, Task};
use moulin_majority::coordinator::Online;
use moulin_majority::engine::{Engine, HALF, coin_field};
use moulin_majority::extension::K;
use moulin_majority::plain::correlation;
use moulin_majority::prepare::{Early, Outputs, Prepare, Program};
use moulin_majority::relations::{Claim, Relations};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::suite::D;
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, require};

use crate::batch::{PIECE_FIELD, fits};
use crate::hash::{BIND_BYTES, PIECE_BYTES, bind, piece};
use crate::paley::Paley;
use crate::signs::expand;
use crate::suite::{Accepted, Suite};
use crate::sums::factors;

mod dealing;
pub(crate) mod desk;
mod finish;
pub(crate) mod layout;

use layout::{Layout, NONCES, RESULTS, slots, weights};

type Points = Secret<Vec<Fp>>;

/// The protocol's name, which each task holds.
pub const VERSION: &[u8] = b"moulin-m-lines-packed-1";
/// The most slots. The audit's sums and the numbers of rounding pairs have room for this many blocks.
pub const MOST_SLOTS: usize = 16;
/// The places of fields: binding hashes in round 2, roots in round 3, and late covers and images in round 4, where the
/// pieces have the place that they have in a plain batch.
pub(crate) const BIND_FIELD: usize = 1;
const ROOT_FIELD: usize = 3;
const LATE_FIELD: usize = 3;
const IMAGE_FIELD: usize = 5;

/// The field that holds the opened values of round n. The sums of correlations lead round 8.
fn shown_at(n: usize) -> usize {
    (n == NONCES + 1) as usize
}

/// The task of k blocks on the set S, whose w least parties hold the outputs.
pub fn task(on: &Shared, set: &[u8], suite: &Suite, k: usize, w: usize) -> Option<Task> {
    if !(2..=MOST_SLOTS).contains(&k) || !on.committee.is_own() || !fits(suite) {
        return None;
    }
    let mut task = Task::sized(on, set, suite.profile.attempts, k, w)?;
    task.attempts *= k;
    (task.audits, task.params) = (task.attempts / 4, suite.params);
    task.parts[0] = VERSION.to_vec();
    task.parts.push([suite.params.id as u8].to_vec());
    Some(task)
}

/// The task that these bytes ask for on this sharing under this suite, if they are the bytes of such a task.
pub fn read_task(bytes: &[u8], on: &Shared, suite: &Suite) -> Option<Task> {
    let parts = moulin_core::hash::spans(bytes, 9)?;
    let (set, shape) = (parts[4].of(bytes), parts[6].of(bytes));
    if set.is_empty() || shape.len() != 2 {
        return None;
    }
    let task = task(on, &set[1..], suite, shape[0] as usize, shape[1] as usize)?;
    if task.write() == bytes { Some(task) } else { None }
}

/// The task that these bytes ask of a share, which must hold its pair keys. Memory grows with the set and the slots,
/// so the caller names the most that it accepts.
pub fn admit(
    share: &Share,
    bytes: &[u8],
    suite: &Suite,
    [parties, slots]: [usize; 2],
) -> Result<Task, Abort> {
    require(share.pair_keys.len() == KEY * share.public.committee.n(), Abort::Task)?;
    let task = read_task(bytes, &share.public, suite).ok_or(Abort::Task)?;
    require(task.group.size() <= parties && task.group.k <= slots, Abort::Task)?;
    Ok(task)
}

/// Whether a task has the name, the parameters and the sizes of this suite. The sealed layer adds a tenth part.
pub(crate) fn is_under(task: &Task, suite: &Suite) -> bool {
    let (parts, k) = (&task.parts, task.group.k);
    let named =
        parts.len() == 9 + task.sealed as usize && parts[0] == VERSION && parts[8] == [suite.params.id as u8];
    let sized = task.attempts == k * suite.profile.attempts && task.audits == task.attempts / 4;
    named && sized && (2..=MOST_SLOTS).contains(&k) && task.params == suite.params
}

/// Starts a batch with the sealed layer off, under the duties and the risk of batch::start_unsealed.
pub fn start_unsealed<A: Accepted>(
    share: &Share,
    task: &[u8],
    seed: &[u8; 64],
    most: [usize; 2],
) -> Result<(Prepare<Packed<A>>, Vec<u8>), Abort> {
    Prepare::start_on(share, admit(share, task, &A::SUITE, most)?, seed)
}

/// Runs a call on the attempts of block s alone, since an online phase numbers its attempts by bytes.
fn in_block<T>(batch: &mut Batch, suite: &Suite, s: usize, call: impl FnOnce(&mut Batch) -> T) -> Option<T> {
    let size = suite.profile.attempts;
    if size * (s + 1) > batch.attempts.len() || batch.params != suite.params {
        return None;
    }
    batch.attempts.rotate_left(size * s);
    let mut rest = batch.attempts.split_off(size);
    let out = call(batch);
    batch.attempts.append(&mut rest);
    batch.attempts.rotate_right(size * s);
    Some(out)
}

/// The kind of an online phase, which names its block, so that equal numbers in two blocks give two channels.
fn kind(s: u8) -> [u8; 6] {
    [b'b', b'l', b'o', b'c', b'k', s]
}

/// The numbers of the attempts of block s that are neither void nor spent.
pub fn left(batch: &mut Batch, suite: &Suite, s: u8) -> Vec<u8> {
    in_block(batch, suite, s as usize, |batch| batch.left()).unwrap_or_default()
}

/// Round 1 of an online phase on block s. The caller gives the message M' that it agrees to sign.
pub fn sign(
    batch: &mut Batch,
    suite: &Suite,
    s: u8,
    request: &[u8],
    message: &[u8],
) -> Result<(Signing, Vec<u8>), Abort> {
    ct::wiped!(131_072, {
        let spent = in_block(batch, suite, s as usize, |batch| batch.spend(request, message, &kind(s)));
        Ok(Signing::start(spent.ok_or(Abort::Task)??))
    })
}

/// The coordinator's side of that phase, with the request for the holders. The last byte of a request names its block.
/// It refuses a party's batch, and a set that lacks a holder, on whom an honest complaint would name its maker.
pub fn ask(
    batch: &mut Batch,
    suite: &Suite,
    set: &[u8],
    s: u8,
    numbers: &[u8],
    message: &[u8],
) -> Result<(Online, Vec<u8>), Abort> {
    let held = batch.ch.group.old.iter().all(|i| set.contains(i));
    require(!batch.ch.is_party() && held, Abort::Task)?;
    let request = batch.request(numbers, message, &kind(s));
    Ok((Online::on(sign(batch, suite, s, &request, message)?.0, set), request))
}

/// One party's state under the suite A.
pub struct Packed<A> {
    accepted: PhantomData<A>,
    l: Layout,
    /// The values at the party's point of the public polynomials that are 1 in one slot and 0 in the others.
    basis: Vec<Fp>,
    /// The dealt plain points with the relations on them, and the plain points that the coordinator gave.
    work: Work,
    given: Points,
    /// The dealt kept points, the points of the covers of rounds 2 and 4, and the dealer's secrets under the pairs.
    kept: Points,
    kept_q: Secret<Vec<Fq>>,
    covers: Points,
    late: Points,
    secrets: Points,
    /// The inverse roots, by source and slot.
    inverses: Vec<Fp>,
    /// The outer signs, and for each slot the short and long factors that are right in it.
    outer: Points,
    factors: Points,
    coins: Coins,
    /// A rounding party's piece of the coin until it opens, and the binding hashes.
    piece: Entry,
    binds: Vec<u8>,
    /// The nonces less their pairs, and the kept points of the nonces and of the values of round 11, slot by slot.
    told: Vec<Fp>,
    nonces: Points,
    tied: Points,
    /// The relations on kept points, and their values.
    second: Relations,
    correlations: Points,
    images: Vec<Fq>,
    outputs: Outputs,
    /// The state of the check.
    sigma: K,
    parts: Vec<Claim>,
    folded: Vec<[Secret<Vec<K>>; 2]>,
    z: Box<Secret<[K; 1]>>,
    h: Secret<Vec<K>>,
    fits: [Entry; 2],
}

fn none<T>() -> Secret<Vec<T>>
where
    Vec<T>: Wipe,
{
    Secret::new(Vec::new())
}

/// Adds what reply n gave the party in vector v, at the places for which it takes a value.
fn take<F: Scalar>(ch: &Channel, l: &Layout, landed: &Landed, n: usize, v: usize, into: &mut [F]) {
    let field = shown_at(n);
    let (form, places) = (&landed.fields[field].given[ch.me], l.got(&ch.group, n, v, ch.me));
    let start = len(&form[..v]);
    let values = Secret::new(read_values::<F>(&landed.private.at(field)[start..start + form[v].len()]));
    for x in 0..places.len() {
        into[places[x]] = into[places[x]] + values[x];
    }
}

/// The inverses of nonzero values, with one inversion in all.
fn inverted(values: &[Fp]) -> Vec<Fp> {
    let (mut out, mut product) = (Vec::with_capacity(values.len()), Fp::ONE);
    for n in 0..values.len() {
        out.push(product);
        product = product * values[n];
    }
    product = product.inv();
    for n in (0..values.len()).rev() {
        out[n] = out[n] * product;
        product = product * values[n];
    }
    out
}

impl<A> Packed<A> {
    /// The points of the values whose squares open, and the count of plain values that are not yet used, for tests.
    #[cfg(feature = "testing")]
    pub fn sources(&self) -> (&[Fp], usize) {
        (&self.work.plain[..self.l.roots.min(self.work.plain.len())], self.work.plain.len() - self.work.next)
    }

    fn holds(&self) -> bool {
        !self.kept.is_empty()
    }
}

impl<A: Accepted> Packed<A> {
    /// Round 2: the deal, and the binding hash of a rounding party's piece of the coin.
    fn deal(&mut self, e: &Early) -> Message {
        let (ch, mut told, mut bound) = (&e.ch, empty(), empty());
        if ch.is_party() {
            let (entry, plain, covers, kept, secrets) = dealing::send(ch, &self.l);
            (self.work.plain, self.covers, self.secrets, told) = (plain, covers, secrets, entry);
            (self.kept, self.kept_q) = kept;
            let at = numbers::<Fp>(&[ch.group.point(ch.me)]);
            self.basis = weights(&slots(0, self.l.k), self.l.k, &at).remove(0);
        }
        if ch.among(&ch.group.rounders()) {
            self.piece = piece(&ch.session, &e.seeds);
            bound = Secret::new(bind(&ch.session, ch.group.number(ch.me), &self.piece));
        }
        let (mut fields, mut entries) = single(self.l.field(&ch.group, 2), told);
        fields.push(Field::plain(&ch.group, Route::List, &ch.group.rounders(), &[Vector::bytes(BIND_BYTES)]));
        entries.push(bound);
        (fields, entries)
    }

    /// The field of round n, with these points less their covers.
    fn show(&self, e: &Early, n: usize, mut points: Points) -> Message {
        let start = self.l.start(n);
        for j in 0..points.len() {
            let [deal, cover] = self.l.cover_of(n, start, j);
            points[j] = points[j] - if deal == 0 { self.covers[cover] } else { self.late[cover] };
        }
        single(self.l.field(&e.ch.group, n), entry(&points))
    }

    /// The kept points mod P of all rounding pairs, by coordinate.
    fn pairs(&self) -> Points {
        let mut out = none();
        for c in 0..if self.holds() { self.l.candidates } else { 0 } {
            out.extend_from_slice(&self.kept[self.l.pair_at(c)..self.l.pair_at(c) + COORDINATES]);
        }
        out
    }

    /// Round 3: the squares, the echo on the deal, and the rounding.
    fn third(&mut self, e: &Early, landed: &Landed) -> Message {
        let (ch, l, group) = (&e.ch, self.l, &e.ch.group);
        for d in group.rounders() {
            self.binds.extend_from_slice(landed.entry(BIND_FIELD, d));
        }
        if ch.is_party() {
            take(ch, &l, landed, 2, 0, &mut self.work.plain);
            take(ch, &l, landed, 2, 1, &mut self.kept);
            take(ch, &l, landed, 2, 2, &mut self.kept_q);
            self.work.relations = Relations::with_room(l.pieces[0] * l.pieces[1]);
            for n in 0..l.roots {
                self.work.relations.product(self.work.plain[n], self.work.plain[n]);
                self.work.relations.close(Fp::ZERO, Fp::ZERO);
            }
            self.work.next = l.roots;
        }
        let waiting = self.work.relations.waiting();
        let (mut fields, mut entries) = self.show(e, 3, waiting);
        let (field, told) =
            e.dithers.round(ch, &e.params, &e.seeds, &self.pairs(), &self.kept_q, l.candidates);
        fields.push(Field::new(group, Route::Echo, b"dealt", &group.olds(), &group.holders, &[]));
        fields.push(field);
        fields.push(Field::plain(group, Route::Word, &[], &[Vector::values(l.k * l.roots)]));
        fields.push(Field::plain(group, Route::Word, &[], &[Vector::bytes(64)]));
        entries.extend([empty(), told, empty(), empty()]);
        (fields, entries)
    }

    /// The point of the public polynomial with these values in the slots.
    fn through(&self, values: &[Fp]) -> Fp {
        Fp::dot(&self.basis, values)
    }

    /// Takes the roots. Each source must square to the square of its root, slot by slot.
    fn roots(&mut self, roots: &[Fp]) {
        let (k, mut back, mut squares) =
            (self.l.k, Vec::with_capacity(self.l.roots), vec![Fp::ZERO; self.l.k]);
        for n in 0..self.l.roots {
            for s in 0..k {
                squares[s] = roots[k * n + s] * roots[k * n + s];
            }
            back.push(self.through(&squares));
        }
        self.work.relations.land(&back);
        self.inverses = inverted(roots);
    }

    /// Round 4: the outer signs and the bits of the hidden coins, the audit, the covers of the nonces, and the pieces.
    fn fourth(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (ch, l, profile, mut told) = (&e.ch, self.l, &A::SUITE.profile, empty());
        let roots = landed.values::<Fp>(ROOT_FIELD, 0);
        require(!roots.contains(&Fp::ZERO), Abort::Malformed)?;
        if ch.is_party() {
            self.roots(&roots);
            for n in profile.outer()..l.roots {
                let [scale, plus] = if n < profile.signs() { [Fp::ONE, Fp::ZERO] } else { [HALF, HALF] };
                let over = self.through(&self.inverses[l.k * n..l.k * (n + 1)]);
                self.work.relations.product(scale * self.work.plain[n], over);
                self.work.masked(plus);
            }
            self.inverses.truncate(l.k * profile.outer());
            (told, self.late) = dealing::late(ch, &l, &e.audit.live, &core::mem::take(&mut self.secrets));
        }
        let waiting = self.work.relations.waiting();
        let (mut message, count) =
            (self.show(e, 4, waiting), if self.holds() { COORDINATES * l.candidates } else { 0 });
        e.audit.answer(ch, &e.params, &e.seeds, &self.pairs(), &self.kept_q[..count], &mut message);
        let form = [Vector::values((l.k - 1) * l.coverings()[1])];
        message.0.push(Field::plain(&ch.group, Route::Tell, &ch.group.olds(), &form));
        message.0.push(coin_field(ch, &[Vector::bytes(PIECE_BYTES)]));
        message.0.push(Field::plain(
            &ch.group,
            Route::Word,
            &[],
            &[Vector::values_q(LEN_K * e.task.attempts)],
        ));
        message.1.extend([told, core::mem::take(&mut self.piece), empty()]);
        Ok(message)
    }

    /// The pieces of the rounding parties in the order of their numbers, each tested against its binding hash.
    fn pieces(&self, e: &Early, landed: &Landed) -> Result<Vec<u8>, Abort> {
        let (group, rounders, mut coin) = (&e.ch.group, e.ch.group.rounders(), Vec::new());
        for d in 0..rounders.len() {
            let piece = landed.entry(PIECE_FIELD, rounders[d]);
            let due = &self.binds[BIND_BYTES * d..BIND_BYTES * (d + 1)];
            require(bind(&e.ch.session, group.number(rounders[d]), piece) == due, Abort::Inconsistent)?;
            coin.extend_from_slice(piece);
        }
        Ok(coin)
    }

    /// Round 5: both factors of each line. The public signs of slot s read the pieces and then the byte s. It gives the
    /// points of the factors. Their relations hold the masks alone, since their products join the check by slots.
    fn factors(&mut self, e: &Early, mut coin: Vec<u8>) -> Points {
        let (l, profile) = (self.l, &A::SUITE.profile);
        let (mut sums, mut scaled) = (Secret::new(vec![Fp::ZERO; 2 * l.lines]), none());
        for s in 0..l.k {
            scaled.clear();
            for n in 0..profile.outer() {
                scaled.push(self.work.plain[n] * self.inverses[l.k * n + s]);
            }
            coin.push(s as u8);
            let (short, long) = factors(profile, &expand(profile, &e.ch.session, &coin), &scaled);
            coin.pop();
            self.factors.extend_from_slice(&short);
            self.factors.extend_from_slice(&long);
            for j in 0..2 * l.lines {
                sums[j] = sums[j] + self.basis[s] * self.factors[2 * l.lines * s + j];
            }
        }
        self.inverses = Vec::new();
        for _ in 0..2 * l.lines {
            self.work.masked(Fp::ZERO);
        }
        sums
    }

    /// Round 7: each nonce, which is the outer sign times the mixed entries, under the cover of its pairs.
    fn nonces(&mut self, entries: &[Fp]) {
        let mixed = Paley::new(entries.len()).apply(entries);
        for v in 0..self.l.b {
            self.work.relations.product(self.outer[v], mixed[v]);
            self.work.relations.close(Fp::ZERO, Fp::ZERO);
        }
        self.outer = none();
    }

    /// Round 8 at a holder: the nonces as kept points, and their correlations with the mask of the key.
    fn correlate(&mut self, e: &Early) {
        let (l, first) = (self.l, self.l.rest());
        let mut mask = Secret::new(self.kept[first..first + COORDINATES].to_vec());
        forward_each(&mut mask);
        for i in 0..e.task.attempts {
            let (at, mut slots) = (l.pair_at(e.audit.live[i]), none());
            for g in 0..COORDINATES {
                slots.push(self.kept[at + g] + self.told[COORDINATES * i + g]);
            }
            self.nonces.extend_from_slice(&slots);
            forward_each(&mut slots);
            for x in 0..N {
                correlation(&mut self.second, &e.params, &slots, &mask, x);
                self.second.close(Fp::ZERO, self.kept[first + COORDINATES + N * i + x]);
            }
        }
    }

    /// Round 11: the bits [r < P] and the values of each candidate, under covers alone.
    fn results(&mut self) {
        for c in 0..2 * self.l.groups {
            self.work.relations.close(self.coins.in_range(c), Fp::ZERO);
        }
        for c in 0..2 * self.l.groups {
            let tied = self.coins.tied(c);
            for j in 0..TIED {
                self.work.relations.close(tied[j], Fp::ZERO);
            }
        }
        self.coins = Coins::default();
    }

    /// A party's relations of round n, from 5 to 11, on the reply to the round before. It gives what the first
    /// relations of round 5 add to their masks.
    fn relations(&mut self, e: &Early, landed: &Landed, n: usize, coin: Vec<u8>) -> Points {
        let (l, mut more) = (self.l, none());
        let mut back = Secret::new(vec![Fp::ZERO; l.shown(n - 1)]);
        take(&e.ch, &l, landed, n - 1, 0, &mut back[l.ahead(n - 1)..]);
        self.given.extend_from_slice(&back[l.ahead(n - 1)..]);
        let (out, lead) = (self.work.relations.land(&back), [l.b, 2 * l.lines, l.lines, l.b, 0, 0, 0][n - 5]);
        if n == 5 {
            self.outer = Secret::new(out[..lead].to_vec());
            self.coins = Coins::under(Secret::new(out[lead..].to_vec()), A::SUITE.thresholds);
            more = self.factors(e, coin);
        } else {
            self.coins.land(n - 6, &out[lead..]);
        }
        if n == 6 {
            for j in 0..l.lines {
                self.work.times(out[j], out[l.lines + j]);
            }
        } else if n == NONCES {
            self.nonces(&out[..lead]);
        } else if n == NONCES + 1 && self.holds() {
            self.correlate(e);
        } else if n == NONCES + 2 && self.holds() {
            self.correlations = self.second.land(&landed.values(0, 0));
        }
        if n < RESULTS {
            self.coins.open(n - 5, &mut self.work)
        } else {
            self.results()
        }
        more
    }

    /// Rounds 5 to 11.
    fn program(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (ch, n, l, mut coin, mut more) = (&e.ch, e.ch.round, self.l, Vec::new(), none());
        if n == 5 {
            coin = self.pieces(e, landed)?;
            self.images = landed.values(IMAGE_FIELD, 0);
        } else if n == NONCES + 1 {
            let clear = landed.values::<Fp>(1, 0);
            self.told = Vec::from_iter((0..l.k * l.b).map(|j| clear[l.k * (j % l.b) + j / l.b]));
        }
        if ch.is_party() {
            more = self.relations(e, landed, n, coin);
        }
        let mut waiting = self.work.relations.waiting();
        for j in 0..more.len() {
            waiting[j] = waiting[j] + more[j];
        }
        let (mut fields, mut entries) = self.show(e, n, waiting);
        if n == NONCES + 1 {
            let (mut first, mut sums) = Engine::summed(ch, self.second.waiting(), N * e.task.attempts);
            first.append(&mut fields);
            sums.append(&mut entries);
            return Ok((first, sums));
        } else if n == NONCES || n == RESULTS {
            let count = l.k * if n == NONCES { l.b } else { l.shown(n) };
            fields.push(Field::plain(&ch.group, Route::Word, &[], &[Vector::values(count)]));
            entries.push(empty());
        }
        if n == RESULTS {
            fields.push(Field::echo(&ch.group, b"held", &[]));
            entries.push(empty());
        }
        Ok((fields, entries))
    }
}

impl<A: Accepted> Program for Packed<A> {
    /// Round 2 refuses a task under another suite.
    fn new(task: &Task) -> Self {
        Self {
            accepted: PhantomData,
            l: Layout::of(task, &A::SUITE.profile),
            basis: Vec::new(),
            work: Work::default(),
            given: none(),
            kept: none(),
            kept_q: none(),
            covers: none(),
            late: none(),
            secrets: none(),
            inverses: Vec::new(),
            outer: none(),
            factors: none(),
            coins: Coins::default(),
            piece: empty(),
            binds: Vec::new(),
            told: Vec::new(),
            nonces: none(),
            tied: none(),
            second: Relations::default(),
            correlations: none(),
            images: Vec::new(),
            outputs: Outputs::default(),
            sigma: K::ZERO,
            parts: Vec::new(),
            folded: Vec::new(),
            z: Box::new(Secret::new([K::ZERO])),
            h: none(),
            fits: [empty(), empty()],
        }
    }

    fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        match e.ch.round {
            2 => {
                require(is_under(&e.task, &A::SUITE), Abort::Task)?;
                Ok(Some(self.deal(e)))
            }
            3 => Ok(Some(self.third(e, landed))),
            4 => Ok(Some(self.fourth(e, landed)?)),
            5..=11 => Ok(Some(self.program(e, landed)?)),
            12 => Ok(Some(self.keep(e, landed)?)),
            13 => Ok(Some(self.join(e, landed)?)),
            14 => Ok(Some(self.next_coin(e, landed, 4 * D, 2 * D))),
            15 => Ok(Some(self.fold(e, landed)?)),
            16 => Ok(Some(self.next_coin(e, landed, D * (2 * self.l.pieces[0] + 4), 3 * D))),
            17 => Ok(Some(self.last(e, landed)?)),
            _ => {
                self.test(&e.ch, landed)?;
                Ok(None)
            }
        }
    }

    fn outputs(self) -> Outputs {
        self.outputs
    }
}
