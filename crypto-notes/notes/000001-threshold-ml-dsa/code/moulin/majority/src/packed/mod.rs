//! Packed preprocessing, rounds 2 to 17. Each polynomial holds k values, so each party sends about 1/k of the points.
//!
//! A party opens a relation to the coordinator alone, as its point less its point of a cover of full degree. The
//! coordinator reads the slots and shares them again. One check at the end covers the parties and the coordinator.
use moulin_core::dist::{BITS, COORDINATES, M, SIGNS, V};
use moulin_core::field::{Fp, Fq, Scalar};
use moulin_core::fips::LEN_K;
use moulin_core::hadamard::{PAL, PALEY};
use moulin_core::ntt::{N, forward_each};
use moulin_core::pack::{Vector, len, read_values};
use moulin_core::secret::Secret;

use crate::Abort;
use crate::channel::{Channel, Entry, Message, empty, entry, single};
use crate::coins::{Coins, TIED, Work};
use crate::committee::Task;
use crate::engine::{Engine, HALF};
use crate::extension::K;
use crate::plain::{RUNS, correlation};
use crate::prepare::{Early, Outputs};
use crate::relations::Relations;
use crate::suite::D;
use crate::wire::{Field, Landed, Route};

mod dealing;
mod desk;
mod finish;
mod layout;
#[cfg(test)]
mod tests;
mod verify;

pub use desk::Desk;
use layout::Layout;
use verify::Part;

type Points = Secret<Vec<Fp>>;

/// One party's state.
pub struct Packed {
    l: Layout,
    /// The dealt plain points with the relations on them, and the plain points that the coordinator gave.
    work: Work,
    given: Points,
    /// The dealt kept points, those that the coordinator gave, and the points of the covers.
    kept: Points,
    kept_q: Secret<Vec<Fq>>,
    given_kept: Points,
    covers: Points,
    /// The three sums of signs of each coordinate, and the mixed values.
    sums: Points,
    mixed: Points,
    coins: Coins,
    /// The kept points of the nonces and of the values of round 11, slot by slot.
    nonces: Points,
    tied: Points,
    /// The relations on kept points, and their values.
    second: Relations,
    correlations: Points,
    images: Vec<Fq>,
    outputs: Outputs,
    /// The state of the check.
    sigma: K,
    parts: Vec<Part>,
    folded: Vec<[Secret<Vec<K>>; 2]>,
    z: Box<Secret<[K; 1]>>,
    h: Secret<Vec<K>>,
    fits: [Entry; 2],
}

fn none<T: zeroize::DefaultIsZeroes>() -> Secret<Vec<T>> {
    Secret::new(Vec::new())
}

/// Adds what reply n gave the party in vector v, at the places for which it takes a value.
fn take<F: Scalar>(ch: &Channel, l: &Layout, landed: &Landed, n: usize, v: usize, into: &mut [F]) {
    let field = if n == 7 { 1 } else { 0 };
    let (form, places) = (&landed.fields[field].given[ch.me], l.got(&ch.group, n, v, ch.me));
    let start = len(&form[..v]);
    let values = Secret::new(read_values::<F>(&landed.private.at(field)[start..start + form[v].len()]));
    for x in 0..places.len() {
        into[places[x]] = into[places[x]] + values[x];
    }
}

impl Packed {
    /// The state before round 2.
    pub fn new(task: &Task) -> Self {
        Self {
            l: Layout::of(task),
            work: Work::default(),
            given: none(),
            kept: none(),
            kept_q: none(),
            given_kept: none(),
            covers: none(),
            sums: none(),
            mixed: none(),
            coins: Coins::default(),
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

    fn holds(&self) -> bool {
        !self.kept.is_empty()
    }

    /// Round 2.
    fn deal(&mut self, ch: &Channel) -> Message {
        let mut told = empty();
        if ch.is_party() {
            let (entry, plain, covers, (kept, kept_q)) = dealing::send(ch, &self.l);
            (self.work.plain, self.kept, self.covers, self.kept_q) = (plain, kept, covers, kept_q);
            told = entry;
        }
        single(self.l.field(&ch.group, 2), told)
    }

    /// The field of round n, with these points less their covers.
    fn show(&self, e: &Early, n: usize, mut points: Points) -> Message {
        let start = self.l.start(n);
        for j in 0..points.len() {
            points[j] = points[j] - self.covers[self.l.cover_of(&e.audit.live, n, start, j)];
        }
        single(self.l.field(&e.ch.group, n), entry(&points))
    }

    /// The kept points of all candidates, by coordinate.
    fn candidates(&self) -> Points {
        let mut out = none();
        for n in 0..if self.holds() { COORDINATES * self.l.candidates } else { 0 } {
            let [p, s] = self.l.coordinate(n / COORDINATES, n % COORDINATES);
            out.push(self.kept[self.l.tie_at(p, s)]);
        }
        out
    }

    /// Round 3: the squares, the echo on the deal, and the rounding.
    fn third(&mut self, e: &Early, landed: &Landed) -> Message {
        let (ch, l, mut squares) = (&e.ch, self.l, none());
        if ch.is_party() {
            take(ch, &l, landed, 2, 0, &mut self.work.plain);
            take(ch, &l, landed, 2, 1, &mut self.kept);
            take(ch, &l, landed, 2, 2, &mut self.kept_q);
            for n in l.rest(false)..l.rest(false) + l.roots {
                squares.push(self.work.plain[n] * self.work.plain[n]);
            }
        }
        let (mut fields, mut entries) = self.show(e, 3, squares);
        let (field, told) =
            e.dithers.round(ch, &e.params, &e.seeds, &self.candidates(), &self.kept_q, l.candidates);
        fields.push(Field::new(&ch.group, Route::Echo, b"dealt", &ch.group.olds(), &ch.group.holders, &[]));
        fields.push(field);
        fields.push(Field::plain(&ch.group, Route::Word, &[], &[Vector::bytes(64)]));
        entries.push(empty());
        entries.push(told);
        entries.push(empty());
        (fields, entries)
    }

    /// The plain points that reply n gave, which also join those for the test of degrees.
    fn gift(&mut self, ch: &Channel, landed: &Landed, n: usize) -> Points {
        let mut points = Secret::new(vec![Fp::ZERO; self.l.gives(n, 0)]);
        take(ch, &self.l, landed, n, 0, &mut points);
        self.given.extend_from_slice(&points);
        points
    }

    /// Writes the product w a/sqrt(a^2) for source number n.
    fn sign(&mut self, w: Fp, n: usize) {
        let a = self.work.plain[self.l.rest(false) + n];
        self.work.relations.product(w * a, self.given[self.l.roots + n]);
    }

    /// Vector e of n in the block of polynomial p, at p.
    fn in_block(&self, n: usize, e: usize, p: usize) -> usize {
        let block = PALEY * self.l.c;
        block * (n * (p / block) + e) + p % block
    }

    /// Half of the weighted sum of fourteen signs.
    fn signs(&mut self, w: &[i64; SIGNS], p: usize) {
        for e in 0..SIGNS {
            self.sign(HALF * Fp::from_i64(w[e]), self.in_block(RUNS, e, p));
        }
    }

    /// The given roots b and inverses c must meet (a - b)(a + b) = 0 and c b = 1. These relations never open.
    fn roots(&mut self) {
        self.work.relations = Relations::with_room(self.l.pieces[0] * self.l.pieces[1]);
        let (l, relations) = (self.l, &mut self.work.relations);
        for n in 0..l.roots {
            let (a, b) = (self.work.plain[l.rest(false) + n], self.given[n]);
            relations.product(a - b, a + b);
            relations.close(Fp::ZERO, Fp::ZERO);
            relations.product(self.given[l.roots + n], b);
            relations.close(-Fp::ONE, Fp::ZERO);
        }
        relations.waiting();
        relations.land(&vec![Fp::ZERO; 2 * l.roots]);
        self.work.next = l.rest(false) + l.roots;
    }

    /// Relation j of round 4: a weighted sum of signs, a count of bits, the outer sign, or a bit of a coin.
    fn sum(&mut self, j: usize) {
        let (b, block) = (self.l.b, PALEY * self.l.c);
        let (kind, p) = (j / block % 3, block * (j / block / 3) + j % block);
        if j >= 3 * b {
            self.sign(HALF, 19 * b + j);
            self.work.masked(HALF);
        } else if kind == 0 {
            self.signs(&V, p);
            self.work.masked(Fp::ZERO);
        } else if kind == 1 {
            for e in SIGNS..SIGNS + BITS {
                self.sign(HALF, self.in_block(RUNS, e, p));
            }
            self.work.masked(HALF * Fp::from_i64(BITS as i64));
        } else {
            self.sign(Fp::ONE, self.in_block(RUNS, RUNS - 1, p));
            self.work.masked(Fp::ZERO);
        }
    }

    /// Round 4, with the audit.
    fn fourth(&mut self, e: &Early, landed: &Landed) -> Message {
        if e.ch.is_party() {
            self.gift(&e.ch, landed, 3);
            self.roots();
            for j in 0..self.l.zeroed(4) {
                self.sum(j);
            }
        }
        let waiting = self.work.relations.waiting();
        let (mut message, count) =
            (self.show(e, 4, waiting), if self.holds() { COORDINATES * self.l.candidates } else { 0 });
        e.audit.answer(&e.ch, &e.params, &e.seeds, &self.candidates(), &self.kept_q[..count], &mut message);
        message
    }

    /// Round 5: each coordinate before mixing, under a cover whose tie the coordinator's mixing turns into a plain mask.
    fn unmixed(&mut self, out: &[Fp]) {
        let b = self.l.b;
        (self.sums, self.coins) =
            (Secret::new(out[..3 * b].to_vec()), Coins::new(Secret::new(out[3 * b..].to_vec())));
        for p in 0..b {
            self.signs(&M, p);
            self.work.relations.product(self.sums[self.in_block(3, 0, p)], self.sums[self.in_block(3, 1, p)]);
            self.work.relations.close(Fp::ZERO, Fp::ZERO);
        }
    }

    /// Round 6: the outer sign times the second factor of the mixing, under the cover of a live candidate.
    fn nonces(&mut self, given: &[Fp]) {
        let l = self.l;
        for p in 0..l.b {
            self.mixed.push(self.work.plain[l.mix_at(p)] + given[p]);
        }
        for p in 0..l.b {
            let (u, mut sum) = (p / l.c, Fp::ZERO);
            for x in 0..PALEY {
                let value = self.mixed[l.c * (u - u % PALEY + x) + p % l.c];
                sum = if PAL[u % PALEY][x] == 1 { sum + value } else { sum - value };
            }
            self.work.relations.product(self.sums[self.in_block(3, 2, p)], sum);
            self.work.relations.close(Fp::ZERO, Fp::ZERO);
        }
        self.sums = none();
    }

    /// The kept points of the nonce of attempt i, by coordinate.
    fn nonce(&self, i: usize) -> Points {
        let mut out = none();
        for g in 0..if self.holds() { COORDINATES } else { 0 } {
            let [p, s] = self.l.coordinate(i, g);
            out.push(self.nonces[self.l.b * s + p]);
        }
        out
    }

    /// Round 7 at a holder: the nonces as kept points, and their correlations with the mask of the key.
    fn correlate(&mut self, e: &Early, landed: &Landed) {
        let (l, first) = (self.l, self.l.rest(true));
        self.given_kept = Secret::new(vec![Fp::ZERO; l.k * l.b]);
        take(&e.ch, &l, landed, 6, 1, &mut self.given_kept);
        for n in 0..l.k * l.b {
            let (s, p) = (n / l.b, n % l.b);
            self.nonces
                .push(self.kept[l.tie_at(l.tied_of(&e.audit.live, 6, p), s)] + self.given_kept[l.k * p + s]);
        }
        let mut mask = Secret::new(self.kept[first..first + COORDINATES].to_vec());
        forward_each(&mut mask);
        for i in 0..e.task.attempts {
            let mut slots = self.nonce(i);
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

    /// A party's relations of round n, from 5 to 11, on the reply to the round before.
    fn relations(&mut self, e: &Early, landed: &Landed, n: usize) {
        let (given, lead) = (self.gift(&e.ch, landed, n - 1), self.l.ahead(n - 1));
        let mut back = Secret::new(vec![Fp::ZERO; lead]);
        back.extend_from_slice(&given[if n == 6 { lead } else { 0 }..]);
        let out = self.work.relations.land(&back);
        if n == 5 {
            self.unmixed(&out);
        } else {
            self.coins.land(n - 6, &out[lead..]);
        }
        if n == 6 {
            self.nonces(&given);
        } else if n == 7 && self.holds() {
            self.correlate(e, landed);
        } else if n == 8 && self.holds() {
            self.correlations = self.second.land(&landed.values(0, 0));
        }
        if n < 11 { self.coins.open(n - 5, &mut self.work) } else { self.results() }
    }

    /// Rounds 5 to 11.
    fn program(&mut self, e: &Early, landed: &Landed) -> Message {
        let (ch, n) = (&e.ch, e.ch.round);
        if ch.is_party() {
            self.relations(e, landed, n);
        }
        let waiting = self.work.relations.waiting();
        let (mut fields, mut entries) = self.show(e, n, waiting);
        if n == 7 {
            let (mut first, mut sums) = Engine::summed(ch, self.second.waiting(), N * e.task.attempts);
            first.push(fields[0].clone());
            first.push(Field::plain(
                &ch.group,
                Route::Word,
                &[],
                &[Vector::values_q(LEN_K * e.task.attempts)],
            ));
            sums.push(core::mem::take(&mut entries[0]));
            sums.push(empty());
            return (first, sums);
        } else if n == 8 {
            self.images = landed.values(2, 0);
        } else if n == 11 {
            fields.push(Field::plain(
                &ch.group,
                Route::Word,
                &[],
                &[Vector::values(self.l.k * self.l.shown(11))],
            ));
            fields.push(Field::echo(&ch.group, b"held", &[]));
            entries.push(empty());
            entries.push(empty());
        }
        (fields, entries)
    }

    /// The message of the next round, and none once the check has passed.
    pub fn step(&mut self, e: &Early, landed: &Landed) -> Result<Option<Message>, Abort> {
        match e.ch.round {
            2 => Ok(Some(self.deal(&e.ch))),
            3 => Ok(Some(self.third(e, landed))),
            4 => Ok(Some(self.fourth(e, landed))),
            5..=11 => Ok(Some(self.program(e, landed))),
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

    /// The outputs. All other points go.
    pub fn outputs(self) -> Outputs {
        self.outputs
    }
}
