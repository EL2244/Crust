//! Rounds 12 to 17: the outputs, and the six steps of packed Moulin's check. The factors of the lines join the first part
//! as one pair for each slot.
use moulin_core::dist::COORDINATES;
use moulin_core::field::{Fp, Fq, weigh};
use moulin_core::fips::LEN_K;
use moulin_core::ntt::N;
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;
use moulin_core::shamir::numbers;
use moulin_majority::channel::{Channel, Message, entry, single};
use moulin_majority::coins::{TIED, are_bits, first_one};
use moulin_majority::engine::{coin, coin_field, coin_q, quads};
use moulin_majority::extension::K;
use moulin_majority::fold;
use moulin_majority::open::{at_zero, fit_sum};
use moulin_majority::prepare::{Early, Made};
use moulin_majority::relations::Claim;
use moulin_majority::suite::{D, DQ, OPEN_PAD};
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, require};

use super::layout::{NONCES, slots, weights};
use super::{Packed, Points, none};

/// The sum over slots s of sigma^(s + 1) times value s.
fn over_slots(sigma: K, values: &[K]) -> K {
    let (mut sum, mut power) = (K::ZERO, sigma);
    for s in 0..values.len() {
        sum = sum + power * values[s];
        power = power * sigma;
    }
    sum
}

/// The weight of the party at this place in a sum over all slots.
fn slot_weight(points: &[u8], place: usize, k: usize, sigma: K) -> K {
    let (weights, mut own) = (weights(&numbers::<Fp>(points), points.len(), &slots(0, k)), Vec::new());
    for s in 0..k {
        own.push(K::of(weights[s][place]));
    }
    over_slots(sigma, &own)
}

/// count values from place first on, or none if the vector is empty.
fn part<T>(all: &[T], first: usize, count: usize) -> &[T] {
    if all.is_empty() { all } else { &all[first..first + count] }
}

/// X(r) and Y(r) of the first fold, after the pair that starts this row of values.
fn folded(pieces: [usize; 2], r: K, claim: &Claim, pair: &[Fp]) -> [Secret<Vec<K>>; 2] {
    fold::first_fold(pieces, r, claim, [K::at(pair, 0), K::at(pair, 1)])
}

impl<A> Packed<A> {
    /// The check's own kept values from place n on.
    fn own(&self, e: &Early, n: usize, count: usize) -> &[Fp] {
        part(&self.kept, self.l.rest() + COORDINATES + N * e.task.attempts + n, count)
    }

    /// The values of round 11 as kept points, slot by slot: a bit as it is, and a tied value plus its mask.
    fn tie(&mut self, clear: &[Fp]) {
        let (l, count) = (self.l, self.l.shown(11));
        for n in 0..if self.holds() { l.k * count } else { 0 } {
            let (s, j) = (n / count, n % count);
            let mask = if j < 2 * l.groups { Fp::ZERO } else { self.kept[l.tie_at(j - 2 * l.groups, s)] };
            self.tied.push(mask + clear[l.k * j + s]);
        }
    }

    /// Attempt i, which is attempt g of block s, or None if it is void.
    fn made(&self, e: &Early, clear: &[Fp], i: usize) -> Option<Box<Made>> {
        let (l, s, g) = (self.l, i / self.l.groups, i % self.l.groups);
        let c = 2 * g + first_one(&[clear[l.k * 2 * g + s], clear[l.k * (2 * g + 1) + s]], 0, 2);
        if c == 2 * g + 2 {
            return None;
        }
        Some(Box::new(Made {
            image: self.images[LEN_K * i..LEN_K * (i + 1)].to_vec(),
            told: self.told[COORDINATES * i..COORDINATES * (i + 1)].to_vec(),
            nonce: Secret::new(part(&self.nonces, COORDINATES * i, COORDINATES).to_vec()),
            correlation: Secret::new(part(&self.correlations, N * i, N).to_vec()),
            coin: Secret::new(part(&self.tied, l.shown(11) * s + 2 * l.groups + TIED * c, TIED).to_vec()),
            mask_q: Secret::new(part(&self.kept_q, COORDINATES * e.audit.live[i], COORDINATES).to_vec()),
        }))
    }

    /// The outputs, and step 1 of the check: the first coins.
    pub(super) fn keep(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (l, clear, [x, y]) = (self.l, landed.values::<Fp>(1, 0), e.task.extra);
        require(are_bits(&clear[..2 * l.groups * l.k]), Abort::NoBit)?;
        if e.ch.is_party() {
            self.work.relations.land(&vec![Fp::ZERO; l.shown(11)]);
        }
        self.tie(&clear);
        (self.covers, self.late) = (none(), none());
        for i in 0..e.task.attempts {
            let made = self.made(e, &clear, i);
            self.outputs.attempts.push(made);
        }
        self.outputs.mask = Secret::new(part(&self.kept, l.rest(), COORDINATES).to_vec());
        self.outputs.extra.0 = Secret::new(part(&self.kept, l.counts[1] - D - x, x).to_vec());
        self.outputs.extra.1 = Secret::new(part(&self.kept_q, COORDINATES * l.candidates, y).to_vec());
        let mut points = entry(self.own(e, 0, D));
        points.extend_from_slice(&entry(self.own(e, D, D)));
        points.extend_from_slice(&entry(part(&self.kept_q, l.counts[2] - DQ, DQ)));
        Ok(single(coin_field(&e.ch, &[Vector::values(D), Vector::values(D), Vector::values_q(DQ)]), points))
    }

    /// The sum for the test of degrees on dealt values, then given ones, with the blind that ends the dealt ones.
    fn fit(r: K, dealt: &[Fp], mut given: Points) -> Points {
        given.extend_from_slice(&dealt[dealt.len() - D..]);
        fit_sum(r, &dealt[..dealt.len() - D], &given)
    }

    /// The first part: all products, the linear terms against 1, and for each slot the weighed factors against the
    /// public polynomial that is 1 in this slot and 0 in the others.
    fn first(&mut self, r: K) -> Claim {
        let (l, mut claim) = (self.l, core::mem::take(&mut self.work.relations).join(r, r));
        let weight = r.pow(l.start(5) as u64);
        claim.push(K::ZERO - claim.z[0], Fp::ONE);
        for s in 0..l.k {
            claim.push(
                weight * weigh(r, &self.factors[2 * l.lines * s..2 * l.lines * (s + 1)], &[]),
                self.basis[s],
            );
        }
        self.factors = none();
        claim
    }

    /// The second part: the correlations, which follow count relations, and the kept values that the first part must give.
    fn second(&mut self, r: K, count: usize) -> Claim {
        let (l, last, mut due) = (self.l, self.l.shown(11), Secret::new(Vec::new()));
        let mut claim = core::mem::take(&mut self.second).join(r.pow(count as u64 + 1), r);
        let (a, b) = (r.pow(l.start(NONCES) as u64), r.pow((count - last) as u64));
        for s in 0..l.k {
            let nonces = weigh(r, &self.nonces[l.b * s..l.b * (s + 1)], &[]);
            due.push(a * nonces + b * weigh(r, &self.tied[last * s..last * (s + 1)], &[]));
        }
        claim.z[0] = claim.z[0] + over_slots(self.sigma, &due);
        (self.nonces, self.tied) = (none(), none());
        claim
    }

    /// A party's term of the sum over all slots of the first H, plus a dealer's term of the second H less its masks.
    fn summed(&self, e: &Early, first: &[K], second: &[K], masks: usize, count: usize) -> Message {
        let (ch, olds, mut values) = (&e.ch, e.ch.group.olds(), none());
        if ch.is_party() {
            let (mu, masks) =
                (slot_weight(&ch.group.old, ch.me, self.l.k, self.sigma), self.own(e, masks, D * count));
            let weight: Fp = ch.group.weight(&ch.group.dealers(), ch.me);
            for x in 0..count {
                let more =
                    if second.is_empty() { K::ZERO } else { (second[x] - K::at(masks, x)).scale(weight) };
                values.extend_from_slice(&(mu * first[x] + more).0);
            }
            ch.pad(OPEN_PAD, ch.round, &olds, &mut values);
        }
        single(Field::plain(&ch.group, Route::Sum, &olds, &[Vector::values(D * count)]), entry(&values))
    }

    /// Step 2: the sums for the test of degrees, both parts, and H of the first fold.
    pub(super) fn join(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (ch, k1) = (&e.ch, self.l.pieces[0]);
        let (r, r_q, mut first, mut second) = (coin(ch, landed, 0)?, coin_q(ch, landed, 2)?, none(), none());
        self.sigma = coin(ch, landed, 1)?;
        require(self.sigma != K::ZERO, Abort::BadCoin)?;
        if ch.is_party() {
            let count = self.work.relations.len();
            self.fits[0] = entry(&Self::fit(r, &self.work.plain, core::mem::take(&mut self.given)));
            let part = self.first(r);
            first = fold::first_products(self.l.pieces, &part);
            self.parts.push(part);
            if self.holds() {
                self.fits[1] = entry(&Self::fit(r, &self.kept, none()));
                self.fits[1].extend_from_slice(&entry(&fit_sum(
                    r_q,
                    &[],
                    &self.kept_q[..self.l.counts[2] - DQ],
                )));
                let part = self.second(r, count);
                second = if ch.among(&ch.group.dealers()) {
                    fold::first_products(self.l.pieces, &part)
                } else {
                    none()
                };
                self.z[0] = part.z[0];
                self.parts.push(part);
            }
        }
        Ok(self.summed(e, &first, &second, 4 * D, 2 * k1 - 2))
    }

    /// Steps 3 and 5: H from the sums and the masks at place n, and the next coin.
    pub(super) fn next_coin(&mut self, e: &Early, landed: &Landed, n: usize, coin: usize) -> Message {
        let sums = landed.values::<Fp>(0, 0);
        if self.holds() {
            self.h = quads(&sums, self.own(e, n, sums.len()));
        }
        single(coin_field(&e.ch, &[Vector::values(D)]), entry(self.own(e, coin, D)))
    }

    /// Step 4: the first fold, and H of the second.
    pub(super) fn fold(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (ch, [k1, k2], parts) = (&e.ch, self.l.pieces, core::mem::take(&mut self.parts));
        let (r, mut first, mut second) = (coin(ch, landed, 0)?, none(), none());
        if ch.is_party() {
            self.folded.push(folded([k1, k2], r, &parts[0], &self.work.plain[self.l.counts[0] - 3 * D..]));
            first = fold::second_products(&self.folded[0][0], &self.folded[0][1]);
            self.work.plain = none();
        }
        if self.holds() {
            self.folded.push(folded([k1, k2], r, &parts[1], self.own(e, D * (2 * k1 + 2), 2 * D)));
            self.z[0] = fold::first_value(k1, r, self.z[0], &self.h);
        }
        if ch.among(&ch.group.dealers()) {
            second = fold::second_products(&self.folded[1][0], &self.folded[1][1]);
        }
        Ok(self.summed(e, &first, &second, D * (2 * k1 + 4), 2 * k2))
    }

    /// Step 6: all list x and y of the first part, and holders add x, y and z of the second, each with its sums.
    pub(super) fn last(&mut self, e: &Early, landed: &Landed) -> Result<Message, Abort> {
        let (ch, r, mut points) = (&e.ch, coin(&e.ch, landed, 0)?, none());
        require(fold::misses(r, self.l.pieces[1]), Abort::BadCoin)?;
        for p in 0..self.folded.len() {
            let mut left = Secret::new(fold::second_fold(r, &self.folded[p][0]).0.to_vec());
            left.extend_from_slice(&fold::second_fold(r, &self.folded[p][1]).0);
            if p == 1 {
                left.extend_from_slice(&fold::second_value(r, self.z[0], &self.h).0);
            }
            points.extend_from_slice(&entry(&left));
            points.extend_from_slice(&self.fits[p]);
        }
        let field = Field::echo(&ch.group, b"gate", &[Vector::values(2 * D), Vector::values(D)]);
        let more = [Vector::values(3 * D), Vector::values(D), Vector::values_q(DQ)];
        Ok(single(field.and(&ch.group.holders, &more), points))
    }

    /// The test on step 6: the lists fit their degrees, and the products of both parts sum to z.
    pub(super) fn test(&self, ch: &Channel, landed: &Landed) -> Result<(), Abort> {
        let (group, l, olds) = (&ch.group, self.l, ch.group.olds());
        at_zero::<Fp>(group, landed, 0, 0, &olds, l.d)?;
        at_zero::<Fp>(group, landed, 0, 1, &olds, l.d)?;
        let w = at_zero::<Fp>(group, landed, 0, 2, &group.holders, group.f)?;
        at_zero::<Fp>(group, landed, 0, 3, &group.holders, group.f)?;
        at_zero::<Fq>(group, landed, 0, 4, &group.holders, group.f)?;
        let (rows, base) = (landed.rows::<Fp>(0, 0, &olds[..l.d + 1]), numbers::<Fp>(&group.old[..l.d + 1]));
        let (weights, mut products) = (weights(&base, l.d + 1, &slots(0, l.k)), Vec::new());
        for s in 0..l.k {
            let (mut x, mut y) = (K::ZERO, K::ZERO);
            for j in 0..l.d + 1 {
                x = x + K::at(&rows, 2 * j).scale(weights[s][j]);
                y = y + K::at(&rows, 2 * j + 1).scale(weights[s][j]);
            }
            products.push(x * y);
        }
        require(
            over_slots(self.sigma, &products) + K::at(&w, 0) * K::at(&w, 1) == K::at(&w, 2),
            Abort::FalseRelation,
        )
    }
}
