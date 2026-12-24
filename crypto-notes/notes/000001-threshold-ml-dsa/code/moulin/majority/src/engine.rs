//! The engine for one value in each polynomial: two deals, random signs, opened relations, and the check.
use moulin_core::field::{Element, Fp, Fq};
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;

use crate::channel::{Channel, Entry, Message, empty, entry, single};
use crate::coins::Work;
use crate::deal::{Both, Deal, none};
use crate::extension::{K, Kq};
use crate::fold;
use crate::open::{at_zero, fit_sum};
use crate::relations::{Claim, Relations};
use crate::suite::{D, DQ, OPEN_PAD};
use crate::wire::{Field, Landed, Route};
use crate::{Abort, require};

/// What a program takes from the engine.
#[derive(Clone, Copy)]
pub struct Sizes {
    /// The random values whose squares open first.
    pub signs: usize,
    /// The plain masks of products.
    pub masks: usize,
    /// The kept values mod P and mod q.
    pub kept: [usize; 2],
    /// The place of the first kept mask.
    pub first: usize,
    /// The products in all relations.
    pub products: usize,
}

/// 1/2 mod P.
pub const HALF: Fp = Fp::from_i64((moulin_core::field::P as i64 + 1) / 2);

/// The bit (1 + e)/2 of each sign e.
pub fn bits(signs: &[Fp]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(Vec::with_capacity(signs.len()));
    for i in 0..signs.len() {
        out.push(HALF * (Fp::ONE + signs[i]));
    }
    out
}

/// The elements of K in a row of values, each plus the element at the same place of a second row.
pub fn quads(values: &[Fp], plus: &[Fp]) -> Secret<Vec<K>> {
    let mut out = Secret::new(Vec::with_capacity(values.len() / D));
    for e in 0..values.len() / D {
        out.push(K::at(values, e) + K::at(plus, e));
    }
    out
}

/// A list of coins from the dealers.
pub fn coin_field(ch: &Channel, form: &[Vector]) -> Field {
    Field::plain(&ch.group, Route::List, &ch.group.dealers(), form)
}

/// The coin in K that vector v of such a list opens.
pub fn coin(ch: &Channel, landed: &Landed, v: usize) -> Result<K, Abort> {
    Ok(K::at(&at_zero::<Fp>(&ch.group, landed, 0, v, &ch.group.dealers(), ch.group.f)?, 0))
}

/// The coin in Kq that vector v opens.
pub fn coin_q(ch: &Channel, landed: &Landed, v: usize) -> Result<Kq, Abort> {
    Ok(Kq::read(&at_zero::<Fq>(&ch.group, landed, 0, v, &ch.group.dealers(), ch.group.f)?, 0))
}

/// Adds the pad of this round at a dealer.
fn pad(ch: &Channel, dealers: &[usize], values: &mut [Fp]) {
    if ch.among(dealers) {
        ch.pad(OPEN_PAD, ch.round, dealers, values);
    }
}

/// One party's side of the engine. Dealers hold plain and kept points, and other parties of S kept points alone.
pub struct Engine {
    sizes: Sizes,
    own: [Both; 2],
    /// The plain points mod P and the relations.
    pub work: Work,
    plain_q: Secret<Vec<Fq>>,
    /// The kept points.
    pub kept: Both,
    next_kept: usize,
    /// The claim and z lie in boxes, so that a move or an empty place leaves no secret bytes behind.
    claim: Option<Box<Claim>>,
    folded: [Secret<Vec<K>>; 2],
    /// The claimed value, and then H at the opened points.
    z: Box<Secret<[K; 1]>>,
    h: Secret<Vec<K>>,
    /// The sums for the test of degrees, on kept and on plain values.
    fits: [Entry; 2],
}

impl Engine {
    /// The engine before the deal.
    pub fn new(sizes: Sizes) -> Self {
        let (own, folded) = ([none(), none()], [Secret::new(Vec::new()), Secret::new(Vec::new())]);
        let (work, plain_q, z, h) =
            (Work::default(), Secret::new(Vec::new()), Secret::new([K::ZERO]), Secret::new(Vec::new()));
        Self {
            sizes,
            own,
            work,
            plain_q,
            kept: none(),
            next_kept: sizes.first,
            claim: None,
            folded,
            z: Box::new(z),
            h,
            fits: [empty(), empty()],
        }
    }

    /// The plain deal, which ends with the check's coins, masks and blind, and the kept deal, which ends with blinds.
    fn deals(&self) -> [Deal; 2] {
        let (s, [k1, k2]) = (self.sizes, fold::pieces(self.sizes.products));
        let plain = Deal { kept: false, counts: [s.signs + s.masks + D * (4 + 2 * k1 + 2 * k2), DQ] };
        [plain, Deal { kept: true, counts: [s.kept[0] + D, s.kept[1] + DQ] }]
    }

    /// The two fields of the deal.
    pub fn deal(&mut self, ch: &Channel) -> Message {
        let ([plain, kept], mut fields, mut entries) = (self.deals(), Vec::new(), Vec::new());
        let ((a, first), (b, second)) = (plain.send(ch), kept.send(ch));
        self.own = [a, b];
        fields.push(plain.field(&ch.group));
        fields.push(kept.field(&ch.group));
        entries.push(first);
        entries.push(second);
        (fields, entries)
    }

    /// Whether the party multiplies.
    pub fn deals_in(&self) -> bool {
        !self.work.plain.is_empty()
    }

    /// Takes the points, and opens the squares of the first values.
    pub fn squares(&mut self, ch: &Channel, landed: &Landed) -> Message {
        let [plain, kept] = self.deals();
        (self.work.plain, self.plain_q) = plain.take(ch, &self.own[0], landed, 0);
        self.kept = kept.take(ch, &self.own[1], landed, 1);
        (self.own, self.work.next) = ([none(), none()], self.sizes.signs);
        if self.deals_in() {
            self.work.relations = Relations::with_room(self.sizes.products);
        }
        for n in 0..if self.deals_in() { self.sizes.signs } else { 0 } {
            self.work.relations.product(self.work.plain[n], self.work.plain[n]);
            self.work.relations.close(Fp::ZERO, Fp::ZERO);
        }
        let (mut fields, mut entries) = self.open(ch, self.sizes.signs);
        fields.push(Field::echo(&ch.group, b"dealt", &[]));
        entries.push(empty());
        (fields, entries)
    }

    /// The signs a/sqrt(a^2), if each opened square is a nonzero square. Only dealers get points.
    pub fn signs(&mut self, landed: &Landed) -> Result<Secret<Vec<Fp>>, Abort> {
        let squares = landed.values::<Fp>(0, 0);
        let (roots, mut squared) = (Fp::inverse_roots(&squares), true);
        for n in 0..roots.len() {
            squared = squared && roots[n] != Fp::ZERO;
        }
        require(squared, Abort::NoSquare)?;
        let mut signs = self.land(&squares);
        for n in 0..signs.len() {
            signs[n] = self.work.plain[n] * roots[n];
        }
        Ok(signs)
    }

    /// Ends a relation with the linear part v, less the next kept mask.
    pub fn tie(&mut self, v: Fp) {
        self.work.relations.close(v, self.kept.0[self.next_kept]);
        self.next_kept += 1;
    }

    /// A dealer's term of a sum: its values times its Lagrange weight, under the pad of this round.
    pub fn summed(ch: &Channel, mut values: Secret<Vec<Fp>>, count: usize) -> Message {
        let dealers = ch.group.dealers();
        let weight: Fp = ch.group.weight(&dealers, ch.me);
        for k in 0..values.len() {
            values[k] = values[k] * weight;
        }
        pad(ch, &dealers, &mut values);
        single(Field::plain(&ch.group, Route::Sum, &dealers, &[Vector::values(count)]), entry(&values))
    }

    /// Opens the count relations that wait.
    pub fn open(&mut self, ch: &Channel, count: usize) -> Message {
        Self::summed(ch, self.work.relations.waiting(), count)
    }

    /// Takes the opened values. A dealer gets each mask plus its value.
    pub fn land(&mut self, opened: &[Fp]) -> Secret<Vec<Fp>> {
        if self.deals_in() { self.work.relations.land(opened) } else { Secret::new(Vec::new()) }
    }

    /// The kept masks from place first on, each plus its opened value.
    pub fn unmasked(&self, first: usize, opened: &[Fp]) -> Secret<Vec<Fp>> {
        let mut out = Secret::new(Vec::with_capacity(opened.len()));
        for k in 0..if self.kept.0.is_empty() { 0 } else { opened.len() } {
            out.push(self.kept.0[first + k] + opened[k]);
        }
        out
    }

    /// The check's own values from place n on, or none.
    fn own_values(&self, n: usize, count: usize) -> &[Fp] {
        let at = self.sizes.signs + self.sizes.masks + n;
        let [from, to] = if self.deals_in() { [at, at + count] } else { [0, 0] };
        &self.work.plain[from..to]
    }

    /// The products H less their masks, which start at place n.
    fn masked(&self, ch: &Channel, h: &[K], n: usize, count: usize) -> Message {
        let (masks, mut values) =
            (self.own_values(n, D * count), Secret::new(Vec::with_capacity(D * h.len())));
        for e in 0..h.len() {
            values.extend_from_slice(&(h[e] - K::at(masks, e)).0);
        }
        Self::summed(ch, values, D * count)
    }

    /// Step 1 of the check: the first coins.
    pub fn check_start(&self, ch: &Channel) -> Message {
        let mut points = entry(self.own_values(0, D));
        points.extend_from_slice(&entry(&self.plain_q));
        single(coin_field(ch, &[Vector::values(D), Vector::values_q(DQ)]), points)
    }

    /// Step 2: the sums for the test of degrees, one claim from all relations, and H of the first fold.
    fn join(&mut self, ch: &Channel, landed: &Landed) -> Result<Message, Abort> {
        let (r, r_q, [k1, k2]) =
            (coin(ch, landed, 0)?, coin_q(ch, landed, 1)?, fold::pieces(self.sizes.products));
        let mut h = Secret::new(Vec::new());
        if ch.is_party() {
            self.fits[0] = entry(&fit_sum(r, &[], &self.kept.0));
            self.fits[0].extend_from_slice(&entry(&fit_sum(r_q, &[], &self.kept.1)));
        }
        if self.deals_in() {
            self.fits[1] = entry(&fit_sum(r, &[], &self.work.plain));
            let claim = core::mem::take(&mut self.work.relations).join(r, r);
            h = fold::first_products([k1, k2], &claim);
            self.claim = Some(Box::new(claim));
        }
        Ok(self.masked(ch, &h, 3 * D, 2 * k1 - 2))
    }

    /// Steps 3 and 5: H from the sums and the masks at place n, and the next coin.
    fn next_coin(&mut self, ch: &Channel, landed: &Landed, n: usize, coin: usize) -> Message {
        let sums = landed.values::<Fp>(0, 0);
        if self.deals_in() {
            self.h = quads(&sums, self.own_values(n, sums.len()));
        }
        single(coin_field(ch, &[Vector::values(D)]), entry(self.own_values(coin, D)))
    }

    /// Step 4: the first fold, and H of the second.
    fn fold(&mut self, ch: &Channel, landed: &Landed) -> Result<Message, Abort> {
        let (r, [k1, k2], mut h) =
            (coin(ch, landed, 0)?, fold::pieces(self.sizes.products), Secret::new(Vec::new()));
        if let Some(claim) = self.claim.take() {
            let pair = self.own_values(D * (2 * k1 + 1), 2 * D);
            self.folded = fold::first_fold([k1, k2], r, &claim, [K::at(pair, 0), K::at(pair, 1)]);
            self.z[0] = fold::first_value(k1, r, claim.z[0], &self.h);
            h = fold::second_products(&self.folded[0], &self.folded[1]);
        }
        Ok(self.masked(ch, &h, D * (2 * k1 + 3), 2 * k2))
    }

    /// Step 6: all list their sums on kept values, and dealers add x, y, z and the sum on plain values.
    fn last(&mut self, ch: &Channel, landed: &Landed) -> Result<Message, Abort> {
        let r = coin(ch, landed, 0)?;
        require(fold::misses(r, fold::pieces(self.sizes.products)[1]), Abort::BadCoin)?;
        let mut points = core::mem::take(&mut self.fits[0]);
        if self.deals_in() {
            let mut left = Secret::new(fold::second_fold(r, &self.folded[0]).0.to_vec());
            left.extend_from_slice(&fold::second_fold(r, &self.folded[1]).0);
            left.extend_from_slice(&fold::second_value(r, self.z[0], &self.h).0);
            points.extend_from_slice(&entry(&left));
            points.extend_from_slice(&self.fits[1]);
        }
        let field = Field::echo(&ch.group, b"gate", &[Vector::values(D), Vector::values_q(DQ)]);
        Ok(single(field.and(&ch.group.dealers(), &[Vector::values(3 * D), Vector::values(D)]), points))
    }

    /// The test on step 6: all lists fit degree f, and x y = z.
    fn test(ch: &Channel, landed: &Landed) -> Result<(), Abort> {
        let (group, dealers, olds) = (&ch.group, ch.group.dealers(), ch.group.olds());
        let v = at_zero::<Fp>(group, landed, 0, 2, &dealers, group.f)?;
        at_zero::<Fp>(group, landed, 0, 3, &dealers, group.f)?;
        at_zero::<Fp>(group, landed, 0, 0, &olds, group.f)?;
        at_zero::<Fq>(group, landed, 0, 1, &olds, group.f)?;
        require(K::at(&v, 0) * K::at(&v, 1) == K::at(&v, 2), Abort::FalseRelation)
    }

    /// Takes the reply to step 1 to 6 of the check. It gives the next message, and none once the check has passed.
    pub fn check(&mut self, ch: &Channel, landed: &Landed, step: usize) -> Result<Option<Message>, Abort> {
        let k1 = fold::pieces(self.sizes.products)[0];
        match step {
            1 => Ok(Some(self.join(ch, landed)?)),
            2 => Ok(Some(self.next_coin(ch, landed, 3 * D, D))),
            3 => Ok(Some(self.fold(ch, landed)?)),
            4 => Ok(Some(self.next_coin(ch, landed, D * (2 * k1 + 3), 2 * D))),
            5 => Ok(Some(self.last(ch, landed)?)),
            _ => {
                Self::test(ch, landed)?;
                Ok(None)
            }
        }
    }
}
