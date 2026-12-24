//! Tags on shares. T old parties may hold a single honest one, so no test of degrees guards what they hand on. A share
//! therefore carries a shared tag key Delta_st and, for each block x_j of the key, a shared tag Delta_st x_j. The parties that store
//! the share test all tags at once, under a coin that opens after the values are fixed.
use moulin_core::field::{Element, Fp, Fq, Scalar};
use moulin_core::fips::LEN_L;
use moulin_core::pack::Vector;
use moulin_core::secret::Secret;
use moulin_majority::channel::{Channel, Entry, Message, empty, entry, single};
use moulin_majority::committee::SHARE;
use moulin_majority::deal::Both;
use moulin_majority::extension::Ext;
use moulin_majority::open::{at_zero, fit_sum};
use moulin_majority::suite::{D, DQ};
use moulin_majority::wire::{Field, Landed, Route};
use moulin_majority::{Abort, require};

/// The values of a stored share mod P and mod q: the key's part, a random element x_0, the tag key, and the tags.
pub const HELD: [usize; 2] = [2 * SHARE + 3 * D, 2 * LEN_L + 3 * DQ];
/// Key generation keeps x_0, the tag key, a mask for each tag, and seven elements for the test. Its sum adds the tags and two
/// products.
pub const KEY_EXTRA: [[usize; 2]; 2] = [[SHARE + 10 * D, LEN_L + 10 * DQ], [SHARE + 3 * D, LEN_L + 3 * DQ]];

/// Each element in a row of values times x, listed by coefficient.
pub(crate) fn times_each<F: Scalar, W: Element<F>>(values: &[F], x: W) -> Secret<Vec<F>> {
    let (n, mut out) = (values.len() / W::DEGREE, Secret::new(vec![F::ZERO; values.len()]));
    for e in 0..n {
        let product = W::read(values, e) * x;
        for c in 0..W::DEGREE {
            out[n * c + e] = product.value(c);
        }
    }
    out
}

/// The count of values in the key's part of a tagged share whose elements have d values.
fn key_part<F>(held: &[F], d: usize) -> usize {
    (held.len() - 3 * d) / 2
}

/// x_0, and then the blocks of the key's part.
fn elements<F: Scalar>(held: &[F], d: usize) -> Secret<Vec<F>> {
    let n = key_part(held, d);
    let mut out = Secret::new(held[n..n + d].to_vec());
    out.extend_from_slice(&held[..n]);
    out
}

fn tag_key<F: Scalar, const N: usize>(held: &[F]) -> Ext<F, N> {
    Ext::at(&held[key_part(held, N)..], 1)
}

/// The tags as a row of elements.
fn tags<F: Scalar>(held: &[F], d: usize) -> Secret<Vec<F>> {
    let (first, count, mut out) =
        (key_part(held, d) + 2 * d, key_part(held, d) / d + 1, Secret::new(Vec::new()));
    for k in 0..d * count {
        out.push(held[first + count * (k % d) + k / d]);
    }
    out
}

/// The sum of r^(j + 1) times element j.
fn weighed<F: Scalar, const N: usize>(r: Ext<F, N>, values: &[F]) -> Ext<F, N> {
    let (n, mut sum) = (values.len() / N, Ext::ZERO);
    for back in 0..n {
        sum = r * (sum + Ext::at(values, n - 1 - back));
    }
    sum
}

/// Step 1: a_1 b_1 - m_1 and a_2 b_2 - m_2, on the test's elements in this order. Their sums make two product triples.
pub(crate) fn triples<F: Scalar, const N: usize>(test: &[F]) -> Secret<Vec<F>> {
    let mut out = Secret::new(Vec::new());
    for k in 0..2 {
        let (a, b): (Ext<F, N>, _) = (Ext::at(test, 3 * k), Ext::at(test, 3 * k + 1));
        out.extend_from_slice(&(a * b - Ext::at(test, 3 * k + 2)).0);
    }
    out
}

/// In key generation: each Delta_st x_j less its mask, where the masks stand at the places of the tags, and then the triples.
pub(crate) fn tag_products<F: Scalar, const N: usize>(held: &[F], test: &[F]) -> Secret<Vec<F>> {
    let (mut out, first) = (times_each(&elements(held, N), tag_key::<F, N>(held)), key_part(held, N) + 2 * N);
    for k in 0..out.len() {
        out[k] = out[k] - held[first + k];
    }
    out.extend_from_slice(&triples::<F, N>(test));
    out
}

/// Adds public values to the key's part, and Delta_st times them to the tags.
pub(crate) fn shift<F: Scalar, const N: usize>(held: &mut [F], by: &[F]) {
    let mut row = vec![F::ZERO; N];
    row.extend_from_slice(by);
    let (gain, first) = (times_each(&row, tag_key::<F, N>(held)), by.len() + 2 * N);
    for k in 0..by.len() {
        held[k] = held[k] + by[k];
    }
    for k in 0..gain.len() {
        held[first + k] = held[first + k] + gain[k];
    }
}

/// The test in one field: the tagged share, the test's elements with the coin last, the sums of the triples, and the
/// opened coin. In resharing, dealt holds all dealt values but the coin, whose degree the test covers too.
struct Side<F: Scalar, const N: usize> {
    held: Secret<Vec<F>>,
    test: Secret<Vec<F>>,
    sums: Vec<F>,
    dealt: Secret<Vec<F>>,
    coin: Ext<F, N>,
}

impl<F: Scalar, const N: usize> Side<F, N> {
    fn at(&self, k: usize) -> Ext<F, N> {
        Ext::at(&self.test, k)
    }

    /// Step 3: o_1, o_2, and in resharing the random sum of dealt values.
    fn second(&self) -> Secret<Vec<F>> {
        let mut out = Secret::new((tag_key(&self.held) - self.at(0)).0.to_vec());
        out.extend_from_slice(&(weighed(self.coin, &elements(&self.held, N)) - self.at(1)).0);
        if !self.dealt.is_empty() {
            out.extend_from_slice(&fit_sum(self.coin, &[], &self.dealt));
        }
        out
    }

    /// Step 4: o_3 = delta_st - b_2, on the opened o_1 and o_2.
    fn third(&self, o1: Ext<F, N>, o2: Ext<F, N>) -> Ext<F, N> {
        let product = o1 * (o2 + self.at(1)) + o2 * self.at(0) + self.at(2) + Ext::at(&self.sums, 0);
        product - weighed(self.coin, &tags(&self.held, N)) - self.at(4)
    }

    /// The party's elements for list 1 to 4 (steps 2 to 5), on the elements that the list before opened.
    fn points(&mut self, step: usize, opened: &[F]) -> Secret<Vec<F>> {
        if step == 1 {
            Secret::new(self.test[self.test.len() - N..].to_vec())
        } else if step == 2 {
            self.coin = Ext::at(opened, 0);
            let points = self.second();
            self.dealt = Secret::new(Vec::new());
            points
        } else if step == 3 {
            Secret::new(self.third(Ext::at(opened, 0), Ext::at(opened, 1)).0.to_vec())
        } else {
            Secret::new((Ext::at(opened, 0) * self.at(3) + self.at(5) + Ext::at(&self.sums, 1)).0.to_vec())
        }
    }
}

/// Whether the values are n zeros.
fn zeros<F: Scalar>(values: &[F], n: usize) -> bool {
    let mut all = values.len() == n;
    for k in 0..values.len() {
        all = all && values[k] == F::ZERO;
    }
    all
}

/// The four lists of the test: the coin r, then o_1 and o_2, then o_3, and last a_2 delta_st, which must be 0. Here
/// delta_st is Delta_st times the sum of r^(j + 1) x_j, less the same sum of tags. A failed test shows only that it is
/// not 0.
pub(crate) struct TagTest {
    p: Side<Fp, D>,
    q: Side<Fq, DQ>,
    step: usize,
}

/// The parties that store the share, and its degree.
fn testers(ch: &Channel) -> (Vec<usize>, usize) {
    if ch.group.new == 0 { (ch.group.olds(), ch.group.f) } else { (ch.group.news(), ch.group.new_f) }
}

/// The elements of one field in a list, whose vectors alternate between the fields.
fn opened<F: Scalar>(ch: &Channel, landed: &Landed, first: usize) -> Result<Vec<F>, Abort> {
    let ((places, degree), mut all, mut failed) = (testers(ch), Vec::new(), false);
    for v in 0..landed.fields[0].entry[0].len() / 2 {
        match at_zero::<F>(&ch.group, landed, 0, 2 * v + first, &places, degree) {
            Ok(values) => all.extend_from_slice(&values),
            Err(_) => failed = true,
        }
    }
    if failed { Err(Abort::Inconsistent) } else { Ok(all) }
}

impl TagTest {
    /// The test on a tagged share. The coordinator's follower gives the sums alone.
    pub fn new(held: Both, test: Both, sums: (Vec<Fp>, Vec<Fq>), dealt: Both) -> Self {
        let p = Side { held: held.0, test: test.0, sums: sums.0, dealt: dealt.0, coin: Ext::ZERO };
        let q = Side { held: held.1, test: test.1, sums: sums.1, dealt: dealt.1, coin: Ext::ZERO };
        Self { p, q, step: 0 }
    }

    /// The entry of the next list, element by element in both fields.
    fn entry(&mut self, p: &[Fp], q: &[Fq]) -> Entry {
        let (x, y, mut out) = (self.p.points(self.step, p), self.q.points(self.step, q), empty());
        for e in 0..x.len() / D {
            out.extend_from_slice(&entry(&x[D * e..D * (e + 1)]));
            out.extend_from_slice(&entry(&y[DQ * e..DQ * (e + 1)]));
        }
        out
    }

    fn list(&mut self, ch: &Channel, p: &[Fp], q: &[Fq]) -> Message {
        self.step += 1;
        let (places, mut form) = (testers(ch).0, Vec::new());
        let name = match self.step {
            1 => b"coin".to_vec(),
            2 => b"tag key".to_vec(),
            3 => b"tag gap".to_vec(),
            _ => b"tag test".to_vec(),
        };
        let second = if ch.group.new == 0 { 2 } else { 3 };
        for _ in 0..if self.step == 2 { second } else { 1 } {
            form.extend_from_slice(&[Vector::values(D), Vector::values_q(DQ)]);
        }
        let points = if ch.is_party() { self.entry(p, q) } else { empty() };
        single(Field::new(&ch.group, Route::Echo, &name, &places, &places, &form), points)
    }

    /// The first list.
    pub fn start(&mut self, ch: &Channel) -> Message {
        self.list(ch, &[], &[])
    }

    /// Takes the reply to a list. It gives the next list, and none once the test has passed.
    pub fn step(&mut self, ch: &Channel, landed: &Landed) -> Result<Option<Message>, Abort> {
        let (p, q) = (opened::<Fp>(ch, landed, 0)?, opened::<Fq>(ch, landed, 1)?);
        if self.step < 4 {
            return Ok(Some(self.list(ch, &p, &q)));
        }
        require(zeros(&p, D) && zeros(&q, DQ), Abort::FalseRelation)?;
        Ok(None)
    }

    /// The tagged share.
    pub fn held(self) -> Both {
        (self.p.held, self.q.held)
    }

    /// The count of dealt values that the test still holds.
    #[cfg(feature = "testing")]
    pub(crate) fn dealt(&self) -> usize {
        self.p.dealt.len() + self.q.dealt.len()
    }
}

/// The echo by which the parties say that they stored their shares.
pub(crate) fn stored(ch: &Channel) -> Message {
    let places = testers(ch).0;
    single(Field::new(&ch.group, Route::Echo, b"stored", &places, &places, &[]), empty())
}
