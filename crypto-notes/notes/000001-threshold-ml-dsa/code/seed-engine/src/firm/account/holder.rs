//! The answers of holders and the decision.
use super::*;

/// The answer of a holder: one value for each ring.
pub fn answer(
    roster: &Roster,
    keys: &Keys,
    kid: &Digest,
    case: &[u8],
    tail: &[u8],
    sheet: Sheet,
) -> Result<Vec<u8>, Abort> {
    ct::wiped!(STACK, { answered(roster, keys, kid, case, tail, sheet) })
}

/// So many digests from byte from on.
pub(super) fn digests(tail: &[u8], from: usize, count: usize) -> Vec<Digest> {
    let mut out = vec![[0; 64]; count];
    for i in 0..count {
        out[i].copy_from_slice(&tail[from + 64 * i..from + 64 * (i + 1)]);
    }
    out
}

/// Appends x, if the ring has products, and the public term of Delta. It gives the byte after them.
pub(super) fn end_in(
    ring: Ring,
    count: usize,
    tail: &[u8],
    at: usize,
    out: &mut Vec<Data>,
) -> Result<usize, Abort> {
    let len = ring.bytes(1);
    out.push(Data::decode(ring, count, &tail[at..at + count * len])?);
    out.push(Data::decode(ring, 1, &tail[at + count * len..at + (count + 1) * len])?);
    Ok(at + (count + 1) * len)
}

pub(super) fn ends_in(shape: &Shape, tail: &[u8], mut at: usize) -> Result<Vec<Data>, Abort> {
    let mut out = Vec::new();
    for k in 0..shape.rings.len() {
        let i = shape.rings[k];
        at = end_in(RINGS[i], shape.has(i, 0) as usize, tail, at, &mut out)?;
    }
    Ok(out)
}

/// Folds a ring on its masks, if it has level l. False at a node.
pub(super) fn fold_mask(
    shape: &Shape,
    piles: &mut Piles,
    masks: &[Data],
    (i, l): (usize, usize),
    drawn: &mut Stream,
) -> bool {
    !shape.has(i, l) || piles.fold(i, &shape.kept(masks, i, l), drawn)
}

pub(super) fn fold_masks(
    shape: &Shape,
    piles: &mut Piles,
    masks: &[Data],
    l: usize,
    drawn: &mut Stream,
) -> Result<(), Abort> {
    for i in 0..COUNT {
        if !fold_mask(shape, piles, masks, (i, l), drawn) {
            return Err(Abort::Test);
        }
    }
    Ok(())
}

pub(super) fn fold_levels(
    shape: &Shape,
    piles: &mut Piles,
    masks: &[Data],
    h: &[Digest],
) -> Result<(), Abort> {
    for l in 0..shape.levels {
        fold_masks(shape, piles, masks, l, &mut coins(&h[2 + l]))?;
    }
    Ok(())
}

/// Adds the veil, unless a test leaves it out.
pub(super) fn veiled(value: &mut Data, veil: &Data, ring: Ring, without: u64) {
    if !rule::off(without, VEIL) {
        terms::shift(value, veil, ring);
    }
}

pub(super) fn put_values(
    (shape, rings): (&Shape, &[Ring]),
    piles: &Piles,
    (listed, veil): (&[Data], &[Data]),
    drawn: &mut Stream,
    without: u64,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(Ring::elements(rings));
    for k in 0..rings.len() {
        let mut value = piles.delta(shape.rings[k], &listed[2 * k], false, drawn);
        terms::shift(&mut value, &listed[2 * k + 1], rings[k]);
        veiled(&mut value, &veil[k], rings[k], without);
        put(&mut out, rings[k], &value);
    }
    out
}

/// sm, on a valid signature unless a test leaves that out.
pub(super) fn summed(
    roster: &Roster,
    kid: &Digest,
    case: &[u8],
    (tail, len): (&[u8], usize),
    without: u64,
) -> Result<Digest, Abort> {
    let sm = summary(kid, case, &tail[..len]);
    if rule::off(without, SIGNED) { Ok(sm) } else { Ok(signed(roster, kid, case, tail)?.1) }
}

pub(super) fn answered(
    roster: &Roster,
    keys: &Keys,
    kid: &Digest,
    case: &[u8],
    tail: &[u8],
    mut sheet: Sheet,
) -> Result<Vec<u8>, Abort> {
    let shape = Shape::of(&sheet.book)?;
    if !sheet.fits(Some(keys)) {
        return Err(Abort::Order);
    }
    if tail.len() != shape.tail() + SIGNATURE_BYTES || tail[1..3] != shape.head(0)[1..] {
        return Err(Abort::Malformed);
    }
    let sm = summed(roster, kid, case, (tail, shape.tail()), sheet.without)?;
    if tail[0] as usize != sheet.j || sheet.j == keys.me || tail[3..67] != sheet.form() {
        return Err(Abort::Order);
    }
    let h = digests(tail, 67, shape.levels + 3);
    let (listed, rings) = (ends_in(&shape, tail, 67 + 64 * h.len())?, shape.rings());
    let masks = shape.masks(keys, sheet.j, &h[0]);
    let last = lasts(&shape, &masks);
    sheet.book.enter(&masks);
    let mut piles = sheet.book.weigh(&mut coins(&h[1]), &last, sheet.without);
    fold_levels(&shape, &mut piles, &masks, &h)?;
    let (veil, mut drawn) = (probe::veil(keys, sheet.j, &sm, &rings), coins(&h[shape.levels + 2]));
    let out = put_values((&shape, &rings), &piles, (&listed, &veil), &mut drawn, sheet.without);
    ct::open_slice(&out);
    Ok(out)
}

/// The end of an account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decision {
    /// Whether the prover is cleared, if 2f + 1 values fit in each ring.
    pub cleared: Option<bool>,
    /// The named holders, the prover among them if it is not cleared.
    pub named: Set,
}

/// One value for each ring, from exactly their bytes.
pub(super) fn values(rings: &[Ring], b: &[u8]) -> Result<Vec<Data>, Abort> {
    if b.len() != Ring::elements(rings) {
        return Err(Abort::Malformed);
    }
    tally::each(rings, b)
}

/// The values by holder, the holders that gave them with the prover, and those that gave malformed ones.
pub(super) struct Heard {
    pub(super) by: Vec<Vec<Data>>,
    pub(super) holders: Set,
    pub(super) named: Set,
}

pub(super) fn empty(count: usize) -> Vec<Vec<Data>> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(Vec::new());
    }
    out
}

impl Heard {
    /// Takes the first answer of holder l.
    pub(super) fn take(&mut self, n: usize, rings: &[Ring], l: usize, b: &[u8]) {
        if l < n && ((self.holders | self.named) >> l) & 1 == 0 {
            match values(rings, b) {
                Ok(x) => {
                    self.by[l] = x;
                    self.holders |= 1 << l;
                }
                Err(_) => self.named |= 1 << l,
            }
        }
    }

    pub(super) fn of(n: usize, account: &Account, answers: &[(usize, Vec<u8>)]) -> Heard {
        let holders = 1 << account.j;
        let mut out = Heard { by: empty(n), holders, named: 0 };
        for i in 0..answers.len() {
            out.take(n, &account.rings, answers[i].0, &answers[i].1);
        }
        out
    }

    /// The value of holder l in ring number k.
    pub(super) fn point(&self, account: &Account, l: usize, k: usize) -> Data {
        if l == account.j { zeros(account.rings[k], 1, 1) } else { copy(&self.by[l][k]) }
    }

    pub(super) fn points(&self, account: &Account, list: &[usize], k: usize) -> Vec<Data> {
        let mut out = Vec::with_capacity(list.len());
        for i in 0..list.len() {
            out.push(self.point(account, list[i], k));
        }
        out
    }

    /// The holders whose value is off in some ring, if 2f + 1 values fit in each.
    pub(super) fn off(&self, terms: &Terms, account: &Account) -> Option<Set> {
        let (list, mut out) = (members(self.holders), 0);
        for k in 0..account.rings.len() {
            let points = self.points(account, &list, k);
            out |= self.holders & !fit::agree(terms, account.rings[k], 1, self.holders, &points)?;
        }
        Some(out)
    }
}

/// From the values of distinct holders other than the prover, whose own value counts as zero.
pub fn decide(terms: &Terms, account: &Account, answers: &[(usize, Vec<u8>)]) -> Decision {
    let heard = Heard::of(terms.n, account, answers);
    match heard.off(terms, account) {
        Some(off) => Decision { cleared: Some((off >> account.j) & 1 == 0), named: heard.named | off },
        None => Decision { cleared: None, named: heard.named },
    }
}
